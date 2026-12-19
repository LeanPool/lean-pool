/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock344.B0063.FirstHalf

public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block344
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.ActionData
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock344MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock344MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P076
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P077
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
section
section
section
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives24736


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 277), (blockIndex 294), ByShape.mark277, ByShape.mark294, ByShape.template377,
      [(EN.Certificate.SharedKeys.v47373,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
      (EN.Certificate.SharedKeys.v47446,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 277), (blockIndex 295), ByShape.mark277, ByShape.mark295, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 277), (blockIndex 296), ByShape.mark277, ByShape.mark296, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 277), (blockIndex 297), ByShape.mark277, ByShape.mark297, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47461,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 277), (blockIndex 298), ByShape.mark277, ByShape.mark298, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47503,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 277), (blockIndex 299), ByShape.mark277, ByShape.mark299, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47460,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 277), (blockIndex 300), ByShape.mark277, ByShape.mark300, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47473,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 277), (blockIndex 301), ByShape.mark277, ByShape.mark301, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 278), (blockIndex 278), ByShape.mark278, ByShape.mark278, ByShape.template375,
       [(EN.Certificate.SharedKeys.v43173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove653),
       (EN.Certificate.SharedKeys.v46927,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1344)]⟩,
     ⟨(blockIndex 278), (blockIndex 279), ByShape.mark278, ByShape.mark279, ByShape.template375,
       [(EN.Certificate.SharedKeys.v43179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove653),
       (EN.Certificate.SharedKeys.v46935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1344)]⟩,
     ⟨(blockIndex 278), (blockIndex 280), ByShape.mark278, ByShape.mark280, ByShape.template375,
       [(EN.Certificate.SharedKeys.v43176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove653),
       (EN.Certificate.SharedKeys.v46931,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1344)]⟩,
     ⟨(blockIndex 278), (blockIndex 281), ByShape.mark278, ByShape.mark281, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove660),
       (EN.Certificate.SharedKeys.v47405,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 278), (blockIndex 282), ByShape.mark278, ByShape.mark282, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove660),
       (EN.Certificate.SharedKeys.v47408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 278), (blockIndex 283), ByShape.mark278, ByShape.mark283, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove658),
       (EN.Certificate.SharedKeys.v47409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 278), (blockIndex 284), ByShape.mark278, ByShape.mark284, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove662),
       (EN.Certificate.SharedKeys.v47406,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 278), (blockIndex 285), ByShape.mark278, ByShape.mark285, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove666),
       (EN.Certificate.SharedKeys.v47407,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 278), (blockIndex 286), ByShape.mark278, ByShape.mark286, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove661),
       (EN.Certificate.SharedKeys.v47380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1348)]⟩,
     ⟨(blockIndex 278), (blockIndex 287), ByShape.mark278, ByShape.mark287, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove662),
       (EN.Certificate.SharedKeys.v47410,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 278), (blockIndex 288), ByShape.mark278, ByShape.mark288, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove660),
       (EN.Certificate.SharedKeys.v47392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1348)]⟩,
     ⟨(blockIndex 278), (blockIndex 289), ByShape.mark278, ByShape.mark289, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove663),
       (EN.Certificate.SharedKeys.v47403,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 278), (blockIndex 290), ByShape.mark278, ByShape.mark290, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove664),
       (EN.Certificate.SharedKeys.v47404,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 278), (blockIndex 291), ByShape.mark278, ByShape.mark291, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47405,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 278), (blockIndex 292), ByShape.mark278, ByShape.mark292, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47413,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 278), (blockIndex 293), ByShape.mark278, ByShape.mark293, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47485,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 278), (blockIndex 294), ByShape.mark278, ByShape.mark294, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47442,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 278), (blockIndex 295), ByShape.mark278, ByShape.mark295, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 278), (blockIndex 296), ByShape.mark278, ByShape.mark296, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47422,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47487,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 278), (blockIndex 297), ByShape.mark278, ByShape.mark297, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 278), (blockIndex 298), ByShape.mark278, ByShape.mark298, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47488,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 278), (blockIndex 299), ByShape.mark278, ByShape.mark299, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 278), (blockIndex 300), ByShape.mark278, ByShape.mark300, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47413,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 278), (blockIndex 301), ByShape.mark278, ByShape.mark301, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47405,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives24736
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives24768


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 279), (blockIndex 279), ByShape.mark279, ByShape.mark279, ByShape.template375,
      [(EN.Certificate.SharedKeys.v43192,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove653),
      (EN.Certificate.SharedKeys.v46959,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1344)]⟩,
     ⟨(blockIndex 279), (blockIndex 280), ByShape.mark279, ByShape.mark280, ByShape.template375,
       [(EN.Certificate.SharedKeys.v43188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove654),
       (EN.Certificate.SharedKeys.v46952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1345)]⟩,
     ⟨(blockIndex 279), (blockIndex 281), ByShape.mark279, ByShape.mark281, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove665),
       (EN.Certificate.SharedKeys.v47395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 279), (blockIndex 282), ByShape.mark279, ByShape.mark282, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove670),
       (EN.Certificate.SharedKeys.v47398,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 279), (blockIndex 283), ByShape.mark279, ByShape.mark283, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove664),
       (EN.Certificate.SharedKeys.v47399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 279), (blockIndex 284), ByShape.mark279, ByShape.mark284, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove670),
       (EN.Certificate.SharedKeys.v47396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 279), (blockIndex 285), ByShape.mark279, ByShape.mark285, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove670),
       (EN.Certificate.SharedKeys.v47397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 279), (blockIndex 286), ByShape.mark279, ByShape.mark286, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove667),
       (EN.Certificate.SharedKeys.v47381,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1348)]⟩,
     ⟨(blockIndex 279), (blockIndex 287), ByShape.mark279, ByShape.mark287, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove668),
       (EN.Certificate.SharedKeys.v47400,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 279), (blockIndex 288), ByShape.mark279, ByShape.mark288, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove665),
       (EN.Certificate.SharedKeys.v47393,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 279), (blockIndex 289), ByShape.mark279, ByShape.mark289, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove670),
       (EN.Certificate.SharedKeys.v47392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 279), (blockIndex 290), ByShape.mark279, ByShape.mark290, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove670),
       (EN.Certificate.SharedKeys.v47394,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 279), (blockIndex 291), ByShape.mark279, ByShape.mark291, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47485,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 279), (blockIndex 292), ByShape.mark279, ByShape.mark292, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 279), (blockIndex 293), ByShape.mark279, ByShape.mark293, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 279), (blockIndex 294), ByShape.mark279, ByShape.mark294, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 279), (blockIndex 295), ByShape.mark279, ByShape.mark295, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 279), (blockIndex 296), ByShape.mark279, ByShape.mark296, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 279), (blockIndex 297), ByShape.mark279, ByShape.mark297, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47454,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 279), (blockIndex 298), ByShape.mark279, ByShape.mark298, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 279), (blockIndex 299), ByShape.mark279, ByShape.mark299, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47385,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 279), (blockIndex 300), ByShape.mark279, ByShape.mark300, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47415,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47466,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 279), (blockIndex 301), ByShape.mark279, ByShape.mark301, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47407,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47470,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 280), (blockIndex 280), ByShape.mark280, ByShape.mark280, ByShape.template375,
       [(EN.Certificate.SharedKeys.v43185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove653),
       (EN.Certificate.SharedKeys.v46948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1344)]⟩,
     ⟨(blockIndex 280), (blockIndex 281), ByShape.mark280, ByShape.mark281, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove667),
       (EN.Certificate.SharedKeys.v47413,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 280), (blockIndex 282), ByShape.mark280, ByShape.mark282, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove666),
       (EN.Certificate.SharedKeys.v47416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 280), (blockIndex 283), ByShape.mark280, ByShape.mark283, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove664),
       (EN.Certificate.SharedKeys.v47417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 280), (blockIndex 284), ByShape.mark280, ByShape.mark284, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove662),
       (EN.Certificate.SharedKeys.v47414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 280), (blockIndex 285), ByShape.mark280, ByShape.mark285, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove666),
       (EN.Certificate.SharedKeys.v47415,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 280), (blockIndex 286), ByShape.mark280, ByShape.mark286, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove667),
       (EN.Certificate.SharedKeys.v47382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1348)]⟩,
     ⟨(blockIndex 280), (blockIndex 287), ByShape.mark280, ByShape.mark287, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove668),
       (EN.Certificate.SharedKeys.v47418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 280), (blockIndex 288), ByShape.mark280, ByShape.mark288, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove660),
       (EN.Certificate.SharedKeys.v47394,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1348)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives24768
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives24800


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 280), (blockIndex 289), ByShape.mark280, ByShape.mark289, ByShape.template376,
      [(EN.Certificate.SharedKeys.v47365,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove666),
      (EN.Certificate.SharedKeys.v47404,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1348)]⟩,
     ⟨(blockIndex 280), (blockIndex 290), ByShape.mark280, ByShape.mark290, ByShape.template376,
       [(EN.Certificate.SharedKeys.v47363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove666),
       (EN.Certificate.SharedKeys.v47412,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1349)]⟩,
     ⟨(blockIndex 280), (blockIndex 291), ByShape.mark280, ByShape.mark291, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 280), (blockIndex 292), ByShape.mark280, ByShape.mark292, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 280), (blockIndex 293), ByShape.mark280, ByShape.mark293, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47398,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 280), (blockIndex 294), ByShape.mark280, ByShape.mark294, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 280), (blockIndex 295), ByShape.mark280, ByShape.mark295, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove673),
       (EN.Certificate.SharedKeys.v47498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 280), (blockIndex 296), ByShape.mark280, ByShape.mark296, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 280), (blockIndex 297), ByShape.mark280, ByShape.mark297, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47455,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 280), (blockIndex 298), ByShape.mark280, ByShape.mark298, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47500,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 280), (blockIndex 299), ByShape.mark280, ByShape.mark299, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47384,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47457,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 280), (blockIndex 300), ByShape.mark280, ByShape.mark300, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47467,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1360)]⟩,
     ⟨(blockIndex 280), (blockIndex 301), ByShape.mark280, ByShape.mark301, ByShape.template377,
       [(EN.Certificate.SharedKeys.v47406,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove674),
       (EN.Certificate.SharedKeys.v47469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1359)]⟩,
     ⟨(blockIndex 282), (blockIndex 284), ByShape.mark282, ByShape.mark284, ByShape.template378,
       [(EN.Certificate.SharedKeys.v43143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove675),
       (EN.Certificate.SharedKeys.v46913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1361)]⟩,
     ⟨(blockIndex 282), (blockIndex 285), ByShape.mark282, ByShape.mark285, ByShape.template378,
       [(EN.Certificate.SharedKeys.v43134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove675),
       (EN.Certificate.SharedKeys.v46890,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1361)]⟩,
     ⟨(blockIndex 282), (blockIndex 286), ByShape.mark282, ByShape.mark286, ByShape.template378,
       [(EN.Certificate.SharedKeys.v43153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove676),
       (EN.Certificate.SharedKeys.v46902,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1362)]⟩,
     ⟨(blockIndex 283), (blockIndex 284), ByShape.mark283, ByShape.mark284, ByShape.template378,
       [(EN.Certificate.SharedKeys.v43145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove675),
       (EN.Certificate.SharedKeys.v46915,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1361)]⟩,
     ⟨(blockIndex 283), (blockIndex 285), ByShape.mark283, ByShape.mark285, ByShape.template378,
       [(EN.Certificate.SharedKeys.v43136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove675),
       (EN.Certificate.SharedKeys.v46892,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1361)]⟩,
     ⟨(blockIndex 283), (blockIndex 286), ByShape.mark283, ByShape.mark286, ByShape.template378,
       [(EN.Certificate.SharedKeys.v43156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove676),
       (EN.Certificate.SharedKeys.v46905,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1362)]⟩,
     ⟨(blockIndex 288), (blockIndex 289), ByShape.mark288, ByShape.mark289, ByShape.template378,
       [(EN.Certificate.SharedKeys.v43179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove676),
       (EN.Certificate.SharedKeys.v46935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1362)]⟩,
     ⟨(blockIndex 291), (blockIndex 291), ByShape.mark291, ByShape.mark291, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47539,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47594,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 291), (blockIndex 292), ByShape.mark291, ByShape.mark292, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47540,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47595,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 291), (blockIndex 293), ByShape.mark291, ByShape.mark293, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47541,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 291), (blockIndex 294), ByShape.mark291, ByShape.mark294, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47515,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove678),
       (EN.Certificate.SharedKeys.v47570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1364)]⟩,
     ⟨(blockIndex 291), (blockIndex 298), ByShape.mark291, ByShape.mark298, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47597,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 291), (blockIndex 299), ByShape.mark291, ByShape.mark299, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47527,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove678),
       (EN.Certificate.SharedKeys.v47582,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1364)]⟩,
     ⟨(blockIndex 291), (blockIndex 301), ByShape.mark291, ByShape.mark301, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47535,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove678),
       (EN.Certificate.SharedKeys.v47590,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1364)]⟩,
     ⟨(blockIndex 292), (blockIndex 292), ByShape.mark292, ByShape.mark292, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47543,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47598,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 292), (blockIndex 293), ByShape.mark292, ByShape.mark293, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47544,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 292), (blockIndex 294), ByShape.mark292, ByShape.mark294, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47516,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove678),
       (EN.Certificate.SharedKeys.v47571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1364)]⟩,
     ⟨(blockIndex 292), (blockIndex 295), ByShape.mark292, ByShape.mark295, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47600,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 292), (blockIndex 296), ByShape.mark292, ByShape.mark296, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives24800
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives24832


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 292), (blockIndex 297), ByShape.mark292, ByShape.mark297, ByShape.template379,
      [(EN.Certificate.SharedKeys.v47518,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove680),
      (EN.Certificate.SharedKeys.v47573,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1366)]⟩,
     ⟨(blockIndex 292), (blockIndex 298), ByShape.mark292, ByShape.mark298, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47547,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 292), (blockIndex 299), ByShape.mark292, ByShape.mark299, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove678),
       (EN.Certificate.SharedKeys.v47583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1364)]⟩,
     ⟨(blockIndex 292), (blockIndex 300), ByShape.mark292, ByShape.mark300, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47530,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove680),
       (EN.Certificate.SharedKeys.v47585,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1366)]⟩,
     ⟨(blockIndex 292), (blockIndex 301), ByShape.mark292, ByShape.mark301, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47536,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove678),
       (EN.Certificate.SharedKeys.v47591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1364)]⟩,
     ⟨(blockIndex 293), (blockIndex 293), ByShape.mark293, ByShape.mark293, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47548,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 293), (blockIndex 294), ByShape.mark293, ByShape.mark294, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47517,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove678),
       (EN.Certificate.SharedKeys.v47572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1364)]⟩,
     ⟨(blockIndex 293), (blockIndex 295), ByShape.mark293, ByShape.mark295, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove679),
       (EN.Certificate.SharedKeys.v47601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1365)]⟩,
     ⟨(blockIndex 293), (blockIndex 296), ByShape.mark293, ByShape.mark296, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 293), (blockIndex 297), ByShape.mark293, ByShape.mark297, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove680),
       (EN.Certificate.SharedKeys.v47574,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1366)]⟩,
     ⟨(blockIndex 293), (blockIndex 298), ByShape.mark293, ByShape.mark298, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47550,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 293), (blockIndex 299), ByShape.mark293, ByShape.mark299, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47529,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove678),
       (EN.Certificate.SharedKeys.v47584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1364)]⟩,
     ⟨(blockIndex 293), (blockIndex 300), ByShape.mark293, ByShape.mark300, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47531,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove680),
       (EN.Certificate.SharedKeys.v47586,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1366)]⟩,
     ⟨(blockIndex 293), (blockIndex 301), ByShape.mark293, ByShape.mark301, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47537,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove678),
       (EN.Certificate.SharedKeys.v47592,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1364)]⟩,
     ⟨(blockIndex 294), (blockIndex 294), ByShape.mark294, ByShape.mark294, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 294), (blockIndex 295), ByShape.mark294, ByShape.mark295, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47518,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 294), (blockIndex 296), ByShape.mark294, ByShape.mark296, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47574,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 294), (blockIndex 297), ByShape.mark294, ByShape.mark297, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47511,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 294), (blockIndex 298), ByShape.mark294, ByShape.mark298, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47575,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 294), (blockIndex 299), ByShape.mark294, ByShape.mark299, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47512,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47567,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 294), (blockIndex 300), ByShape.mark294, ByShape.mark300, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47513,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 294), (blockIndex 301), ByShape.mark294, ByShape.mark301, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47514,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47569,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 298), (blockIndex 298), ByShape.mark298, ByShape.mark298, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 298), (blockIndex 299), ByShape.mark298, ByShape.mark299, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove678),
       (EN.Certificate.SharedKeys.v47587,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1364)]⟩,
     ⟨(blockIndex 298), (blockIndex 301), ByShape.mark298, ByShape.mark301, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove678),
       (EN.Certificate.SharedKeys.v47593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1364)]⟩,
     ⟨(blockIndex 299), (blockIndex 299), ByShape.mark299, ByShape.mark299, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47579,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 299), (blockIndex 300), ByShape.mark299, ByShape.mark300, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47580,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 299), (blockIndex 301), ByShape.mark299, ByShape.mark301, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47526,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩,
     ⟨(blockIndex 301), (blockIndex 301), ByShape.mark301, ByShape.mark301, ByShape.template379,
       [(EN.Certificate.SharedKeys.v47534,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove677),
       (EN.Certificate.SharedKeys.v47589,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0010.maskMove1363)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives24832
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives2496


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 115), ByShape.mark11, ByShape.mark115, ByShape.template160, [
      (EN.Certificate.SharedKeys.v19175,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
      (EN.Certificate.SharedKeys.v27910,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 11), (blockIndex 116), ByShape.mark11, ByShape.mark116, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28535,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 11), (blockIndex 117), ByShape.mark11, ByShape.mark117, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28544,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 11), (blockIndex 118), ByShape.mark11, ByShape.mark118, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22198,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 11), (blockIndex 119), ByShape.mark11, ByShape.mark119, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 11), (blockIndex 120), ByShape.mark11, ByShape.mark120, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 11), (blockIndex 121), ByShape.mark11, ByShape.mark121, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 11), (blockIndex 122), ByShape.mark11, ByShape.mark122, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28554,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 11), (blockIndex 123), ByShape.mark11, ByShape.mark123, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 11), (blockIndex 124), ByShape.mark11, ByShape.mark124, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 11), (blockIndex 125), ByShape.mark11, ByShape.mark125, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28610,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 11), (blockIndex 126), ByShape.mark11, ByShape.mark126, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22374,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28618,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 11), (blockIndex 127), ByShape.mark11, ByShape.mark127, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v28591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 11), (blockIndex 128), ByShape.mark11, ByShape.mark128, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22376,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 11), (blockIndex 129), ByShape.mark11, ByShape.mark129, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28624,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 11), (blockIndex 130), ByShape.mark11, ByShape.mark130, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28625,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 11), (blockIndex 131), ByShape.mark11, ByShape.mark131, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v28620,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 11), (blockIndex 132), ByShape.mark11, ByShape.mark132, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22379,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28621,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 11), (blockIndex 133), ByShape.mark11, ByShape.mark133, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22918,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 11), (blockIndex 134), ByShape.mark11, ByShape.mark134, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22925,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 11), (blockIndex 135), ByShape.mark11, ByShape.mark135, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22931,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 11), (blockIndex 136), ByShape.mark11, ByShape.mark136, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 11), (blockIndex 137), ByShape.mark11, ByShape.mark137, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 11), (blockIndex 138), ByShape.mark11, ByShape.mark138, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 11), (blockIndex 139), ByShape.mark11, ByShape.mark139, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 11), (blockIndex 140), ByShape.mark11, ByShape.mark140, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 11), (blockIndex 141), ByShape.mark11, ByShape.mark141, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 11), (blockIndex 142), ByShape.mark11, ByShape.mark142, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 11), (blockIndex 143), ByShape.mark11, ByShape.mark143, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23032,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 11), (blockIndex 144), ByShape.mark11, ByShape.mark144, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 11), (blockIndex 145), ByShape.mark11, ByShape.mark145, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 11), (blockIndex 146), ByShape.mark11, ByShape.mark146, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives2496
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives2528


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 147), ByShape.mark11, ByShape.mark147, ByShape.template175, [
      (EN.Certificate.SharedKeys.v23044,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
      (EN.Certificate.SharedKeys.v29309,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 11), (blockIndex 148), ByShape.mark11, ByShape.mark148, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23042,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 11), (blockIndex 149), ByShape.mark11, ByShape.mark149, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 11), (blockIndex 150), ByShape.mark11, ByShape.mark150, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 11), (blockIndex 151), ByShape.mark11, ByShape.mark151, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 11), (blockIndex 152), ByShape.mark11, ByShape.mark152, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05506,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 153), ByShape.mark11, ByShape.mark153, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18084,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 11), (blockIndex 154), ByShape.mark11, ByShape.mark154, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05548,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 155), ByShape.mark11, ByShape.mark155, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27613,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 11), (blockIndex 156), ByShape.mark11, ByShape.mark156, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 157), ByShape.mark11, ByShape.mark157, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27610,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 11), (blockIndex 158), ByShape.mark11, ByShape.mark158, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05597,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 159), ByShape.mark11, ByShape.mark159, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 11), (blockIndex 160), ByShape.mark11, ByShape.mark160, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 161), ByShape.mark11, ByShape.mark161, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18087,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27618,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 11), (blockIndex 162), ByShape.mark11, ByShape.mark162, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 163), ByShape.mark11, ByShape.mark163, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18090,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 11), (blockIndex 164), ByShape.mark11, ByShape.mark164, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 11), (blockIndex 165), ByShape.mark11, ByShape.mark165, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 11), (blockIndex 166), ByShape.mark11, ByShape.mark166, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 11), (blockIndex 167), ByShape.mark11, ByShape.mark167, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 11), (blockIndex 168), ByShape.mark11, ByShape.mark168, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 11), (blockIndex 169), ByShape.mark11, ByShape.mark169, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 11), (blockIndex 170), ByShape.mark11, ByShape.mark170, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 11), (blockIndex 171), ByShape.mark11, ByShape.mark171, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 11), (blockIndex 172), ByShape.mark11, ByShape.mark172, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27657,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 11), (blockIndex 173), ByShape.mark11, ByShape.mark173, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 11), (blockIndex 174), ByShape.mark11, ByShape.mark174, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 11), (blockIndex 175), ByShape.mark11, ByShape.mark175, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 11), (blockIndex 176), ByShape.mark11, ByShape.mark176, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 11), (blockIndex 177), ByShape.mark11, ByShape.mark177, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 11), (blockIndex 178), ByShape.mark11, ByShape.mark178, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives2528
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives2560


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 179), ByShape.mark11, ByShape.mark179, ByShape.template179, [
      (EN.Certificate.SharedKeys.v22239,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
      (EN.Certificate.SharedKeys.v28671,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 11), (blockIndex 180), ByShape.mark11, ByShape.mark180, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 11), (blockIndex 181), ByShape.mark11, ByShape.mark181, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 11), (blockIndex 182), ByShape.mark11, ByShape.mark182, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22406,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 11), (blockIndex 183), ByShape.mark11, ByShape.mark183, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22404,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28730,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 11), (blockIndex 184), ByShape.mark11, ByShape.mark184, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22405,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 11), (blockIndex 185), ByShape.mark11, ByShape.mark185, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28736,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 11), (blockIndex 186), ByShape.mark11, ByShape.mark186, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22410,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 11), (blockIndex 187), ByShape.mark11, ByShape.mark187, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 11), (blockIndex 188), ByShape.mark11, ByShape.mark188, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 11), (blockIndex 189), ByShape.mark11, ByShape.mark189, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22412,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28734,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 11), (blockIndex 190), ByShape.mark11, ByShape.mark190, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 11), (blockIndex 191), ByShape.mark11, ByShape.mark191, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 11), (blockIndex 192), ByShape.mark11, ByShape.mark192, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 11), (blockIndex 193), ByShape.mark11, ByShape.mark193, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 11), (blockIndex 194), ByShape.mark11, ByShape.mark194, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 11), (blockIndex 195), ByShape.mark11, ByShape.mark195, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19104,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 11), (blockIndex 196), ByShape.mark11, ByShape.mark196, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19103,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 11), (blockIndex 197), ByShape.mark11, ByShape.mark197, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 11), (blockIndex 198), ByShape.mark11, ByShape.mark198, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 11), (blockIndex 199), ByShape.mark11, ByShape.mark199, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 11), (blockIndex 200), ByShape.mark11, ByShape.mark200, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 11), (blockIndex 201), ByShape.mark11, ByShape.mark201, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v27967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 11), (blockIndex 202), ByShape.mark11, ByShape.mark202, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 11), (blockIndex 203), ByShape.mark11, ByShape.mark203, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 11), (blockIndex 204), ByShape.mark11, ByShape.mark204, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 11), (blockIndex 205), ByShape.mark11, ByShape.mark205, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v27989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 11), (blockIndex 206), ByShape.mark11, ByShape.mark206, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v27990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 11), (blockIndex 207), ByShape.mark11, ByShape.mark207, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 11), (blockIndex 208), ByShape.mark11, ByShape.mark208, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 11), (blockIndex 209), ByShape.mark11, ByShape.mark209, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 11), (blockIndex 210), ByShape.mark11, ByShape.mark210, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives2560
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives2592


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 211), ByShape.mark11, ByShape.mark211, ByShape.template183, [
      (EN.Certificate.SharedKeys.v22972,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
      (EN.Certificate.SharedKeys.v29367,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 11), (blockIndex 212), ByShape.mark11, ByShape.mark212, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 11), (blockIndex 213), ByShape.mark11, ByShape.mark213, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 11), (blockIndex 214), ByShape.mark11, ByShape.mark214, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 11), (blockIndex 215), ByShape.mark11, ByShape.mark215, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 11), (blockIndex 216), ByShape.mark11, ByShape.mark216, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23078,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 11), (blockIndex 217), ByShape.mark11, ByShape.mark217, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29437,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 11), (blockIndex 218), ByShape.mark11, ByShape.mark218, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23087,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29436,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 11), (blockIndex 219), ByShape.mark11, ByShape.mark219, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23078,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v29415,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 11), (blockIndex 220), ByShape.mark11, ByShape.mark220, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23090,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 11), (blockIndex 221), ByShape.mark11, ByShape.mark221, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 11), (blockIndex 222), ByShape.mark11, ByShape.mark222, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23092,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29440,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 11), (blockIndex 223), ByShape.mark11, ByShape.mark223, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23091,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 11), (blockIndex 224), ByShape.mark11, ByShape.mark224, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23090,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v29439,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 11), (blockIndex 225), ByShape.mark11, ByShape.mark225, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v29441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 11), (blockIndex 226), ByShape.mark11, ByShape.mark226, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 11), (blockIndex 227), ByShape.mark11, ByShape.mark227, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29710,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 11), (blockIndex 228), ByShape.mark11, ByShape.mark228, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 11), (blockIndex 229), ByShape.mark11, ByShape.mark229, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 11), (blockIndex 230), ByShape.mark11, ByShape.mark230, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 11), (blockIndex 231), ByShape.mark11, ByShape.mark231, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 11), (blockIndex 232), ByShape.mark11, ByShape.mark232, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 11), (blockIndex 233), ByShape.mark11, ByShape.mark233, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 11), (blockIndex 234), ByShape.mark11, ByShape.mark234, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29767,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 11), (blockIndex 235), ByShape.mark11, ByShape.mark235, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25697,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29776,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 11), (blockIndex 236), ByShape.mark11, ByShape.mark236, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25705,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 11), (blockIndex 237), ByShape.mark11, ByShape.mark237, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29757,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 11), (blockIndex 238), ByShape.mark11, ByShape.mark238, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 11), (blockIndex 239), ByShape.mark11, ByShape.mark239, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25710,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 11), (blockIndex 240), ByShape.mark11, ByShape.mark240, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29791,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 11), (blockIndex 241), ByShape.mark11, ByShape.mark241, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29786,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 11), (blockIndex 242), ByShape.mark11, ByShape.mark242, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29787,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives2592
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives2624


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 243), ByShape.mark11, ByShape.mark243, ByShape.template187, [
      (EN.Certificate.SharedKeys.v26108,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
      (EN.Certificate.SharedKeys.v29906,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 11), (blockIndex 244), ByShape.mark11, ByShape.mark244, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26117,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29916,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 11), (blockIndex 245), ByShape.mark11, ByShape.mark245, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26125,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29924,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 11), (blockIndex 246), ByShape.mark11, ByShape.mark246, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 11), (blockIndex 247), ByShape.mark11, ByShape.mark247, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29929,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 11), (blockIndex 248), ByShape.mark11, ByShape.mark248, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29910,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 11), (blockIndex 249), ByShape.mark11, ByShape.mark249, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 11), (blockIndex 250), ByShape.mark11, ByShape.mark250, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26130,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29919,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 11), (blockIndex 251), ByShape.mark11, ByShape.mark251, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29926,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 11), (blockIndex 252), ByShape.mark11, ByShape.mark252, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 11), (blockIndex 253), ByShape.mark11, ByShape.mark253, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 11), (blockIndex 254), ByShape.mark11, ByShape.mark254, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 11), (blockIndex 255), ByShape.mark11, ByShape.mark255, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29945,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 11), (blockIndex 256), ByShape.mark11, ByShape.mark256, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 11), (blockIndex 257), ByShape.mark11, ByShape.mark257, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26250,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 11), (blockIndex 258), ByShape.mark11, ByShape.mark258, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26248,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 11), (blockIndex 259), ByShape.mark11, ByShape.mark259, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 11), (blockIndex 260), ByShape.mark11, ByShape.mark260, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 11), (blockIndex 261), ByShape.mark11, ByShape.mark261, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 11), (blockIndex 262), ByShape.mark11, ByShape.mark262, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v29989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 11), (blockIndex 263), ByShape.mark11, ByShape.mark263, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 11), (blockIndex 264), ByShape.mark11, ByShape.mark264, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v29999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 11), (blockIndex 265), ByShape.mark11, ByShape.mark265, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 11), (blockIndex 266), ByShape.mark11, ByShape.mark266, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 11), (blockIndex 267), ByShape.mark11, ByShape.mark267, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 11), (blockIndex 268), ByShape.mark11, ByShape.mark268, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v29994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1020)]⟩,
     ⟨(blockIndex 11), (blockIndex 269), ByShape.mark11, ByShape.mark269, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 11), (blockIndex 270), ByShape.mark11, ByShape.mark270, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 11), (blockIndex 271), ByShape.mark11, ByShape.mark271, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30032,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 11), (blockIndex 272), ByShape.mark11, ByShape.mark272, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 11), (blockIndex 273), ByShape.mark11, ByShape.mark273, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30042,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 11), (blockIndex 274), ByShape.mark11, ByShape.mark274, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives2624
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives2656


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 275), ByShape.mark11, ByShape.mark275, ByShape.template190, [
      (EN.Certificate.SharedKeys.v26343,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
      (EN.Certificate.SharedKeys.v30048,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 11), (blockIndex 276), ByShape.mark11, ByShape.mark276, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 11), (blockIndex 277), ByShape.mark11, ByShape.mark277, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 11), (blockIndex 278), ByShape.mark11, ByShape.mark278, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 11), (blockIndex 279), ByShape.mark11, ByShape.mark279, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 11), (blockIndex 280), ByShape.mark11, ByShape.mark280, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 11), (blockIndex 281), ByShape.mark11, ByShape.mark281, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30119,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 11), (blockIndex 282), ByShape.mark11, ByShape.mark282, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30125,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 11), (blockIndex 283), ByShape.mark11, ByShape.mark283, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27073,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30130,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 11), (blockIndex 284), ByShape.mark11, ByShape.mark284, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 11), (blockIndex 285), ByShape.mark11, ByShape.mark285, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30133,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 11), (blockIndex 286), ByShape.mark11, ByShape.mark286, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30074,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 11), (blockIndex 287), ByShape.mark11, ByShape.mark287, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 11), (blockIndex 288), ByShape.mark11, ByShape.mark288, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 11), (blockIndex 289), ByShape.mark11, ByShape.mark289, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27077,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 11), (blockIndex 290), ByShape.mark11, ByShape.mark290, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27078,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30104,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 11), (blockIndex 291), ByShape.mark11, ByShape.mark291, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 11), (blockIndex 292), ByShape.mark11, ByShape.mark292, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 11), (blockIndex 293), ByShape.mark11, ByShape.mark293, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 11), (blockIndex 294), ByShape.mark11, ByShape.mark294, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 11), (blockIndex 295), ByShape.mark11, ByShape.mark295, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 11), (blockIndex 296), ByShape.mark11, ByShape.mark296, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 11), (blockIndex 297), ByShape.mark11, ByShape.mark297, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 11), (blockIndex 298), ByShape.mark11, ByShape.mark298, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 11), (blockIndex 299), ByShape.mark11, ByShape.mark299, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 11), (blockIndex 300), ByShape.mark11, ByShape.mark300, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27155,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 11), (blockIndex 301), ByShape.mark11, ByShape.mark301, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 12), (blockIndex 12), ByShape.mark12, ByShape.mark12, ByShape.template130, [
       (EN.Certificate.SharedKeys.v16366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove72),
       (EN.Certificate.SharedKeys.v24571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove681)]⟩,
     ⟨(blockIndex 12), (blockIndex 13), ByShape.mark12, ByShape.mark13, ByShape.template131, [
       (EN.Certificate.SharedKeys.v05629,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 14), ByShape.mark12, ByShape.mark14, ByShape.template130, [
       (EN.Certificate.SharedKeys.v16367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove72),
       (EN.Certificate.SharedKeys.v24574,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove681)]⟩,
     ⟨(blockIndex 12), (blockIndex 15), ByShape.mark12, ByShape.mark15, ByShape.template131, [
       (EN.Certificate.SharedKeys.v05636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 16), ByShape.mark12, ByShape.mark16, ByShape.template130, [
       (EN.Certificate.SharedKeys.v16368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove72),
       (EN.Certificate.SharedKeys.v24575,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove681)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives2656
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives2688


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 17), ByShape.mark12, ByShape.mark17, ByShape.template131, [
      (EN.Certificate.SharedKeys.v05643,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 18), ByShape.mark12, ByShape.mark18, ByShape.template130, [
       (EN.Certificate.SharedKeys.v16369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove72),
       (EN.Certificate.SharedKeys.v24576,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove681)]⟩,
     ⟨(blockIndex 12), (blockIndex 19), ByShape.mark12, ByShape.mark19, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05516,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 20), ByShape.mark12, ByShape.mark20, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16915,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24870,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove683)]⟩,
     ⟨(blockIndex 12), (blockIndex 21), ByShape.mark12, ByShape.mark21, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 22), ByShape.mark12, ByShape.mark22, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16919,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24874,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove683)]⟩,
     ⟨(blockIndex 12), (blockIndex 23), ByShape.mark12, ByShape.mark23, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 24), ByShape.mark12, ByShape.mark24, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16925,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24875,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove683)]⟩,
     ⟨(blockIndex 12), (blockIndex 25), ByShape.mark12, ByShape.mark25, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 26), ByShape.mark12, ByShape.mark26, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24876,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove683)]⟩,
     ⟨(blockIndex 12), (blockIndex 27), ByShape.mark12, ByShape.mark27, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 28), ByShape.mark12, ByShape.mark28, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16927,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24878,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove683)]⟩,
     ⟨(blockIndex 12), (blockIndex 29), ByShape.mark12, ByShape.mark29, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24877,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove683)]⟩,
     ⟨(blockIndex 12), (blockIndex 30), ByShape.mark12, ByShape.mark30, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 31), ByShape.mark12, ByShape.mark31, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16931,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24879,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove683)]⟩,
     ⟨(blockIndex 12), (blockIndex 32), ByShape.mark12, ByShape.mark32, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 12), (blockIndex 33), ByShape.mark12, ByShape.mark33, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24951,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 12), (blockIndex 34), ByShape.mark12, ByShape.mark34, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 12), (blockIndex 35), ByShape.mark12, ByShape.mark35, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v24943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 12), (blockIndex 36), ByShape.mark12, ByShape.mark36, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 12), (blockIndex 37), ByShape.mark12, ByShape.mark37, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 12), (blockIndex 38), ByShape.mark12, ByShape.mark38, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v24960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 12), (blockIndex 39), ByShape.mark12, ByShape.mark39, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 12), (blockIndex 40), ByShape.mark12, ByShape.mark40, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05515,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 41), ByShape.mark12, ByShape.mark41, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24887,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 12), (blockIndex 42), ByShape.mark12, ByShape.mark42, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 43), ByShape.mark12, ByShape.mark43, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24897,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 12), (blockIndex 44), ByShape.mark12, ByShape.mark44, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05592,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 45), ByShape.mark12, ByShape.mark45, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24896,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 12), (blockIndex 46), ByShape.mark12, ByShape.mark46, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 47), ByShape.mark12, ByShape.mark47, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24898,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 12), (blockIndex 48), ByShape.mark12, ByShape.mark48, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives2688
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives2720


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 49), ByShape.mark12, ByShape.mark49, ByShape.template136, [
      (EN.Certificate.SharedKeys.v16958,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
      (EN.Certificate.SharedKeys.v24901,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 12), (blockIndex 50), ByShape.mark12, ByShape.mark50, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 51), ByShape.mark12, ByShape.mark51, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24900,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 12), (blockIndex 52), ByShape.mark12, ByShape.mark52, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24899,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 12), (blockIndex 53), ByShape.mark12, ByShape.mark53, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 12), (blockIndex 54), ByShape.mark12, ByShape.mark54, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 12), (blockIndex 55), ByShape.mark12, ByShape.mark55, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17175,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 12), (blockIndex 56), ByShape.mark12, ByShape.mark56, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v24989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 12), (blockIndex 57), ByShape.mark12, ByShape.mark57, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 12), (blockIndex 58), ByShape.mark12, ByShape.mark58, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v25002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 12), (blockIndex 59), ByShape.mark12, ByShape.mark59, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v25001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 12), (blockIndex 60), ByShape.mark12, ByShape.mark60, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v25000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 12), (blockIndex 61), ByShape.mark12, ByShape.mark61, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 12), (blockIndex 62), ByShape.mark12, ByShape.mark62, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 12), (blockIndex 63), ByShape.mark12, ByShape.mark63, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 12), (blockIndex 64), ByShape.mark12, ByShape.mark64, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 12), (blockIndex 65), ByShape.mark12, ByShape.mark65, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 12), (blockIndex 66), ByShape.mark12, ByShape.mark66, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 12), (blockIndex 67), ByShape.mark12, ByShape.mark67, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 12), (blockIndex 68), ByShape.mark12, ByShape.mark68, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 12), (blockIndex 69), ByShape.mark12, ByShape.mark69, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18740,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 12), (blockIndex 70), ByShape.mark12, ByShape.mark70, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18757,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 12), (blockIndex 71), ByShape.mark12, ByShape.mark71, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 12), (blockIndex 72), ByShape.mark12, ByShape.mark72, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18749,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 12), (blockIndex 73), ByShape.mark12, ByShape.mark73, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18771,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 12), (blockIndex 74), ByShape.mark12, ByShape.mark74, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18773,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 12), (blockIndex 75), ByShape.mark12, ByShape.mark75, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 12), (blockIndex 76), ByShape.mark12, ByShape.mark76, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18775,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 12), (blockIndex 77), ByShape.mark12, ByShape.mark77, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18774,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 12), (blockIndex 78), ByShape.mark12, ByShape.mark78, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05514,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 79), ByShape.mark12, ByShape.mark79, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27467,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 12), (blockIndex 80), ByShape.mark12, ByShape.mark80, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives2720
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives2752


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 81), ByShape.mark12, ByShape.mark81, ByShape.template141, [
      (EN.Certificate.SharedKeys.v18022,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
      (EN.Certificate.SharedKeys.v27475,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 12), (blockIndex 82), ByShape.mark12, ByShape.mark82, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 83), ByShape.mark12, ByShape.mark83, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18035,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 12), (blockIndex 84), ByShape.mark12, ByShape.mark84, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05626,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 85), ByShape.mark12, ByShape.mark85, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 12), (blockIndex 86), ByShape.mark12, ByShape.mark86, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 87), ByShape.mark12, ByShape.mark87, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27485,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 12), (blockIndex 88), ByShape.mark12, ByShape.mark88, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 89), ByShape.mark12, ByShape.mark89, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27488,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 12), (blockIndex 90), ByShape.mark12, ByShape.mark90, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18042,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 12), (blockIndex 91), ByShape.mark12, ByShape.mark91, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 12), (blockIndex 92), ByShape.mark12, ByShape.mark92, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v27575,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 12), (blockIndex 93), ByShape.mark12, ByShape.mark93, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v27583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 12), (blockIndex 94), ByShape.mark12, ByShape.mark94, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27567,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 12), (blockIndex 95), ByShape.mark12, ByShape.mark95, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 12), (blockIndex 96), ByShape.mark12, ByShape.mark96, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27585,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 12), (blockIndex 97), ByShape.mark12, ByShape.mark97, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v27588,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 12), (blockIndex 98), ByShape.mark12, ByShape.mark98, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v27586,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 12), (blockIndex 99), ByShape.mark12, ByShape.mark99, ByShape.template143, [
       (EN.Certificate.SharedKeys.v18989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 12), (blockIndex 100), ByShape.mark12, ByShape.mark100, ByShape.template143, [
       (EN.Certificate.SharedKeys.v18995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 12), (blockIndex 101), ByShape.mark12, ByShape.mark101, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 12), (blockIndex 102), ByShape.mark12, ByShape.mark102, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27799,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 12), (blockIndex 103), ByShape.mark12, ByShape.mark103, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 12), (blockIndex 104), ByShape.mark12, ByShape.mark104, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v27792,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 12), (blockIndex 105), ByShape.mark12, ByShape.mark105, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 12), (blockIndex 106), ByShape.mark12, ByShape.mark106, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v27801,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 12), (blockIndex 107), ByShape.mark12, ByShape.mark107, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27871,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 12), (blockIndex 108), ByShape.mark12, ByShape.mark108, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27890,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 12), (blockIndex 109), ByShape.mark12, ByShape.mark109, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27899,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 12), (blockIndex 110), ByShape.mark12, ByShape.mark110, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27881,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 12), (blockIndex 111), ByShape.mark12, ByShape.mark111, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27901,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 12), (blockIndex 112), ByShape.mark12, ByShape.mark112, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27902,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives2752
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives2784


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 113), ByShape.mark12, ByShape.mark113, ByShape.template160, [
      (EN.Certificate.SharedKeys.v19178,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
      (EN.Certificate.SharedKeys.v27900,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 12), (blockIndex 114), ByShape.mark12, ByShape.mark114, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27905,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 12), (blockIndex 115), ByShape.mark12, ByShape.mark115, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27903,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 12), (blockIndex 116), ByShape.mark12, ByShape.mark116, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28536,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 12), (blockIndex 117), ByShape.mark12, ByShape.mark117, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 12), (blockIndex 118), ByShape.mark12, ByShape.mark118, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22199,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 12), (blockIndex 119), ByShape.mark12, ByShape.mark119, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 12), (blockIndex 120), ByShape.mark12, ByShape.mark120, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 12), (blockIndex 121), ByShape.mark12, ByShape.mark121, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 12), (blockIndex 122), ByShape.mark12, ByShape.mark122, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28561,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 12), (blockIndex 123), ByShape.mark12, ByShape.mark123, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 12), (blockIndex 124), ByShape.mark12, ByShape.mark124, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 12), (blockIndex 125), ByShape.mark12, ByShape.mark125, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 12), (blockIndex 126), ByShape.mark12, ByShape.mark126, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22375,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 12), (blockIndex 127), ByShape.mark12, ByShape.mark127, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v28592,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 12), (blockIndex 128), ByShape.mark12, ByShape.mark128, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22381,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 12), (blockIndex 129), ByShape.mark12, ByShape.mark129, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28631,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 12), (blockIndex 130), ByShape.mark12, ByShape.mark130, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28632,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 12), (blockIndex 131), ByShape.mark12, ByShape.mark131, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v28627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 12), (blockIndex 132), ByShape.mark12, ByShape.mark132, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22384,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 12), (blockIndex 133), ByShape.mark12, ByShape.mark133, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22919,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 12), (blockIndex 134), ByShape.mark12, ByShape.mark134, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22926,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 12), (blockIndex 135), ByShape.mark12, ByShape.mark135, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 12), (blockIndex 136), ByShape.mark12, ByShape.mark136, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 12), (blockIndex 137), ByShape.mark12, ByShape.mark137, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 12), (blockIndex 138), ByShape.mark12, ByShape.mark138, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 12), (blockIndex 139), ByShape.mark12, ByShape.mark139, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 12), (blockIndex 140), ByShape.mark12, ByShape.mark140, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 12), (blockIndex 141), ByShape.mark12, ByShape.mark141, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 12), (blockIndex 142), ByShape.mark12, ByShape.mark142, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 12), (blockIndex 143), ByShape.mark12, ByShape.mark143, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23033,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 12), (blockIndex 144), ByShape.mark12, ByShape.mark144, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives2784
end
end
end

/- ENReplay.Batches.ProofsBlock344.B0069 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives2816


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 145), ByShape.mark12, ByShape.mark145, ByShape.template175, [
      (EN.Certificate.SharedKeys.v23024,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
      (EN.Certificate.SharedKeys.v29273,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 12), (blockIndex 146), ByShape.mark12, ByShape.mark146, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 12), (blockIndex 147), ByShape.mark12, ByShape.mark147, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 12), (blockIndex 148), ByShape.mark12, ByShape.mark148, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 12), (blockIndex 149), ByShape.mark12, ByShape.mark149, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 12), (blockIndex 150), ByShape.mark12, ByShape.mark150, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 12), (blockIndex 151), ByShape.mark12, ByShape.mark151, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 12), (blockIndex 152), ByShape.mark12, ByShape.mark152, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05513,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 153), ByShape.mark12, ByShape.mark153, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27613,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 12), (blockIndex 154), ByShape.mark12, ByShape.mark154, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 155), ByShape.mark12, ByShape.mark155, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27620,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 12), (blockIndex 156), ByShape.mark12, ByShape.mark156, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05590,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 157), ByShape.mark12, ByShape.mark157, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 12), (blockIndex 158), ByShape.mark12, ByShape.mark158, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05625,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 159), ByShape.mark12, ByShape.mark159, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18107,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27621,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 12), (blockIndex 160), ByShape.mark12, ByShape.mark160, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05632,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 161), ByShape.mark12, ByShape.mark161, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27625,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 12), (blockIndex 162), ByShape.mark12, ByShape.mark162, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05639,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 163), ByShape.mark12, ByShape.mark163, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27622,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 12), (blockIndex 164), ByShape.mark12, ByShape.mark164, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 12), (blockIndex 165), ByShape.mark12, ByShape.mark165, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 12), (blockIndex 166), ByShape.mark12, ByShape.mark166, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 12), (blockIndex 167), ByShape.mark12, ByShape.mark167, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 12), (blockIndex 168), ByShape.mark12, ByShape.mark168, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27639,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 12), (blockIndex 169), ByShape.mark12, ByShape.mark169, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 12), (blockIndex 170), ByShape.mark12, ByShape.mark170, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 12), (blockIndex 171), ByShape.mark12, ByShape.mark171, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 12), (blockIndex 172), ByShape.mark12, ByShape.mark172, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 12), (blockIndex 173), ByShape.mark12, ByShape.mark173, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28657,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 12), (blockIndex 174), ByShape.mark12, ByShape.mark174, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 12), (blockIndex 175), ByShape.mark12, ByShape.mark175, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28666,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 12), (blockIndex 176), ByShape.mark12, ByShape.mark176, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives2816
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives2848


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 177), ByShape.mark12, ByShape.mark177, ByShape.template179, [
      (EN.Certificate.SharedKeys.v22253,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
      (EN.Certificate.SharedKeys.v28687,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 12), (blockIndex 178), ByShape.mark12, ByShape.mark178, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 12), (blockIndex 179), ByShape.mark12, ByShape.mark179, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 12), (blockIndex 180), ByShape.mark12, ByShape.mark180, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28683,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 12), (blockIndex 181), ByShape.mark12, ByShape.mark181, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 12), (blockIndex 182), ByShape.mark12, ByShape.mark182, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28740,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 12), (blockIndex 183), ByShape.mark12, ByShape.mark183, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22407,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28732,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 12), (blockIndex 184), ByShape.mark12, ByShape.mark184, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22407,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v28713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 12), (blockIndex 185), ByShape.mark12, ByShape.mark185, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28751,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 12), (blockIndex 186), ByShape.mark12, ByShape.mark186, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22422,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28753,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 12), (blockIndex 187), ByShape.mark12, ByShape.mark187, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22422,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v28748,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 12), (blockIndex 188), ByShape.mark12, ByShape.mark188, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28752,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 12), (blockIndex 189), ByShape.mark12, ByShape.mark189, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28749,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 12), (blockIndex 190), ByShape.mark12, ByShape.mark190, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19109,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 12), (blockIndex 191), ByShape.mark12, ByShape.mark191, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27945,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 12), (blockIndex 192), ByShape.mark12, ByShape.mark192, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 12), (blockIndex 193), ByShape.mark12, ByShape.mark193, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19123,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 12), (blockIndex 194), ByShape.mark12, ByShape.mark194, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19126,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27951,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 12), (blockIndex 195), ByShape.mark12, ByShape.mark195, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19125,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 12), (blockIndex 196), ByShape.mark12, ByShape.mark196, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19124,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 12), (blockIndex 197), ByShape.mark12, ByShape.mark197, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 12), (blockIndex 198), ByShape.mark12, ByShape.mark198, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 12), (blockIndex 199), ByShape.mark12, ByShape.mark199, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 12), (blockIndex 200), ByShape.mark12, ByShape.mark200, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 12), (blockIndex 201), ByShape.mark12, ByShape.mark201, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v27969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 12), (blockIndex 202), ByShape.mark12, ByShape.mark202, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v28007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 12), (blockIndex 203), ByShape.mark12, ByShape.mark203, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v28009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 12), (blockIndex 204), ByShape.mark12, ByShape.mark204, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v28008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 12), (blockIndex 205), ByShape.mark12, ByShape.mark205, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v28004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 12), (blockIndex 206), ByShape.mark12, ByShape.mark206, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v28005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 12), (blockIndex 207), ByShape.mark12, ByShape.mark207, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 12), (blockIndex 208), ByShape.mark12, ByShape.mark208, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives2848
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives2880


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 209), ByShape.mark12, ByShape.mark209, ByShape.template183, [
      (EN.Certificate.SharedKeys.v22967,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
      (EN.Certificate.SharedKeys.v29360,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 12), (blockIndex 210), ByShape.mark12, ByShape.mark210, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 12), (blockIndex 211), ByShape.mark12, ByShape.mark211, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29384,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 12), (blockIndex 212), ByShape.mark12, ByShape.mark212, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29379,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 12), (blockIndex 213), ByShape.mark12, ByShape.mark213, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 12), (blockIndex 214), ByShape.mark12, ByShape.mark214, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 12), (blockIndex 215), ByShape.mark12, ByShape.mark215, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 12), (blockIndex 216), ByShape.mark12, ByShape.mark216, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 12), (blockIndex 217), ByShape.mark12, ByShape.mark217, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 12), (blockIndex 218), ByShape.mark12, ByShape.mark218, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29438,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 12), (blockIndex 219), ByShape.mark12, ByShape.mark219, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v29417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 12), (blockIndex 220), ByShape.mark12, ByShape.mark220, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29460,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 12), (blockIndex 221), ByShape.mark12, ByShape.mark221, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23104,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29462,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 12), (blockIndex 222), ByShape.mark12, ByShape.mark222, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23103,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29457,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 12), (blockIndex 223), ByShape.mark12, ByShape.mark223, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29461,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 12), (blockIndex 224), ByShape.mark12, ByShape.mark224, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v29456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 12), (blockIndex 225), ByShape.mark12, ByShape.mark225, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23104,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v29458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 12), (blockIndex 226), ByShape.mark12, ByShape.mark226, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 12), (blockIndex 227), ByShape.mark12, ByShape.mark227, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 12), (blockIndex 228), ByShape.mark12, ByShape.mark228, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 12), (blockIndex 229), ByShape.mark12, ByShape.mark229, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29730,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 12), (blockIndex 230), ByShape.mark12, ByShape.mark230, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25657,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 12), (blockIndex 231), ByShape.mark12, ByShape.mark231, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29732,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 12), (blockIndex 232), ByShape.mark12, ByShape.mark232, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 12), (blockIndex 233), ByShape.mark12, ByShape.mark233, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 12), (blockIndex 234), ByShape.mark12, ByShape.mark234, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29768,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 12), (blockIndex 235), ByShape.mark12, ByShape.mark235, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29777,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 12), (blockIndex 236), ByShape.mark12, ByShape.mark236, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29785,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 12), (blockIndex 237), ByShape.mark12, ByShape.mark237, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29758,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 12), (blockIndex 238), ByShape.mark12, ByShape.mark238, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 12), (blockIndex 239), ByShape.mark12, ByShape.mark239, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29797,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 12), (blockIndex 240), ByShape.mark12, ByShape.mark240, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives2880
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives2912


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 241), ByShape.mark12, ByShape.mark241, ByShape.template186, [
      (EN.Certificate.SharedKeys.v25714,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
      (EN.Certificate.SharedKeys.v29793,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 12), (blockIndex 242), ByShape.mark12, ByShape.mark242, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 12), (blockIndex 243), ByShape.mark12, ByShape.mark243, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26109,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29907,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 12), (blockIndex 244), ByShape.mark12, ByShape.mark244, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26118,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29917,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 12), (blockIndex 245), ByShape.mark12, ByShape.mark245, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26126,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29925,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 12), (blockIndex 246), ByShape.mark12, ByShape.mark246, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 12), (blockIndex 247), ByShape.mark12, ByShape.mark247, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 12), (blockIndex 248), ByShape.mark12, ByShape.mark248, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29911,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 12), (blockIndex 249), ByShape.mark12, ByShape.mark249, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 12), (blockIndex 250), ByShape.mark12, ByShape.mark250, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29920,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 12), (blockIndex 251), ByShape.mark12, ByShape.mark251, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29927,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 12), (blockIndex 252), ByShape.mark12, ByShape.mark252, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 12), (blockIndex 253), ByShape.mark12, ByShape.mark253, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 12), (blockIndex 254), ByShape.mark12, ByShape.mark254, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 12), (blockIndex 255), ByShape.mark12, ByShape.mark255, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 12), (blockIndex 256), ByShape.mark12, ByShape.mark256, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 12), (blockIndex 257), ByShape.mark12, ByShape.mark257, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 12), (blockIndex 258), ByShape.mark12, ByShape.mark258, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 12), (blockIndex 259), ByShape.mark12, ByShape.mark259, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 12), (blockIndex 260), ByShape.mark12, ByShape.mark260, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 12), (blockIndex 261), ByShape.mark12, ByShape.mark261, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 12), (blockIndex 262), ByShape.mark12, ByShape.mark262, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v29991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 12), (blockIndex 263), ByShape.mark12, ByShape.mark263, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 12), (blockIndex 264), ByShape.mark12, ByShape.mark264, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 12), (blockIndex 265), ByShape.mark12, ByShape.mark265, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 12), (blockIndex 266), ByShape.mark12, ByShape.mark266, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 12), (blockIndex 267), ByShape.mark12, ByShape.mark267, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 12), (blockIndex 268), ByShape.mark12, ByShape.mark268, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v29995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1020)]⟩,
     ⟨(blockIndex 12), (blockIndex 269), ByShape.mark12, ByShape.mark269, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v30004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1020)]⟩,
     ⟨(blockIndex 12), (blockIndex 270), ByShape.mark12, ByShape.mark270, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v30011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1020)]⟩,
     ⟨(blockIndex 12), (blockIndex 271), ByShape.mark12, ByShape.mark271, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 12), (blockIndex 272), ByShape.mark12, ByShape.mark272, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives2912
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives2944


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 273), ByShape.mark12, ByShape.mark273, ByShape.template190, [
      (EN.Certificate.SharedKeys.v26339,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
      (EN.Certificate.SharedKeys.v30044,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 12), (blockIndex 274), ByShape.mark12, ByShape.mark274, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 12), (blockIndex 275), ByShape.mark12, ByShape.mark275, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 12), (blockIndex 276), ByShape.mark12, ByShape.mark276, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 12), (blockIndex 277), ByShape.mark12, ByShape.mark277, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 12), (blockIndex 278), ByShape.mark12, ByShape.mark278, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 12), (blockIndex 279), ByShape.mark12, ByShape.mark279, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 12), (blockIndex 280), ByShape.mark12, ByShape.mark280, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 12), (blockIndex 281), ByShape.mark12, ByShape.mark281, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30120,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 12), (blockIndex 282), ByShape.mark12, ByShape.mark282, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27065,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30126,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 12), (blockIndex 283), ByShape.mark12, ByShape.mark283, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27074,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 12), (blockIndex 284), ByShape.mark12, ByShape.mark284, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27087,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 12), (blockIndex 285), ByShape.mark12, ByShape.mark285, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 12), (blockIndex 286), ByShape.mark12, ByShape.mark286, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 12), (blockIndex 287), ByShape.mark12, ByShape.mark287, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 12), (blockIndex 288), ByShape.mark12, ByShape.mark288, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27084,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 12), (blockIndex 289), ByShape.mark12, ByShape.mark289, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 12), (blockIndex 290), ByShape.mark12, ByShape.mark290, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 12), (blockIndex 291), ByShape.mark12, ByShape.mark291, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27133,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 12), (blockIndex 292), ByShape.mark12, ByShape.mark292, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 12), (blockIndex 293), ByShape.mark12, ByShape.mark293, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 12), (blockIndex 294), ByShape.mark12, ByShape.mark294, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27122,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 12), (blockIndex 295), ByShape.mark12, ByShape.mark295, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 12), (blockIndex 296), ByShape.mark12, ByShape.mark296, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 12), (blockIndex 297), ByShape.mark12, ByShape.mark297, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27161,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 12), (blockIndex 298), ByShape.mark12, ByShape.mark298, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 12), (blockIndex 299), ByShape.mark12, ByShape.mark299, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 12), (blockIndex 300), ByShape.mark12, ByShape.mark300, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 12), (blockIndex 301), ByShape.mark12, ByShape.mark301, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 13), (blockIndex 13), ByShape.mark13, ByShape.mark13, ByShape.template37, [
       (EN.Certificate.SharedKeys.v02634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 14), ByShape.mark13, ByShape.mark14, ByShape.template38, [
       (EN.Certificate.SharedKeys.v05650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 13), (blockIndex 15), ByShape.mark13, ByShape.mark15, ByShape.template37, [
       (EN.Certificate.SharedKeys.v02655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives2944
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives2976


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 16), ByShape.mark13, ByShape.mark16, ByShape.template38, [
      (EN.Certificate.SharedKeys.v05657,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 13), (blockIndex 17), ByShape.mark13, ByShape.mark17, ByShape.template37, [
       (EN.Certificate.SharedKeys.v02710,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 18), ByShape.mark13, ByShape.mark18, ByShape.template38, [
       (EN.Certificate.SharedKeys.v05664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 13), (blockIndex 19), ByShape.mark13, ByShape.mark19, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 20), ByShape.mark13, ByShape.mark20, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 13), (blockIndex 21), ByShape.mark13, ByShape.mark21, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 13), (blockIndex 22), ByShape.mark13, ByShape.mark22, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 13), (blockIndex 23), ByShape.mark13, ByShape.mark23, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 24), ByShape.mark13, ByShape.mark24, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 13), (blockIndex 25), ByShape.mark13, ByShape.mark25, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02639,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 26), ByShape.mark13, ByShape.mark26, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05544,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 13), (blockIndex 27), ByShape.mark13, ByShape.mark27, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 28), ByShape.mark13, ByShape.mark28, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 13), (blockIndex 29), ByShape.mark13, ByShape.mark29, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 13), (blockIndex 30), ByShape.mark13, ByShape.mark30, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 31), ByShape.mark13, ByShape.mark31, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05579,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 13), (blockIndex 32), ByShape.mark13, ByShape.mark32, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 13), (blockIndex 33), ByShape.mark13, ByShape.mark33, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 13), (blockIndex 34), ByShape.mark13, ByShape.mark34, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 13), (blockIndex 35), ByShape.mark13, ByShape.mark35, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 13), (blockIndex 36), ByShape.mark13, ByShape.mark36, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 13), (blockIndex 37), ByShape.mark13, ByShape.mark37, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 13), (blockIndex 38), ByShape.mark13, ByShape.mark38, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 13), (blockIndex 39), ByShape.mark13, ByShape.mark39, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 13), (blockIndex 40), ByShape.mark13, ByShape.mark40, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 41), ByShape.mark13, ByShape.mark41, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 13), (blockIndex 42), ByShape.mark13, ByShape.mark42, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 43), ByShape.mark13, ByShape.mark43, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 13), (blockIndex 44), ByShape.mark13, ByShape.mark44, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02687,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 45), ByShape.mark13, ByShape.mark45, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 13), (blockIndex 46), ByShape.mark13, ByShape.mark46, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02632,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 47), ByShape.mark13, ByShape.mark47, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives2976
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3008


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 48), ByShape.mark13, ByShape.mark48, ByShape.template42, [
      (EN.Certificate.SharedKeys.v02653,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 49), ByShape.mark13, ByShape.mark49, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 13), (blockIndex 50), ByShape.mark13, ByShape.mark50, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 51), ByShape.mark13, ByShape.mark51, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 13), (blockIndex 52), ByShape.mark13, ByShape.mark52, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 13), (blockIndex 53), ByShape.mark13, ByShape.mark53, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07735,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 13), (blockIndex 54), ByShape.mark13, ByShape.mark54, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 13), (blockIndex 55), ByShape.mark13, ByShape.mark55, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07767,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 13), (blockIndex 56), ByShape.mark13, ByShape.mark56, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 13), (blockIndex 57), ByShape.mark13, ByShape.mark57, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 13), (blockIndex 58), ByShape.mark13, ByShape.mark58, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07840,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 13), (blockIndex 59), ByShape.mark13, ByShape.mark59, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 13), (blockIndex 60), ByShape.mark13, ByShape.mark60, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 13), (blockIndex 61), ByShape.mark13, ByShape.mark61, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09622,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 13), (blockIndex 62), ByShape.mark13, ByShape.mark62, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 13), (blockIndex 63), ByShape.mark13, ByShape.mark63, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 13), (blockIndex 64), ByShape.mark13, ByShape.mark64, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 13), (blockIndex 65), ByShape.mark13, ByShape.mark65, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 13), (blockIndex 66), ByShape.mark13, ByShape.mark66, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 13), (blockIndex 67), ByShape.mark13, ByShape.mark67, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 13), (blockIndex 68), ByShape.mark13, ByShape.mark68, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 13), (blockIndex 69), ByShape.mark13, ByShape.mark69, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 13), (blockIndex 70), ByShape.mark13, ByShape.mark70, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10550,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 13), (blockIndex 71), ByShape.mark13, ByShape.mark71, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10592,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 13), (blockIndex 72), ByShape.mark13, ByShape.mark72, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 13), (blockIndex 73), ByShape.mark13, ByShape.mark73, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 13), (blockIndex 74), ByShape.mark13, ByShape.mark74, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 13), (blockIndex 75), ByShape.mark13, ByShape.mark75, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 13), (blockIndex 76), ByShape.mark13, ByShape.mark76, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 13), (blockIndex 77), ByShape.mark13, ByShape.mark77, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 13), (blockIndex 78), ByShape.mark13, ByShape.mark78, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 79), ByShape.mark13, ByShape.mark79, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3008
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3040


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 80), ByShape.mark13, ByShape.mark80, ByShape.template47, [
      (EN.Certificate.SharedKeys.v02672,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 81), ByShape.mark13, ByShape.mark81, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 13), (blockIndex 82), ByShape.mark13, ByShape.mark82, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 83), ByShape.mark13, ByShape.mark83, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06393,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 13), (blockIndex 84), ByShape.mark13, ByShape.mark84, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 85), ByShape.mark13, ByShape.mark85, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 13), (blockIndex 86), ByShape.mark13, ByShape.mark86, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 87), ByShape.mark13, ByShape.mark87, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 13), (blockIndex 88), ByShape.mark13, ByShape.mark88, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 89), ByShape.mark13, ByShape.mark89, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 13), (blockIndex 90), ByShape.mark13, ByShape.mark90, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 13), (blockIndex 91), ByShape.mark13, ByShape.mark91, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 13), (blockIndex 92), ByShape.mark13, ByShape.mark92, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 13), (blockIndex 93), ByShape.mark13, ByShape.mark93, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 13), (blockIndex 94), ByShape.mark13, ByShape.mark94, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 13), (blockIndex 95), ByShape.mark13, ByShape.mark95, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 13), (blockIndex 96), ByShape.mark13, ByShape.mark96, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 13), (blockIndex 97), ByShape.mark13, ByShape.mark97, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 13), (blockIndex 98), ByShape.mark13, ByShape.mark98, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 13), (blockIndex 99), ByShape.mark13, ByShape.mark99, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 13), (blockIndex 100), ByShape.mark13, ByShape.mark100, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 13), (blockIndex 101), ByShape.mark13, ByShape.mark101, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 13), (blockIndex 102), ByShape.mark13, ByShape.mark102, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07785,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 13), (blockIndex 103), ByShape.mark13, ByShape.mark103, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 13), (blockIndex 104), ByShape.mark13, ByShape.mark104, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07791,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 13), (blockIndex 105), ByShape.mark13, ByShape.mark105, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 13), (blockIndex 106), ByShape.mark13, ByShape.mark106, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07812,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 13), (blockIndex 107), ByShape.mark13, ByShape.mark107, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 108), ByShape.mark13, ByShape.mark108, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 109), ByShape.mark13, ByShape.mark109, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10563,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 110), ByShape.mark13, ByShape.mark110, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 111), ByShape.mark13, ByShape.mark111, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10535,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3040
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3072


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 112), ByShape.mark13, ByShape.mark112, ByShape.template51, [
      (EN.Certificate.SharedKeys.v10542,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 113), ByShape.mark13, ByShape.mark113, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 114), ByShape.mark13, ByShape.mark114, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 115), ByShape.mark13, ByShape.mark115, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 116), ByShape.mark13, ByShape.mark116, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12526,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 13), (blockIndex 117), ByShape.mark13, ByShape.mark117, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 13), (blockIndex 118), ByShape.mark13, ByShape.mark118, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 13), (blockIndex 119), ByShape.mark13, ByShape.mark119, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12548,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 13), (blockIndex 120), ByShape.mark13, ByShape.mark120, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12554,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 13), (blockIndex 121), ByShape.mark13, ByShape.mark121, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 13), (blockIndex 122), ByShape.mark13, ByShape.mark122, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 13), (blockIndex 123), ByShape.mark13, ByShape.mark123, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12563,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 13), (blockIndex 124), ByShape.mark13, ByShape.mark124, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12854,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 13), (blockIndex 125), ByShape.mark13, ByShape.mark125, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12900,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 13), (blockIndex 126), ByShape.mark13, ByShape.mark126, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 13), (blockIndex 127), ByShape.mark13, ByShape.mark127, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12900,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 13), (blockIndex 128), ByShape.mark13, ByShape.mark128, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 13), (blockIndex 129), ByShape.mark13, ByShape.mark129, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 13), (blockIndex 130), ByShape.mark13, ByShape.mark130, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 13), (blockIndex 131), ByShape.mark13, ByShape.mark131, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 13), (blockIndex 132), ByShape.mark13, ByShape.mark132, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 13), (blockIndex 133), ByShape.mark13, ByShape.mark133, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 13), (blockIndex 134), ByShape.mark13, ByShape.mark134, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12899,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 13), (blockIndex 135), ByShape.mark13, ByShape.mark135, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12906,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 13), (blockIndex 136), ByShape.mark13, ByShape.mark136, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12879,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 13), (blockIndex 137), ByShape.mark13, ByShape.mark137, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12892,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 13), (blockIndex 138), ByShape.mark13, ByShape.mark138, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12885,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 13), (blockIndex 139), ByShape.mark13, ByShape.mark139, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 13), (blockIndex 140), ByShape.mark13, ByShape.mark140, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12927,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 13), (blockIndex 141), ByShape.mark13, ByShape.mark141, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12920,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 13), (blockIndex 142), ByShape.mark13, ByShape.mark142, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 13), (blockIndex 143), ByShape.mark13, ByShape.mark143, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13740,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3072
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3104


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 144), ByShape.mark13, ByShape.mark144, ByShape.template84, [
      (EN.Certificate.SharedKeys.v13746,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 13), (blockIndex 145), ByShape.mark13, ByShape.mark145, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 13), (blockIndex 146), ByShape.mark13, ByShape.mark146, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 13), (blockIndex 147), ByShape.mark13, ByShape.mark147, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13734,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 13), (blockIndex 148), ByShape.mark13, ByShape.mark148, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 13), (blockIndex 149), ByShape.mark13, ByShape.mark149, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13767,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 13), (blockIndex 150), ByShape.mark13, ByShape.mark150, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13760,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 13), (blockIndex 151), ByShape.mark13, ByShape.mark151, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13753,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 13), (blockIndex 152), ByShape.mark13, ByShape.mark152, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02576,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 153), ByShape.mark13, ByShape.mark153, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 13), (blockIndex 154), ByShape.mark13, ByShape.mark154, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 155), ByShape.mark13, ByShape.mark155, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 13), (blockIndex 156), ByShape.mark13, ByShape.mark156, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 157), ByShape.mark13, ByShape.mark157, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 13), (blockIndex 158), ByShape.mark13, ByShape.mark158, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02631,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 159), ByShape.mark13, ByShape.mark159, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 13), (blockIndex 160), ByShape.mark13, ByShape.mark160, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 161), ByShape.mark13, ByShape.mark161, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 13), (blockIndex 162), ByShape.mark13, ByShape.mark162, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 13), (blockIndex 163), ByShape.mark13, ByShape.mark163, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 13), (blockIndex 164), ByShape.mark13, ByShape.mark164, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 13), (blockIndex 165), ByShape.mark13, ByShape.mark165, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09896,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 13), (blockIndex 166), ByShape.mark13, ByShape.mark166, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 13), (blockIndex 167), ByShape.mark13, ByShape.mark167, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 13), (blockIndex 168), ByShape.mark13, ByShape.mark168, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 13), (blockIndex 169), ByShape.mark13, ByShape.mark169, ByShape.template87, [
       (EN.Certificate.SharedKeys.v10036,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 13), (blockIndex 170), ByShape.mark13, ByShape.mark170, ByShape.template87, [
       (EN.Certificate.SharedKeys.v10001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 13), (blockIndex 171), ByShape.mark13, ByShape.mark171, ByShape.template87, [
       (EN.Certificate.SharedKeys.v10043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 13), (blockIndex 172), ByShape.mark13, ByShape.mark172, ByShape.template87, [
       (EN.Certificate.SharedKeys.v10022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 13), (blockIndex 173), ByShape.mark13, ByShape.mark173, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09865,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 13), (blockIndex 174), ByShape.mark13, ByShape.mark174, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 13), (blockIndex 175), ByShape.mark13, ByShape.mark175, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09921,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3104
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3136


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 176), ByShape.mark13, ByShape.mark176, ByShape.template88, [
      (EN.Certificate.SharedKeys.v09907,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 13), (blockIndex 177), ByShape.mark13, ByShape.mark177, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 13), (blockIndex 178), ByShape.mark13, ByShape.mark178, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 13), (blockIndex 179), ByShape.mark13, ByShape.mark179, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 13), (blockIndex 180), ByShape.mark13, ByShape.mark180, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 13), (blockIndex 181), ByShape.mark13, ByShape.mark181, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 13), (blockIndex 182), ByShape.mark13, ByShape.mark182, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 13), (blockIndex 183), ByShape.mark13, ByShape.mark183, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 13), (blockIndex 184), ByShape.mark13, ByShape.mark184, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 13), (blockIndex 185), ByShape.mark13, ByShape.mark185, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 13), (blockIndex 186), ByShape.mark13, ByShape.mark186, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13072,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 13), (blockIndex 187), ByShape.mark13, ByShape.mark187, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13072,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 13), (blockIndex 188), ByShape.mark13, ByShape.mark188, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13118,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 13), (blockIndex 189), ByShape.mark13, ByShape.mark189, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13124,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 13), (blockIndex 190), ByShape.mark13, ByShape.mark190, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 13), (blockIndex 191), ByShape.mark13, ByShape.mark191, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 13), (blockIndex 192), ByShape.mark13, ByShape.mark192, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 13), (blockIndex 193), ByShape.mark13, ByShape.mark193, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10279,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 13), (blockIndex 194), ByShape.mark13, ByShape.mark194, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10297,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 13), (blockIndex 195), ByShape.mark13, ByShape.mark195, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 13), (blockIndex 196), ByShape.mark13, ByShape.mark196, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 13), (blockIndex 197), ByShape.mark13, ByShape.mark197, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 13), (blockIndex 198), ByShape.mark13, ByShape.mark198, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 13), (blockIndex 199), ByShape.mark13, ByShape.mark199, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 13), (blockIndex 200), ByShape.mark13, ByShape.mark200, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 13), (blockIndex 201), ByShape.mark13, ByShape.mark201, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 13), (blockIndex 202), ByShape.mark13, ByShape.mark202, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 13), (blockIndex 203), ByShape.mark13, ByShape.mark203, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 13), (blockIndex 204), ByShape.mark13, ByShape.mark204, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 13), (blockIndex 205), ByShape.mark13, ByShape.mark205, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 13), (blockIndex 206), ByShape.mark13, ByShape.mark206, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 13), (blockIndex 207), ByShape.mark13, ByShape.mark207, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3136
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3168


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 208), ByShape.mark13, ByShape.mark208, ByShape.template106, [
      (EN.Certificate.SharedKeys.v13496,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 13), (blockIndex 209), ByShape.mark13, ByShape.mark209, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13489,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 13), (blockIndex 210), ByShape.mark13, ByShape.mark210, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13463,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 13), (blockIndex 211), ByShape.mark13, ByShape.mark211, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13503,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 13), (blockIndex 212), ByShape.mark13, ByShape.mark212, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 13), (blockIndex 213), ByShape.mark13, ByShape.mark213, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13477,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 13), (blockIndex 214), ByShape.mark13, ByShape.mark214, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13470,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 13), (blockIndex 215), ByShape.mark13, ByShape.mark215, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13517,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 13), (blockIndex 216), ByShape.mark13, ByShape.mark216, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13859,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 13), (blockIndex 217), ByShape.mark13, ByShape.mark217, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13945,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 13), (blockIndex 218), ByShape.mark13, ByShape.mark218, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 13), (blockIndex 219), ByShape.mark13, ByShape.mark219, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13866,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 13), (blockIndex 220), ByShape.mark13, ByShape.mark220, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 13), (blockIndex 221), ByShape.mark13, ByShape.mark221, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 13), (blockIndex 222), ByShape.mark13, ByShape.mark222, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 13), (blockIndex 223), ByShape.mark13, ByShape.mark223, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 13), (blockIndex 224), ByShape.mark13, ByShape.mark224, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 13), (blockIndex 225), ByShape.mark13, ByShape.mark225, ByShape.template107, [
       (EN.Certificate.SharedKeys.v14005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 13), (blockIndex 226), ByShape.mark13, ByShape.mark226, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 13), (blockIndex 227), ByShape.mark13, ByShape.mark227, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 13), (blockIndex 228), ByShape.mark13, ByShape.mark228, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 13), (blockIndex 229), ByShape.mark13, ByShape.mark229, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10402,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 13), (blockIndex 230), ByShape.mark13, ByShape.mark230, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 13), (blockIndex 231), ByShape.mark13, ByShape.mark231, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 13), (blockIndex 232), ByShape.mark13, ByShape.mark232, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 13), (blockIndex 233), ByShape.mark13, ByShape.mark233, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 13), (blockIndex 234), ByShape.mark13, ByShape.mark234, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13476,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 13), (blockIndex 235), ByShape.mark13, ByShape.mark235, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 13), (blockIndex 236), ByShape.mark13, ByShape.mark236, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13589,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 13), (blockIndex 237), ByShape.mark13, ByShape.mark237, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13582,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 13), (blockIndex 238), ByShape.mark13, ByShape.mark238, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 13), (blockIndex 239), ByShape.mark13, ByShape.mark239, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13530,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3168
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3200


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 240), ByShape.mark13, ByShape.mark240, ByShape.template109, [
      (EN.Certificate.SharedKeys.v13576,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 13), (blockIndex 241), ByShape.mark13, ByShape.mark241, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 13), (blockIndex 242), ByShape.mark13, ByShape.mark242, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 13), (blockIndex 243), ByShape.mark13, ByShape.mark243, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 13), (blockIndex 244), ByShape.mark13, ByShape.mark244, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 13), (blockIndex 245), ByShape.mark13, ByShape.mark245, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 13), (blockIndex 246), ByShape.mark13, ByShape.mark246, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 13), (blockIndex 247), ByShape.mark13, ByShape.mark247, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11091,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 13), (blockIndex 248), ByShape.mark13, ByShape.mark248, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11130,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 13), (blockIndex 249), ByShape.mark13, ByShape.mark249, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 13), (blockIndex 250), ByShape.mark13, ByShape.mark250, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 13), (blockIndex 251), ByShape.mark13, ByShape.mark251, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 13), (blockIndex 252), ByShape.mark13, ByShape.mark252, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13850,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 13), (blockIndex 253), ByShape.mark13, ByShape.mark253, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 13), (blockIndex 254), ByShape.mark13, ByShape.mark254, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 13), (blockIndex 255), ByShape.mark13, ByShape.mark255, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 13), (blockIndex 256), ByShape.mark13, ByShape.mark256, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 13), (blockIndex 257), ByShape.mark13, ByShape.mark257, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13904,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 13), (blockIndex 258), ByShape.mark13, ByShape.mark258, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13849,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 13), (blockIndex 259), ByShape.mark13, ByShape.mark259, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 13), (blockIndex 260), ByShape.mark13, ByShape.mark260, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 13), (blockIndex 261), ByShape.mark13, ByShape.mark261, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 13), (blockIndex 262), ByShape.mark13, ByShape.mark262, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 13), (blockIndex 263), ByShape.mark13, ByShape.mark263, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 13), (blockIndex 264), ByShape.mark13, ByShape.mark264, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 13), (blockIndex 265), ByShape.mark13, ByShape.mark265, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14680,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 13), (blockIndex 266), ByShape.mark13, ByShape.mark266, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 13), (blockIndex 267), ByShape.mark13, ByShape.mark267, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 13), (blockIndex 268), ByShape.mark13, ByShape.mark268, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 13), (blockIndex 269), ByShape.mark13, ByShape.mark269, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 13), (blockIndex 270), ByShape.mark13, ByShape.mark270, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14683,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 13), (blockIndex 271), ByShape.mark13, ByShape.mark271, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14765,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3200
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3232


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 272), ByShape.mark13, ByShape.mark272, ByShape.template127, [
      (EN.Certificate.SharedKeys.v14843,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 13), (blockIndex 273), ByShape.mark13, ByShape.mark273, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14811,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 13), (blockIndex 274), ByShape.mark13, ByShape.mark274, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 13), (blockIndex 275), ByShape.mark13, ByShape.mark275, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14861,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 13), (blockIndex 276), ByShape.mark13, ByShape.mark276, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14867,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 13), (blockIndex 277), ByShape.mark13, ByShape.mark277, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14868,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 13), (blockIndex 278), ByShape.mark13, ByShape.mark278, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 13), (blockIndex 279), ByShape.mark13, ByShape.mark279, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14810,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 13), (blockIndex 280), ByShape.mark13, ByShape.mark280, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 13), (blockIndex 281), ByShape.mark13, ByShape.mark281, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 13), (blockIndex 282), ByShape.mark13, ByShape.mark282, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14840,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 13), (blockIndex 283), ByShape.mark13, ByShape.mark283, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14854,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 13), (blockIndex 284), ByShape.mark13, ByShape.mark284, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14829,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 13), (blockIndex 285), ByShape.mark13, ByShape.mark285, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 13), (blockIndex 286), ByShape.mark13, ByShape.mark286, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14705,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 13), (blockIndex 287), ByShape.mark13, ByShape.mark287, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 13), (blockIndex 288), ByShape.mark13, ByShape.mark288, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 13), (blockIndex 289), ByShape.mark13, ByShape.mark289, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14749,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 13), (blockIndex 290), ByShape.mark13, ByShape.mark290, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 13), (blockIndex 291), ByShape.mark13, ByShape.mark291, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 292), ByShape.mark13, ByShape.mark292, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 293), ByShape.mark13, ByShape.mark293, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15092,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 294), ByShape.mark13, ByShape.mark294, ByShape.template129, [
       (EN.Certificate.SharedKeys.v14939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 13), (blockIndex 295), ByShape.mark13, ByShape.mark295, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15073,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 296), ByShape.mark13, ByShape.mark296, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 297), ByShape.mark13, ByShape.mark297, ByShape.template129, [
       (EN.Certificate.SharedKeys.v14924,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 298), ByShape.mark13, ByShape.mark298, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 299), ByShape.mark13, ByShape.mark299, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 13), (blockIndex 300), ByShape.mark13, ByShape.mark300, ByShape.template129, [
       (EN.Certificate.SharedKeys.v14985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 301), ByShape.mark13, ByShape.mark301, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 14), (blockIndex 14), ByShape.mark14, ByShape.mark14, ByShape.template130, [
       (EN.Certificate.SharedKeys.v16370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove72),
       (EN.Certificate.SharedKeys.v24589,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove681)]⟩,
     ⟨(blockIndex 14), (blockIndex 15), ByShape.mark14, ByShape.mark15, ByShape.template131, [
       (EN.Certificate.SharedKeys.v05657,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3232
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3264


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 16), ByShape.mark14, ByShape.mark16, ByShape.template130, [
      (EN.Certificate.SharedKeys.v16371,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove72),
      (EN.Certificate.SharedKeys.v24590,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove681)]⟩,
     ⟨(blockIndex 14), (blockIndex 17), ByShape.mark14, ByShape.mark17, ByShape.template131, [
       (EN.Certificate.SharedKeys.v05664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 18), ByShape.mark14, ByShape.mark18, ByShape.template130, [
       (EN.Certificate.SharedKeys.v16372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove72),
       (EN.Certificate.SharedKeys.v24591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove681)]⟩,
     ⟨(blockIndex 14), (blockIndex 19), ByShape.mark14, ByShape.mark19, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 20), ByShape.mark14, ByShape.mark20, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24870,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove685)]⟩,
     ⟨(blockIndex 14), (blockIndex 21), ByShape.mark14, ByShape.mark21, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 22), ByShape.mark14, ByShape.mark22, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16920,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24877,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 14), (blockIndex 23), ByShape.mark14, ByShape.mark23, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05600,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 24), ByShape.mark14, ByShape.mark24, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16921,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24878,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove685)]⟩,
     ⟨(blockIndex 14), (blockIndex 25), ByShape.mark14, ByShape.mark25, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 26), ByShape.mark14, ByShape.mark26, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16917,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24873,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove685)]⟩,
     ⟨(blockIndex 14), (blockIndex 27), ByShape.mark14, ByShape.mark27, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 28), ByShape.mark14, ByShape.mark28, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16918,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24875,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove685)]⟩,
     ⟨(blockIndex 14), (blockIndex 29), ByShape.mark14, ByShape.mark29, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16919,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24874,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove685)]⟩,
     ⟨(blockIndex 14), (blockIndex 30), ByShape.mark14, ByShape.mark30, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 31), ByShape.mark14, ByShape.mark31, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16923,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24880,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove685)]⟩,
     ⟨(blockIndex 14), (blockIndex 32), ByShape.mark14, ByShape.mark32, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 14), (blockIndex 33), ByShape.mark14, ByShape.mark33, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24954,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 14), (blockIndex 34), ByShape.mark14, ByShape.mark34, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 14), (blockIndex 35), ByShape.mark14, ByShape.mark35, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v24946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 14), (blockIndex 36), ByShape.mark14, ByShape.mark36, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 14), (blockIndex 37), ByShape.mark14, ByShape.mark37, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 14), (blockIndex 38), ByShape.mark14, ByShape.mark38, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v24972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 14), (blockIndex 39), ByShape.mark14, ByShape.mark39, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17161,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 14), (blockIndex 40), ByShape.mark14, ByShape.mark40, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05522,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 41), ByShape.mark14, ByShape.mark41, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24890,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 14), (blockIndex 42), ByShape.mark14, ByShape.mark42, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 43), ByShape.mark14, ByShape.mark43, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24911,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 14), (blockIndex 44), ByShape.mark14, ByShape.mark44, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 45), ByShape.mark14, ByShape.mark45, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16944,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24905,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 14), (blockIndex 46), ByShape.mark14, ByShape.mark46, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 47), ByShape.mark14, ByShape.mark47, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24916,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3264
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3296


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 48), ByShape.mark14, ByShape.mark48, ByShape.template135, [
      (EN.Certificate.SharedKeys.v05655,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 49), ByShape.mark14, ByShape.mark49, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24919,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 14), (blockIndex 50), ByShape.mark14, ByShape.mark50, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 51), ByShape.mark14, ByShape.mark51, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24918,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 14), (blockIndex 52), ByShape.mark14, ByShape.mark52, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24917,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 14), (blockIndex 53), ByShape.mark14, ByShape.mark53, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17170,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 14), (blockIndex 54), ByShape.mark14, ByShape.mark54, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v25005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 14), (blockIndex 55), ByShape.mark14, ByShape.mark55, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v25000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 14), (blockIndex 56), ByShape.mark14, ByShape.mark56, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v24992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 14), (blockIndex 57), ByShape.mark14, ByShape.mark57, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17190,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v25008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 14), (blockIndex 58), ByShape.mark14, ByShape.mark58, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v25011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 14), (blockIndex 59), ByShape.mark14, ByShape.mark59, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v25010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 14), (blockIndex 60), ByShape.mark14, ByShape.mark60, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v25009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 14), (blockIndex 61), ByShape.mark14, ByShape.mark61, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 14), (blockIndex 62), ByShape.mark14, ByShape.mark62, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 14), (blockIndex 63), ByShape.mark14, ByShape.mark63, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 14), (blockIndex 64), ByShape.mark14, ByShape.mark64, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 14), (blockIndex 65), ByShape.mark14, ByShape.mark65, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 14), (blockIndex 66), ByShape.mark14, ByShape.mark66, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 14), (blockIndex 67), ByShape.mark14, ByShape.mark67, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 14), (blockIndex 68), ByShape.mark14, ByShape.mark68, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18666,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 14), (blockIndex 69), ByShape.mark14, ByShape.mark69, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 14), (blockIndex 70), ByShape.mark14, ByShape.mark70, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18758,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 14), (blockIndex 71), ByShape.mark14, ByShape.mark71, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18765,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 14), (blockIndex 72), ByShape.mark14, ByShape.mark72, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18750,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 14), (blockIndex 73), ByShape.mark14, ByShape.mark73, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18776,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 14), (blockIndex 74), ByShape.mark14, ByShape.mark74, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18778,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 14), (blockIndex 75), ByShape.mark14, ByShape.mark75, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18777,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 14), (blockIndex 76), ByShape.mark14, ByShape.mark76, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18780,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 14), (blockIndex 77), ByShape.mark14, ByShape.mark77, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18779,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 14), (blockIndex 78), ByShape.mark14, ByShape.mark78, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 79), ByShape.mark14, ByShape.mark79, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18032,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3296
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3328


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 80), ByShape.mark14, ByShape.mark80, ByShape.template140, [
      (EN.Certificate.SharedKeys.v05563,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 81), ByShape.mark14, ByShape.mark81, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27477,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 14), (blockIndex 82), ByShape.mark14, ByShape.mark82, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05598,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 83), ByShape.mark14, ByShape.mark83, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27490,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 14), (blockIndex 84), ByShape.mark14, ByShape.mark84, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 85), ByShape.mark14, ByShape.mark85, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 14), (blockIndex 86), ByShape.mark14, ByShape.mark86, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 87), ByShape.mark14, ByShape.mark87, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 14), (blockIndex 88), ByShape.mark14, ByShape.mark88, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 89), ByShape.mark14, ByShape.mark89, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 14), (blockIndex 90), ByShape.mark14, ByShape.mark90, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 14), (blockIndex 91), ByShape.mark14, ByShape.mark91, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 14), (blockIndex 92), ByShape.mark14, ByShape.mark92, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v27577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 14), (blockIndex 93), ByShape.mark14, ByShape.mark93, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v27590,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 14), (blockIndex 94), ByShape.mark14, ByShape.mark94, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27569,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 14), (blockIndex 95), ByShape.mark14, ByShape.mark95, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27595,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 14), (blockIndex 96), ByShape.mark14, ByShape.mark96, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 14), (blockIndex 97), ByShape.mark14, ByShape.mark97, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 14), (blockIndex 98), ByShape.mark14, ByShape.mark98, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27597,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 14), (blockIndex 99), ByShape.mark14, ByShape.mark99, ByShape.template143, [
       (EN.Certificate.SharedKeys.v18990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 14), (blockIndex 100), ByShape.mark14, ByShape.mark100, ByShape.template143, [
       (EN.Certificate.SharedKeys.v18996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27792,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 14), (blockIndex 101), ByShape.mark14, ByShape.mark101, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 14), (blockIndex 102), ByShape.mark14, ByShape.mark102, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27797,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 14), (blockIndex 103), ByShape.mark14, ByShape.mark103, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 14), (blockIndex 104), ByShape.mark14, ByShape.mark104, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 14), (blockIndex 105), ByShape.mark14, ByShape.mark105, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27802,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 14), (blockIndex 106), ByShape.mark14, ByShape.mark106, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27801,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 14), (blockIndex 107), ByShape.mark14, ByShape.mark107, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27874,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 14), (blockIndex 108), ByShape.mark14, ByShape.mark108, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27893,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 14), (blockIndex 109), ByShape.mark14, ByShape.mark109, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27908,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 14), (blockIndex 110), ByShape.mark14, ByShape.mark110, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27884,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 14), (blockIndex 111), ByShape.mark14, ByShape.mark111, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27919,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3328
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3360


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 112), ByShape.mark14, ByShape.mark112, ByShape.template160, [
      (EN.Certificate.SharedKeys.v19189,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
      (EN.Certificate.SharedKeys.v27920,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 14), (blockIndex 113), ByShape.mark14, ByShape.mark113, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 14), (blockIndex 114), ByShape.mark14, ByShape.mark114, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27923,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 14), (blockIndex 115), ByShape.mark14, ByShape.mark115, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19190,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27921,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 14), (blockIndex 116), ByShape.mark14, ByShape.mark116, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28540,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 14), (blockIndex 117), ByShape.mark14, ByShape.mark117, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22193,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 14), (blockIndex 118), ByShape.mark14, ByShape.mark118, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 14), (blockIndex 119), ByShape.mark14, ByShape.mark119, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28582,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 14), (blockIndex 120), ByShape.mark14, ByShape.mark120, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 14), (blockIndex 121), ByShape.mark14, ByShape.mark121, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 14), (blockIndex 122), ByShape.mark14, ByShape.mark122, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 14), (blockIndex 123), ByShape.mark14, ByShape.mark123, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28575,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 14), (blockIndex 124), ByShape.mark14, ByShape.mark124, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 14), (blockIndex 125), ByShape.mark14, ByShape.mark125, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 14), (blockIndex 126), ByShape.mark14, ByShape.mark126, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22376,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 14), (blockIndex 127), ByShape.mark14, ByShape.mark127, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v28596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 14), (blockIndex 128), ByShape.mark14, ByShape.mark128, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22385,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 14), (blockIndex 129), ByShape.mark14, ByShape.mark129, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 14), (blockIndex 130), ByShape.mark14, ByShape.mark130, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 14), (blockIndex 131), ByShape.mark14, ByShape.mark131, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v28636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 14), (blockIndex 132), ByShape.mark14, ByShape.mark132, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22388,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 14), (blockIndex 133), ByShape.mark14, ByShape.mark133, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22920,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 14), (blockIndex 134), ByShape.mark14, ByShape.mark134, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22927,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 14), (blockIndex 135), ByShape.mark14, ByShape.mark135, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 14), (blockIndex 136), ByShape.mark14, ByShape.mark136, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 14), (blockIndex 137), ByShape.mark14, ByShape.mark137, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22944,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 14), (blockIndex 138), ByShape.mark14, ByShape.mark138, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 14), (blockIndex 139), ByShape.mark14, ByShape.mark139, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 14), (blockIndex 140), ByShape.mark14, ByShape.mark140, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22945,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 14), (blockIndex 141), ByShape.mark14, ByShape.mark141, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 14), (blockIndex 142), ByShape.mark14, ByShape.mark142, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 14), (blockIndex 143), ByShape.mark14, ByShape.mark143, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23035,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3360
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3392


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 144), ByShape.mark14, ByShape.mark144, ByShape.template175, [
      (EN.Certificate.SharedKeys.v23043,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
      (EN.Certificate.SharedKeys.v29308,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 14), (blockIndex 145), ByShape.mark14, ByShape.mark145, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29278,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 14), (blockIndex 146), ByShape.mark14, ByShape.mark146, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 14), (blockIndex 147), ByShape.mark14, ByShape.mark147, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 14), (blockIndex 148), ByShape.mark14, ByShape.mark148, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 14), (blockIndex 149), ByShape.mark14, ByShape.mark149, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23065,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 14), (blockIndex 150), ByShape.mark14, ByShape.mark150, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 14), (blockIndex 151), ByShape.mark14, ByShape.mark151, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 14), (blockIndex 152), ByShape.mark14, ByShape.mark152, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 153), ByShape.mark14, ByShape.mark153, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 14), (blockIndex 154), ByShape.mark14, ByShape.mark154, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 155), ByShape.mark14, ByShape.mark155, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 14), (blockIndex 156), ByShape.mark14, ByShape.mark156, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05597,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 157), ByShape.mark14, ByShape.mark157, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 14), (blockIndex 158), ByShape.mark14, ByShape.mark158, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 159), ByShape.mark14, ByShape.mark159, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27626,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 14), (blockIndex 160), ByShape.mark14, ByShape.mark160, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 161), ByShape.mark14, ByShape.mark161, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 14), (blockIndex 162), ByShape.mark14, ByShape.mark162, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 163), ByShape.mark14, ByShape.mark163, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18117,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 14), (blockIndex 164), ByShape.mark14, ByShape.mark164, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 14), (blockIndex 165), ByShape.mark14, ByShape.mark165, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 14), (blockIndex 166), ByShape.mark14, ByShape.mark166, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27666,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 14), (blockIndex 167), ByShape.mark14, ByShape.mark167, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 14), (blockIndex 168), ByShape.mark14, ByShape.mark168, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 14), (blockIndex 169), ByShape.mark14, ByShape.mark169, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 14), (blockIndex 170), ByShape.mark14, ByShape.mark170, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 14), (blockIndex 171), ByShape.mark14, ByShape.mark171, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 14), (blockIndex 172), ByShape.mark14, ByShape.mark172, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 14), (blockIndex 173), ByShape.mark14, ByShape.mark173, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 14), (blockIndex 174), ByShape.mark14, ByShape.mark174, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 14), (blockIndex 175), ByShape.mark14, ByShape.mark175, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3392
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3424


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 176), ByShape.mark14, ByShape.mark176, ByShape.template179, [
      (EN.Certificate.SharedKeys.v22256,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
      (EN.Certificate.SharedKeys.v28703,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 14), (blockIndex 177), ByShape.mark14, ByShape.mark177, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28705,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 14), (blockIndex 178), ByShape.mark14, ByShape.mark178, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28691,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 14), (blockIndex 179), ByShape.mark14, ByShape.mark179, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 14), (blockIndex 180), ByShape.mark14, ByShape.mark180, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28696,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 14), (blockIndex 181), ByShape.mark14, ByShape.mark181, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22400,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 14), (blockIndex 182), ByShape.mark14, ByShape.mark182, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22415,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 14), (blockIndex 183), ByShape.mark14, ByShape.mark183, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28736,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 14), (blockIndex 184), ByShape.mark14, ByShape.mark184, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v28717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 14), (blockIndex 185), ByShape.mark14, ByShape.mark185, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 14), (blockIndex 186), ByShape.mark14, ByShape.mark186, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28771,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 14), (blockIndex 187), ByShape.mark14, ByShape.mark187, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v28757,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 14), (blockIndex 188), ByShape.mark14, ByShape.mark188, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 14), (blockIndex 189), ByShape.mark14, ByShape.mark189, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 14), (blockIndex 190), ByShape.mark14, ByShape.mark190, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 14), (blockIndex 191), ByShape.mark14, ByShape.mark191, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19117,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 14), (blockIndex 192), ByShape.mark14, ByShape.mark192, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 14), (blockIndex 193), ByShape.mark14, ByShape.mark193, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 14), (blockIndex 194), ByShape.mark14, ByShape.mark194, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 14), (blockIndex 195), ByShape.mark14, ByShape.mark195, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19130,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 14), (blockIndex 196), ByShape.mark14, ByShape.mark196, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 14), (blockIndex 197), ByShape.mark14, ByShape.mark197, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 14), (blockIndex 198), ByShape.mark14, ByShape.mark198, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 14), (blockIndex 199), ByShape.mark14, ByShape.mark199, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19277,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v28000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 14), (blockIndex 200), ByShape.mark14, ByShape.mark200, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 14), (blockIndex 201), ByShape.mark14, ByShape.mark201, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v27973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 14), (blockIndex 202), ByShape.mark14, ByShape.mark202, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v28025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 14), (blockIndex 203), ByShape.mark14, ByShape.mark203, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v28027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 14), (blockIndex 204), ByShape.mark14, ByShape.mark204, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v28026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 14), (blockIndex 205), ByShape.mark14, ByShape.mark205, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v28013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 14), (blockIndex 206), ByShape.mark14, ByShape.mark206, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v28018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 14), (blockIndex 207), ByShape.mark14, ByShape.mark207, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3424
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3456


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 208), ByShape.mark14, ByShape.mark208, ByShape.template183, [
      (EN.Certificate.SharedKeys.v22976,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
      (EN.Certificate.SharedKeys.v29374,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 14), (blockIndex 209), ByShape.mark14, ByShape.mark209, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 14), (blockIndex 210), ByShape.mark14, ByShape.mark210, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29407,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 14), (blockIndex 211), ByShape.mark14, ByShape.mark211, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 14), (blockIndex 212), ByShape.mark14, ByShape.mark212, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 14), (blockIndex 213), ByShape.mark14, ByShape.mark213, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 14), (blockIndex 214), ByShape.mark14, ByShape.mark214, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 14), (blockIndex 215), ByShape.mark14, ByShape.mark215, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29400,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 14), (blockIndex 216), ByShape.mark14, ByShape.mark216, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 14), (blockIndex 217), ByShape.mark14, ByShape.mark217, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29452,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 14), (blockIndex 218), ByShape.mark14, ByShape.mark218, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23090,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 14), (blockIndex 219), ByShape.mark14, ByShape.mark219, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v29422,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 14), (blockIndex 220), ByShape.mark14, ByShape.mark220, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29485,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 14), (blockIndex 221), ByShape.mark14, ByShape.mark221, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23109,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29487,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 14), (blockIndex 222), ByShape.mark14, ByShape.mark222, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29473,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 14), (blockIndex 223), ByShape.mark14, ByShape.mark223, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23107,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 14), (blockIndex 224), ByShape.mark14, ByShape.mark224, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29467,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 14), (blockIndex 225), ByShape.mark14, ByShape.mark225, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29478,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 14), (blockIndex 226), ByShape.mark14, ByShape.mark226, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 14), (blockIndex 227), ByShape.mark14, ByShape.mark227, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 14), (blockIndex 228), ByShape.mark14, ByShape.mark228, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 14), (blockIndex 229), ByShape.mark14, ByShape.mark229, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25666,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29748,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 14), (blockIndex 230), ByShape.mark14, ByShape.mark230, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29749,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 14), (blockIndex 231), ByShape.mark14, ByShape.mark231, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29750,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 14), (blockIndex 232), ByShape.mark14, ByShape.mark232, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29736,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 14), (blockIndex 233), ByShape.mark14, ByShape.mark233, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 14), (blockIndex 234), ByShape.mark14, ByShape.mark234, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 14), (blockIndex 235), ByShape.mark14, ByShape.mark235, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29781,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 14), (blockIndex 236), ByShape.mark14, ByShape.mark236, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 14), (blockIndex 237), ByShape.mark14, ByShape.mark237, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 14), (blockIndex 238), ByShape.mark14, ByShape.mark238, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 14), (blockIndex 239), ByShape.mark14, ByShape.mark239, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3456
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3488


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 240), ByShape.mark14, ByShape.mark240, ByShape.template186, [
      (EN.Certificate.SharedKeys.v25723,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
      (EN.Certificate.SharedKeys.v29816,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 14), (blockIndex 241), ByShape.mark14, ByShape.mark241, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29802,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 14), (blockIndex 242), ByShape.mark14, ByShape.mark242, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29807,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 14), (blockIndex 243), ByShape.mark14, ByShape.mark243, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29912,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 14), (blockIndex 244), ByShape.mark14, ByShape.mark244, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26120,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29921,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 14), (blockIndex 245), ByShape.mark14, ByShape.mark245, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 14), (blockIndex 246), ByShape.mark14, ByShape.mark246, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 14), (blockIndex 247), ByShape.mark14, ByShape.mark247, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 14), (blockIndex 248), ByShape.mark14, ByShape.mark248, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29912,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 14), (blockIndex 249), ByShape.mark14, ByShape.mark249, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 14), (blockIndex 250), ByShape.mark14, ByShape.mark250, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29921,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 14), (blockIndex 251), ByShape.mark14, ByShape.mark251, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 14), (blockIndex 252), ByShape.mark14, ByShape.mark252, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 14), (blockIndex 253), ByShape.mark14, ByShape.mark253, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 14), (blockIndex 254), ByShape.mark14, ByShape.mark254, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 14), (blockIndex 255), ByShape.mark14, ByShape.mark255, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 14), (blockIndex 256), ByShape.mark14, ByShape.mark256, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 14), (blockIndex 257), ByShape.mark14, ByShape.mark257, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 14), (blockIndex 258), ByShape.mark14, ByShape.mark258, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 14), (blockIndex 259), ByShape.mark14, ByShape.mark259, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 14), (blockIndex 260), ByShape.mark14, ByShape.mark260, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 14), (blockIndex 261), ByShape.mark14, ByShape.mark261, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 14), (blockIndex 262), ByShape.mark14, ByShape.mark262, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v29996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 14), (blockIndex 263), ByShape.mark14, ByShape.mark263, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26295,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 14), (blockIndex 264), ByShape.mark14, ByShape.mark264, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 14), (blockIndex 265), ByShape.mark14, ByShape.mark265, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30020,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 14), (blockIndex 266), ByShape.mark14, ByShape.mark266, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1020)]⟩,
     ⟨(blockIndex 14), (blockIndex 267), ByShape.mark14, ByShape.mark267, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 14), (blockIndex 268), ByShape.mark14, ByShape.mark268, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v29996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1020)]⟩,
     ⟨(blockIndex 14), (blockIndex 269), ByShape.mark14, ByShape.mark269, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1020)]⟩,
     ⟨(blockIndex 14), (blockIndex 270), ByShape.mark14, ByShape.mark270, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1020)]⟩,
     ⟨(blockIndex 14), (blockIndex 271), ByShape.mark14, ByShape.mark271, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3488
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3520


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 272), ByShape.mark14, ByShape.mark272, ByShape.template190, [
      (EN.Certificate.SharedKeys.v26351,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
      (EN.Certificate.SharedKeys.v30055,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 14), (blockIndex 273), ByShape.mark14, ByShape.mark273, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 14), (blockIndex 274), ByShape.mark14, ByShape.mark274, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 14), (blockIndex 275), ByShape.mark14, ByShape.mark275, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26376,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 14), (blockIndex 276), ByShape.mark14, ByShape.mark276, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 14), (blockIndex 277), ByShape.mark14, ByShape.mark277, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 14), (blockIndex 278), ByShape.mark14, ByShape.mark278, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 14), (blockIndex 279), ByShape.mark14, ByShape.mark279, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 14), (blockIndex 280), ByShape.mark14, ByShape.mark280, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 14), (blockIndex 281), ByShape.mark14, ByShape.mark281, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 14), (blockIndex 282), ByShape.mark14, ByShape.mark282, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27070,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 14), (blockIndex 283), ByShape.mark14, ByShape.mark283, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 14), (blockIndex 284), ByShape.mark14, ByShape.mark284, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 14), (blockIndex 285), ByShape.mark14, ByShape.mark285, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 14), (blockIndex 286), ByShape.mark14, ByShape.mark286, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27094,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 14), (blockIndex 287), ByShape.mark14, ByShape.mark287, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 14), (blockIndex 288), ByShape.mark14, ByShape.mark288, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30087,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 14), (blockIndex 289), ByShape.mark14, ByShape.mark289, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 14), (blockIndex 290), ByShape.mark14, ByShape.mark290, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27109,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 14), (blockIndex 291), ByShape.mark14, ByShape.mark291, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 14), (blockIndex 292), ByShape.mark14, ByShape.mark292, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 14), (blockIndex 293), ByShape.mark14, ByShape.mark293, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 14), (blockIndex 294), ByShape.mark14, ByShape.mark294, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30155,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 14), (blockIndex 295), ByShape.mark14, ByShape.mark295, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27190,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 14), (blockIndex 296), ByShape.mark14, ByShape.mark296, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 14), (blockIndex 297), ByShape.mark14, ByShape.mark297, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 14), (blockIndex 298), ByShape.mark14, ByShape.mark298, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 14), (blockIndex 299), ByShape.mark14, ByShape.mark299, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 14), (blockIndex 300), ByShape.mark14, ByShape.mark300, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 14), (blockIndex 301), ByShape.mark14, ByShape.mark301, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30197,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 15), (blockIndex 15), ByShape.mark15, ByShape.mark15, ByShape.template37, [
       (EN.Certificate.SharedKeys.v02731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 16), ByShape.mark15, ByShape.mark16, ByShape.template38, [
       (EN.Certificate.SharedKeys.v05671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3520
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3552


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 17), ByShape.mark15, ByShape.mark17, ByShape.template37, [
      (EN.Certificate.SharedKeys.v02765,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 18), ByShape.mark15, ByShape.mark18, ByShape.template38, [
       (EN.Certificate.SharedKeys.v05678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 15), (blockIndex 19), ByShape.mark15, ByShape.mark19, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 20), ByShape.mark15, ByShape.mark20, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 15), (blockIndex 21), ByShape.mark15, ByShape.mark21, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 15), (blockIndex 22), ByShape.mark15, ByShape.mark22, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05600,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 15), (blockIndex 23), ByShape.mark15, ByShape.mark23, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02750,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 15), (blockIndex 24), ByShape.mark15, ByShape.mark24, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 15), (blockIndex 25), ByShape.mark15, ByShape.mark25, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 26), ByShape.mark15, ByShape.mark26, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 15), (blockIndex 27), ByShape.mark15, ByShape.mark27, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02736,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 28), ByShape.mark15, ByShape.mark28, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05586,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 15), (blockIndex 29), ByShape.mark15, ByShape.mark29, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 15), (blockIndex 30), ByShape.mark15, ByShape.mark30, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 31), ByShape.mark15, ByShape.mark31, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 15), (blockIndex 32), ByShape.mark15, ByShape.mark32, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 15), (blockIndex 33), ByShape.mark15, ByShape.mark33, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 15), (blockIndex 34), ByShape.mark15, ByShape.mark34, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 15), (blockIndex 35), ByShape.mark15, ByShape.mark35, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 15), (blockIndex 36), ByShape.mark15, ByShape.mark36, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 15), (blockIndex 37), ByShape.mark15, ByShape.mark37, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07683,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 15), (blockIndex 38), ByShape.mark15, ByShape.mark38, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07689,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 15), (blockIndex 39), ByShape.mark15, ByShape.mark39, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07705,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 15), (blockIndex 40), ByShape.mark15, ByShape.mark40, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02598,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 41), ByShape.mark15, ByShape.mark41, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 15), (blockIndex 42), ByShape.mark15, ByShape.mark42, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 15), (blockIndex 43), ByShape.mark15, ByShape.mark43, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06394,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 15), (blockIndex 44), ByShape.mark15, ByShape.mark44, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02747,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 45), ByShape.mark15, ByShape.mark45, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 15), (blockIndex 46), ByShape.mark15, ByShape.mark46, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 47), ByShape.mark15, ByShape.mark47, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 15), (blockIndex 48), ByShape.mark15, ByShape.mark48, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3552
end
end
end
