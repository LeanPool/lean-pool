/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block343
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block343.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block343.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock343MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P076

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock343.B0009 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2304


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 94), ByShape.mark54, ByShape.mark94, ByShape.template124, [
      (EN.Certificate.SharedKeys.v28538,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
      (EN.Certificate.SharedKeys.v37264,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 54), (blockIndex 95), ByShape.mark54, ByShape.mark95, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28533,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37261,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 54), (blockIndex 96), ByShape.mark54, ByShape.mark96, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28536,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37263,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 54), (blockIndex 97), ByShape.mark54, ByShape.mark97, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28534,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37251,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 54), (blockIndex 98), ByShape.mark54, ByShape.mark98, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28540,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37269,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 54), (blockIndex 99), ByShape.mark54, ByShape.mark99, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28542,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37267,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 54), (blockIndex 100), ByShape.mark54, ByShape.mark100, ByShape.template125, [
       (EN.Certificate.SharedKeys.v27425,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38259,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove391)]⟩,
     ⟨(blockIndex 54), (blockIndex 102), ByShape.mark54, ByShape.mark102, ByShape.template125, [
       (EN.Certificate.SharedKeys.v27419,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38256,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove391)]⟩,
     ⟨(blockIndex 54), (blockIndex 104), ByShape.mark54, ByShape.mark104, ByShape.template125, [
       (EN.Certificate.SharedKeys.v27420,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38262,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove391)]⟩,
     ⟨(blockIndex 54), (blockIndex 105), ByShape.mark54, ByShape.mark105, ByShape.template125, [
       (EN.Certificate.SharedKeys.v27421,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38261,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove391)]⟩,
     ⟨(blockIndex 54), (blockIndex 106), ByShape.mark54, ByShape.mark106, ByShape.template125, [
       (EN.Certificate.SharedKeys.v27426,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38264,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove391)]⟩,
     ⟨(blockIndex 54), (blockIndex 107), ByShape.mark54, ByShape.mark107, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31315,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38879,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 54), (blockIndex 108), ByShape.mark54, ByShape.mark108, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31316,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38880,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 54), (blockIndex 109), ByShape.mark54, ByShape.mark109, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31315,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38878,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 54), (blockIndex 110), ByShape.mark54, ByShape.mark110, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31310,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38875,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 54), (blockIndex 111), ByShape.mark54, ByShape.mark111, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31311,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38877,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 54), (blockIndex 112), ByShape.mark54, ByShape.mark112, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31313,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38884,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 54), (blockIndex 113), ByShape.mark54, ByShape.mark113, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31313,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38881,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 54), (blockIndex 114), ByShape.mark54, ByShape.mark114, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31317,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38882,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 54), (blockIndex 115), ByShape.mark54, ByShape.mark115, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28485,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38357,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 54), (blockIndex 116), ByShape.mark54, ByShape.mark116, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28486,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38358,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 54), (blockIndex 117), ByShape.mark54, ByShape.mark117, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28478,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38353,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 54), (blockIndex 118), ByShape.mark54, ByShape.mark118, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28480,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38356,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 54), (blockIndex 119), ByShape.mark54, ByShape.mark119, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28479,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38354,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 54), (blockIndex 120), ByShape.mark54, ByShape.mark120, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28482,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38360,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 54), (blockIndex 121), ByShape.mark54, ByShape.mark121, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28483,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38359,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 54), (blockIndex 122), ByShape.mark54, ByShape.mark122, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28487,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38362,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 54), (blockIndex 123), ByShape.mark54, ByShape.mark123, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31415,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38970,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 54), (blockIndex 124), ByShape.mark54, ByShape.mark124, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31416,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38971,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 54), (blockIndex 125), ByShape.mark54, ByShape.mark125, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31414,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38969,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 54), (blockIndex 126), ByShape.mark54, ByShape.mark126, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31407,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38966,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 54), (blockIndex 127), ByShape.mark54, ByShape.mark127, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31409,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38968,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2304
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2336


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 128), ByShape.mark54, ByShape.mark128, ByShape.template128, [
      (EN.Certificate.SharedKeys.v31408,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
      (EN.Certificate.SharedKeys.v38955,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 54), (blockIndex 129), ByShape.mark54, ByShape.mark129, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31412,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38975,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 54), (blockIndex 130), ByShape.mark54, ByShape.mark130, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31411,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38972,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 54), (blockIndex 131), ByShape.mark54, ByShape.mark131, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31417,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38973,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 54), (blockIndex 204), ByShape.mark54, ByShape.mark204, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38237,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40979,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 54), (blockIndex 206), ByShape.mark54, ByShape.mark206, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38236,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40957,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 54), (blockIndex 207), ByShape.mark54, ByShape.mark207, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38233,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40976,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 54), (blockIndex 208), ByShape.mark54, ByShape.mark208, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38234,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40977,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 54), (blockIndex 210), ByShape.mark54, ByShape.mark210, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38237,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v40964,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 54), (blockIndex 212), ByShape.mark54, ByShape.mark212, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32610,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39150,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 54), (blockIndex 213), ByShape.mark54, ByShape.mark213, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32628,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39171,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 54), (blockIndex 214), ByShape.mark54, ByShape.mark214, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32632,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39183,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 54), (blockIndex 215), ByShape.mark54, ByShape.mark215, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32617,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39158,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 54), (blockIndex 216), ByShape.mark54, ByShape.mark216, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32634,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39180,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 54), (blockIndex 217), ByShape.mark54, ByShape.mark217, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32593,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39141,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 54), (blockIndex 218), ByShape.mark54, ByShape.mark218, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32602,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39131,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 54), (blockIndex 219), ByShape.mark54, ByShape.mark219, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32623,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39165,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 54), (blockIndex 220), ByShape.mark54, ByShape.mark220, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38296,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41047,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 54), (blockIndex 221), ByShape.mark54, ByShape.mark221, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38297,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41048,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 54), (blockIndex 222), ByShape.mark54, ByShape.mark222, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38293,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41008,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 54), (blockIndex 223), ByShape.mark54, ByShape.mark223, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38287,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41042,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 54), (blockIndex 224), ByShape.mark54, ByShape.mark224, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38289,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41043,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 54), (blockIndex 225), ByShape.mark54, ByShape.mark225, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38288,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v40997,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 54), (blockIndex 226), ByShape.mark54, ByShape.mark226, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38291,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41045,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 54), (blockIndex 227), ByShape.mark54, ByShape.mark227, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38294,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41018,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 54), (blockIndex 228), ByShape.mark54, ByShape.mark228, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38295,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41027,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 54), (blockIndex 246), ByShape.mark54, ByShape.mark246, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37060,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40941,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 54), (blockIndex 248), ByShape.mark54, ByShape.mark248, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37055,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40938,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 54), (blockIndex 249), ByShape.mark54, ByShape.mark249, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37056,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40939,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 54), (blockIndex 250), ByShape.mark54, ByShape.mark250, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37057,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40916,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 54), (blockIndex 253), ByShape.mark54, ByShape.mark253, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37059,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40926,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 54), (blockIndex 255), ByShape.mark54, ByShape.mark255, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38838,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41108,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2336
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2368


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 257), ByShape.mark54, ByShape.mark257, ByShape.template141, [
      (EN.Certificate.SharedKeys.v38836,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
      (EN.Certificate.SharedKeys.v41086,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 54), (blockIndex 258), ByShape.mark54, ByShape.mark258, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38832,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41105,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 54), (blockIndex 259), ByShape.mark54, ByShape.mark259, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38834,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41106,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 54), (blockIndex 260), ByShape.mark54, ByShape.mark260, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38833,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41076,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 54), (blockIndex 263), ByShape.mark54, ByShape.mark263, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38837,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41093,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 55), (blockIndex 55), ByShape.mark55, ByShape.mark55, ByShape.template121, [
       (EN.Certificate.SharedKeys.v20121,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v31646,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove356)]⟩,
     ⟨(blockIndex 55), (blockIndex 56), ByShape.mark55, ByShape.mark56, ByShape.template121, [
       (EN.Certificate.SharedKeys.v20122,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v31641,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove357)]⟩,
     ⟨(blockIndex 55), (blockIndex 57), ByShape.mark55, ByShape.mark57, ByShape.template121, [
       (EN.Certificate.SharedKeys.v20123,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v31647,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove356)]⟩,
     ⟨(blockIndex 55), (blockIndex 58), ByShape.mark55, ByShape.mark58, ByShape.template121, [
       (EN.Certificate.SharedKeys.v20124,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v31644,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove358)]⟩,
     ⟨(blockIndex 55), (blockIndex 59), ByShape.mark55, ByShape.mark59, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21120,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31743,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 55), (blockIndex 60), ByShape.mark55, ByShape.mark60, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21121,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31746,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove360)]⟩,
     ⟨(blockIndex 55), (blockIndex 61), ByShape.mark55, ByShape.mark61, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21119,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31736,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 55), (blockIndex 62), ByShape.mark55, ByShape.mark62, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21102,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31751,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 55), (blockIndex 63), ByShape.mark55, ByShape.mark63, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21115,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31765,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 55), (blockIndex 64), ByShape.mark55, ByShape.mark64, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21107,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31755,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 55), (blockIndex 65), ByShape.mark55, ByShape.mark65, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21117,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31766,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 55), (blockIndex 66), ByShape.mark55, ByShape.mark66, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21110,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v31758,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove360)]⟩,
     ⟨(blockIndex 55), (blockIndex 79), ByShape.mark55, ByShape.mark79, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28273,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37216,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove377)]⟩,
     ⟨(blockIndex 55), (blockIndex 80), ByShape.mark55, ByShape.mark80, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28268,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v37210,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove374)]⟩,
     ⟨(blockIndex 55), (blockIndex 83), ByShape.mark55, ByShape.mark83, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28274,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37218,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove377)]⟩,
     ⟨(blockIndex 55), (blockIndex 84), ByShape.mark55, ByShape.mark84, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28276,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37217,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove377)]⟩,
     ⟨(blockIndex 55), (blockIndex 92), ByShape.mark55, ByShape.mark92, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28561,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37282,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 55), (blockIndex 93), ByShape.mark55, ByShape.mark93, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28563,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37283,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 55), (blockIndex 94), ByShape.mark55, ByShape.mark94, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28562,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37281,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 55), (blockIndex 95), ByShape.mark55, ByShape.mark95, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28536,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37263,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 55), (blockIndex 96), ByShape.mark55, ByShape.mark96, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28560,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37280,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 55), (blockIndex 97), ByShape.mark55, ByShape.mark97, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28545,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37253,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 55), (blockIndex 98), ByShape.mark55, ByShape.mark98, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28564,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37286,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 55), (blockIndex 99), ByShape.mark55, ByShape.mark99, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28566,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37284,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 55), (blockIndex 100), ByShape.mark55, ByShape.mark100, ByShape.template125, [
       (EN.Certificate.SharedKeys.v27437,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38275,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove391)]⟩,
     ⟨(blockIndex 55), (blockIndex 102), ByShape.mark55, ByShape.mark102, ByShape.template125, [
       (EN.Certificate.SharedKeys.v27423,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38258,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove391)]⟩,
     ⟨(blockIndex 55), (blockIndex 105), ByShape.mark55, ByShape.mark105, ByShape.template125, [
       (EN.Certificate.SharedKeys.v27430,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38277,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove391)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2368
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2400


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 106), ByShape.mark55, ByShape.mark106, ByShape.template125, [
      (EN.Certificate.SharedKeys.v27438,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove179),
      (EN.Certificate.SharedKeys.v38268,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove392)]⟩,
     ⟨(blockIndex 55), (blockIndex 107), ByShape.mark55, ByShape.mark107, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31322,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38889,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove393)]⟩,
     ⟨(blockIndex 55), (blockIndex 108), ByShape.mark55, ByShape.mark108, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31323,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38896,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 55), (blockIndex 109), ByShape.mark55, ByShape.mark109, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31322,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38880,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove393)]⟩,
     ⟨(blockIndex 55), (blockIndex 110), ByShape.mark55, ByShape.mark110, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31311,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38877,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 55), (blockIndex 111), ByShape.mark55, ByShape.mark111, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31318,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38895,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 55), (blockIndex 112), ByShape.mark55, ByShape.mark112, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31320,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38900,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 55), (blockIndex 113), ByShape.mark55, ByShape.mark113, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31320,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38897,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 55), (blockIndex 114), ByShape.mark55, ByShape.mark114, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31324,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38898,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 55), (blockIndex 115), ByShape.mark55, ByShape.mark115, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28502,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38372,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 55), (blockIndex 116), ByShape.mark55, ByShape.mark116, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28503,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38373,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 55), (blockIndex 117), ByShape.mark55, ByShape.mark117, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28480,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38356,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 55), (blockIndex 118), ByShape.mark55, ByShape.mark118, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28497,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38371,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 55), (blockIndex 119), ByShape.mark55, ByShape.mark119, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28489,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38356,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove397)]⟩,
     ⟨(blockIndex 55), (blockIndex 120), ByShape.mark55, ByShape.mark120, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28499,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38375,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 55), (blockIndex 121), ByShape.mark55, ByShape.mark121, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28500,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38374,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 55), (blockIndex 122), ByShape.mark55, ByShape.mark122, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28504,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38375,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove397)]⟩,
     ⟨(blockIndex 55), (blockIndex 123), ByShape.mark55, ByShape.mark123, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31434,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38989,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 55), (blockIndex 124), ByShape.mark55, ByShape.mark124, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31435,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38990,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 55), (blockIndex 125), ByShape.mark55, ByShape.mark125, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31433,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38988,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 55), (blockIndex 126), ByShape.mark55, ByShape.mark126, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31409,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38968,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 55), (blockIndex 127), ByShape.mark55, ByShape.mark127, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31428,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38987,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 55), (blockIndex 128), ByShape.mark55, ByShape.mark128, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31419,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38957,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 55), (blockIndex 129), ByShape.mark55, ByShape.mark129, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31431,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38994,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 55), (blockIndex 130), ByShape.mark55, ByShape.mark130, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31430,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38991,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 55), (blockIndex 131), ByShape.mark55, ByShape.mark131, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31436,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38992,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 55), (blockIndex 145), ByShape.mark55, ByShape.mark145, ByShape.template129, [
       (EN.Certificate.SharedKeys.v28269,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v37212,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 55), (blockIndex 147), ByShape.mark55, ByShape.mark147, ByShape.template129, [
       (EN.Certificate.SharedKeys.v28277,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v37223,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 55), (blockIndex 149), ByShape.mark55, ByShape.mark149, ByShape.template129, [
       (EN.Certificate.SharedKeys.v28278,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v37221,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 55), (blockIndex 152), ByShape.mark55, ByShape.mark152, ByShape.template130, [
       (EN.Certificate.SharedKeys.v27420,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v38262,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove436)]⟩,
     ⟨(blockIndex 55), (blockIndex 154), ByShape.mark55, ByShape.mark154, ByShape.template130, [
       (EN.Certificate.SharedKeys.v27422,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v38263,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove437)]⟩,
     ⟨(blockIndex 55), (blockIndex 156), ByShape.mark55, ByShape.mark156, ByShape.template130, [
       (EN.Certificate.SharedKeys.v27424,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v38257,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove437)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2400
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2432


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 157), ByShape.mark55, ByShape.mark157, ByShape.template131, [
      (EN.Certificate.SharedKeys.v31336,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
      (EN.Certificate.SharedKeys.v38899,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove438)]⟩,
     ⟨(blockIndex 55), (blockIndex 158), ByShape.mark55, ByShape.mark158, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31334,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38892,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove438)]⟩,
     ⟨(blockIndex 55), (blockIndex 159), ByShape.mark55, ByShape.mark159, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31335,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38883,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove438)]⟩,
     ⟨(blockIndex 55), (blockIndex 160), ByShape.mark55, ByShape.mark160, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31313,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38884,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 55), (blockIndex 161), ByShape.mark55, ByShape.mark161, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31331,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38909,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove438)]⟩,
     ⟨(blockIndex 55), (blockIndex 162), ByShape.mark55, ByShape.mark162, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31332,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38904,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove438)]⟩,
     ⟨(blockIndex 55), (blockIndex 163), ByShape.mark55, ByShape.mark163, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31320,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38900,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 55), (blockIndex 164), ByShape.mark55, ByShape.mark164, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31337,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38907,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 55), (blockIndex 172), ByShape.mark55, ByShape.mark172, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28579,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37304,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 55), (blockIndex 173), ByShape.mark55, ByShape.mark173, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28570,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37299,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 55), (blockIndex 174), ByShape.mark55, ByShape.mark174, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28575,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37293,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 55), (blockIndex 175), ByShape.mark55, ByShape.mark175, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28540,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37269,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 55), (blockIndex 176), ByShape.mark55, ByShape.mark176, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28582,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37313,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 55), (blockIndex 177), ByShape.mark55, ByShape.mark177, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28564,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37286,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 55), (blockIndex 178), ByShape.mark55, ByShape.mark178, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28549,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37259,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 55), (blockIndex 179), ByShape.mark55, ByShape.mark179, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28584,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37308,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 55), (blockIndex 180), ByShape.mark55, ByShape.mark180, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28516,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38384,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 55), (blockIndex 181), ByShape.mark55, ByShape.mark181, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28515,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38380,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 55), (blockIndex 182), ByShape.mark55, ByShape.mark182, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28482,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38360,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 55), (blockIndex 183), ByShape.mark55, ByShape.mark183, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28512,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38389,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 55), (blockIndex 184), ByShape.mark55, ByShape.mark184, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28513,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38387,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 55), (blockIndex 185), ByShape.mark55, ByShape.mark185, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28499,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38375,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 55), (blockIndex 186), ByShape.mark55, ByShape.mark186, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28491,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38362,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 55), (blockIndex 187), ByShape.mark55, ByShape.mark187, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28517,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38391,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 55), (blockIndex 188), ByShape.mark55, ByShape.mark188, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31456,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v39015,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 55), (blockIndex 189), ByShape.mark55, ByShape.mark189, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31455,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v39009,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 55), (blockIndex 190), ByShape.mark55, ByShape.mark190, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31454,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v39002,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 55), (blockIndex 191), ByShape.mark55, ByShape.mark191, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31412,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38975,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 55), (blockIndex 192), ByShape.mark55, ByShape.mark192, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31452,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v39029,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 55), (blockIndex 193), ByShape.mark55, ByShape.mark193, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31446,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v39020,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 55), (blockIndex 194), ByShape.mark55, ByShape.mark194, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31431,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38994,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 55), (blockIndex 195), ByShape.mark55, ByShape.mark195, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31422,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38964,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2432
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2464


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 196), ByShape.mark55, ByShape.mark196, ByShape.template134, [
      (EN.Certificate.SharedKeys.v31457,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
      (EN.Certificate.SharedKeys.v39024,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 55), (blockIndex 204), ByShape.mark55, ByShape.mark204, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38243,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40984,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 55), (blockIndex 205), ByShape.mark55, ByShape.mark205, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38244,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40985,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 55), (blockIndex 206), ByShape.mark55, ByShape.mark206, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38242,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40958,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 55), (blockIndex 207), ByShape.mark55, ByShape.mark207, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38234,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40977,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 55), (blockIndex 208), ByShape.mark55, ByShape.mark208, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38238,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40980,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 55), (blockIndex 209), ByShape.mark55, ByShape.mark209, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38240,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40982,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 55), (blockIndex 210), ByShape.mark55, ByShape.mark210, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38243,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v40965,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 55), (blockIndex 211), ByShape.mark55, ByShape.mark211, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38244,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v40967,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 55), (blockIndex 212), ByShape.mark55, ByShape.mark212, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32607,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39145,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 55), (blockIndex 213), ByShape.mark55, ByShape.mark213, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32616,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39155,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 55), (blockIndex 214), ByShape.mark55, ByShape.mark214, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32617,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39158,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 55), (blockIndex 215), ByShape.mark55, ByShape.mark215, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32614,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39153,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 55), (blockIndex 216), ByShape.mark55, ByShape.mark216, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32619,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39157,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 55), (blockIndex 217), ByShape.mark55, ByShape.mark217, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32590,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39136,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 55), (blockIndex 218), ByShape.mark55, ByShape.mark218, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32599,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39126,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 55), (blockIndex 219), ByShape.mark55, ByShape.mark219, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32615,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39154,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 55), (blockIndex 220), ByShape.mark55, ByShape.mark220, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38315,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41053,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 55), (blockIndex 221), ByShape.mark55, ByShape.mark221, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38316,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41054,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 55), (blockIndex 222), ByShape.mark55, ByShape.mark222, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38312,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41009,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 55), (blockIndex 223), ByShape.mark55, ByShape.mark223, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38289,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41043,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 55), (blockIndex 224), ByShape.mark55, ByShape.mark224, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38308,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41049,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 55), (blockIndex 225), ByShape.mark55, ByShape.mark225, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38299,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v40998,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 55), (blockIndex 226), ByShape.mark55, ByShape.mark226, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38310,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41051,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 55), (blockIndex 227), ByShape.mark55, ByShape.mark227, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38313,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41019,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 55), (blockIndex 228), ByShape.mark55, ByShape.mark228, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38314,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41028,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 55), (blockIndex 229), ByShape.mark55, ByShape.mark229, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32592,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39138,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 55), (blockIndex 230), ByShape.mark55, ByShape.mark230, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32589,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39135,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 55), (blockIndex 231), ByShape.mark55, ByShape.mark231, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32593,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39141,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 55), (blockIndex 232), ByShape.mark55, ByShape.mark232, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32587,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39134,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 55), (blockIndex 233), ByShape.mark55, ByShape.mark233, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32590,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39136,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 55), (blockIndex 234), ByShape.mark55, ByShape.mark234, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32595,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39140,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2464
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2496


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 235), ByShape.mark55, ByShape.mark235, ByShape.template138, [
      (EN.Certificate.SharedKeys.v32591,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
      (EN.Certificate.SharedKeys.v39137,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 55), (blockIndex 236), ByShape.mark55, ByShape.mark236, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32588,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39124,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 55), (blockIndex 237), ByShape.mark55, ByShape.mark237, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38331,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41063,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 55), (blockIndex 238), ByShape.mark55, ByShape.mark238, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38330,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41062,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 55), (blockIndex 239), ByShape.mark55, ByShape.mark239, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38327,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41011,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 55), (blockIndex 240), ByShape.mark55, ByShape.mark240, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38291,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41045,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 55), (blockIndex 241), ByShape.mark55, ByShape.mark241, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38325,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41060,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 55), (blockIndex 242), ByShape.mark55, ByShape.mark242, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38310,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41051,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 55), (blockIndex 243), ByShape.mark55, ByShape.mark243, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38301,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41000,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 55), (blockIndex 244), ByShape.mark55, ByShape.mark244, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38329,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41030,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 55), (blockIndex 245), ByShape.mark55, ByShape.mark245, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38328,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41021,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 55), (blockIndex 246), ByShape.mark55, ByShape.mark246, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37068,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40946,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 55), (blockIndex 247), ByShape.mark55, ByShape.mark247, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37070,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40947,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 55), (blockIndex 248), ByShape.mark55, ByShape.mark248, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37056,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40939,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 55), (blockIndex 249), ByShape.mark55, ByShape.mark249, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37061,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40942,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 55), (blockIndex 250), ByShape.mark55, ByShape.mark250, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37062,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40917,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 55), (blockIndex 251), ByShape.mark55, ByShape.mark251, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37064,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40944,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 55), (blockIndex 252), ByShape.mark55, ByShape.mark252, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37065,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40919,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove533)]⟩,
     ⟨(blockIndex 55), (blockIndex 253), ByShape.mark55, ByShape.mark253, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37067,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40927,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 55), (blockIndex 254), ByShape.mark55, ByShape.mark254, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37069,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40929,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove533)]⟩,
     ⟨(blockIndex 55), (blockIndex 255), ByShape.mark55, ByShape.mark255, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38857,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41113,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 55), (blockIndex 256), ByShape.mark55, ByShape.mark256, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38858,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41114,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 55), (blockIndex 257), ByShape.mark55, ByShape.mark257, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38854,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41087,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 55), (blockIndex 258), ByShape.mark55, ByShape.mark258, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38834,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41106,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 55), (blockIndex 259), ByShape.mark55, ByShape.mark259, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38850,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41109,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 55), (blockIndex 260), ByShape.mark55, ByShape.mark260, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38840,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41077,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 55), (blockIndex 261), ByShape.mark55, ByShape.mark261, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38852,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41111,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 55), (blockIndex 262), ByShape.mark55, ByShape.mark262, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38843,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v41079,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 55), (blockIndex 263), ByShape.mark55, ByShape.mark263, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38855,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41094,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 55), (blockIndex 264), ByShape.mark55, ByShape.mark264, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38856,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41096,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 56), (blockIndex 56), ByShape.mark56, ByShape.mark56, ByShape.template121, [
       (EN.Certificate.SharedKeys.v20128,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v31640,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove356)]⟩,
     ⟨(blockIndex 56), (blockIndex 58), ByShape.mark56, ByShape.mark58, ByShape.template121, [
       (EN.Certificate.SharedKeys.v20130,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v31643,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove356)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2496
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2528


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 59), ByShape.mark56, ByShape.mark59, ByShape.template122, [
      (EN.Certificate.SharedKeys.v21125,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
      (EN.Certificate.SharedKeys.v31742,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 56), (blockIndex 60), ByShape.mark56, ByShape.mark60, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21126,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31745,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove360)]⟩,
     ⟨(blockIndex 56), (blockIndex 61), ByShape.mark56, ByShape.mark61, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21124,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31735,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 56), (blockIndex 62), ByShape.mark56, ByShape.mark62, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21103,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31750,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 56), (blockIndex 63), ByShape.mark56, ByShape.mark63, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21116,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31761,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 56), (blockIndex 64), ByShape.mark56, ByShape.mark64, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21108,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31754,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 56), (blockIndex 65), ByShape.mark56, ByShape.mark65, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21118,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v31763,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 56), (blockIndex 66), ByShape.mark56, ByShape.mark66, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21111,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v31757,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove360)]⟩,
     ⟨(blockIndex 56), (blockIndex 80), ByShape.mark56, ByShape.mark80, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28267,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37209,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove377)]⟩,
     ⟨(blockIndex 56), (blockIndex 84), ByShape.mark56, ByShape.mark84, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28271,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37211,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove377)]⟩,
     ⟨(blockIndex 56), (blockIndex 92), ByShape.mark56, ByShape.mark92, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28554,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37274,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 56), (blockIndex 93), ByShape.mark56, ByShape.mark93, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28556,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37275,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 56), (blockIndex 94), ByShape.mark56, ByShape.mark94, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28555,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37273,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 56), (blockIndex 95), ByShape.mark56, ByShape.mark95, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28535,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37262,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 56), (blockIndex 96), ByShape.mark56, ByShape.mark96, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28553,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37272,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 56), (blockIndex 97), ByShape.mark56, ByShape.mark97, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28544,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37252,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 56), (blockIndex 98), ByShape.mark56, ByShape.mark98, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28557,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37278,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 56), (blockIndex 99), ByShape.mark56, ByShape.mark99, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28559,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37276,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 56), (blockIndex 105), ByShape.mark56, ByShape.mark105, ByShape.template125, [
       (EN.Certificate.SharedKeys.v27431,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38270,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove391)]⟩,
     ⟨(blockIndex 56), (blockIndex 106), ByShape.mark56, ByShape.mark106, ByShape.template125, [
       (EN.Certificate.SharedKeys.v27441,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38272,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove391)]⟩,
     ⟨(blockIndex 56), (blockIndex 107), ByShape.mark56, ByShape.mark107, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31328,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38888,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 56), (blockIndex 108), ByShape.mark56, ByShape.mark108, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31329,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38889,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 56), (blockIndex 109), ByShape.mark56, ByShape.mark109, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31328,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38879,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove393)]⟩,
     ⟨(blockIndex 56), (blockIndex 110), ByShape.mark56, ByShape.mark110, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31312,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38876,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 56), (blockIndex 111), ByShape.mark56, ByShape.mark111, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31319,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38887,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 56), (blockIndex 112), ByShape.mark56, ByShape.mark112, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31326,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38893,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 56), (blockIndex 113), ByShape.mark56, ByShape.mark113, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31326,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38890,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 56), (blockIndex 114), ByShape.mark56, ByShape.mark114, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31330,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38891,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 56), (blockIndex 115), ByShape.mark56, ByShape.mark115, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28509,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38366,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 56), (blockIndex 116), ByShape.mark56, ByShape.mark116, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28510,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38367,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 56), (blockIndex 117), ByShape.mark56, ByShape.mark117, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28481,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38355,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 56), (blockIndex 118), ByShape.mark56, ByShape.mark118, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28498,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38365,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2528
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2560


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 119), ByShape.mark56, ByShape.mark119, ByShape.template127, [
      (EN.Certificate.SharedKeys.v28490,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
      (EN.Certificate.SharedKeys.v38355,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove397)]⟩,
     ⟨(blockIndex 56), (blockIndex 120), ByShape.mark56, ByShape.mark120, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28506,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38369,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 56), (blockIndex 121), ByShape.mark56, ByShape.mark121, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28507,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38368,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 56), (blockIndex 122), ByShape.mark56, ByShape.mark122, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28511,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38369,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove397)]⟩,
     ⟨(blockIndex 56), (blockIndex 123), ByShape.mark56, ByShape.mark123, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31442,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38980,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 56), (blockIndex 124), ByShape.mark56, ByShape.mark124, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31443,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38981,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 56), (blockIndex 125), ByShape.mark56, ByShape.mark125, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31441,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38979,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 56), (blockIndex 126), ByShape.mark56, ByShape.mark126, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31410,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38967,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 56), (blockIndex 127), ByShape.mark56, ByShape.mark127, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31429,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38978,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 56), (blockIndex 128), ByShape.mark56, ByShape.mark128, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31420,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38956,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 56), (blockIndex 129), ByShape.mark56, ByShape.mark129, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31439,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38985,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 56), (blockIndex 130), ByShape.mark56, ByShape.mark130, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31438,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38982,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 56), (blockIndex 131), ByShape.mark56, ByShape.mark131, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31444,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38983,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 56), (blockIndex 149), ByShape.mark56, ByShape.mark149, ByShape.template129, [
       (EN.Certificate.SharedKeys.v28280,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v37222,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 56), (blockIndex 154), ByShape.mark56, ByShape.mark154, ByShape.template130, [
       (EN.Certificate.SharedKeys.v27429,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v38284,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove436)]⟩,
     ⟨(blockIndex 56), (blockIndex 157), ByShape.mark56, ByShape.mark157, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31340,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38898,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove438)]⟩,
     ⟨(blockIndex 56), (blockIndex 158), ByShape.mark56, ByShape.mark158, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31339,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38891,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove438)]⟩,
     ⟨(blockIndex 56), (blockIndex 159), ByShape.mark56, ByShape.mark159, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31339,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v38882,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove438)]⟩,
     ⟨(blockIndex 56), (blockIndex 160), ByShape.mark56, ByShape.mark160, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31314,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38885,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 56), (blockIndex 161), ByShape.mark56, ByShape.mark161, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31333,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38906,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove438)]⟩,
     ⟨(blockIndex 56), (blockIndex 162), ByShape.mark56, ByShape.mark162, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31333,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v38903,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove438)]⟩,
     ⟨(blockIndex 56), (blockIndex 163), ByShape.mark56, ByShape.mark163, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31321,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38901,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 56), (blockIndex 164), ByShape.mark56, ByShape.mark164, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31341,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38908,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 56), (blockIndex 172), ByShape.mark56, ByShape.mark172, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28580,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37305,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 56), (blockIndex 173), ByShape.mark56, ByShape.mark173, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28571,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37300,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 56), (blockIndex 174), ByShape.mark56, ByShape.mark174, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28576,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37294,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 56), (blockIndex 175), ByShape.mark56, ByShape.mark175, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28541,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37270,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 56), (blockIndex 176), ByShape.mark56, ByShape.mark176, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28583,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37314,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 56), (blockIndex 177), ByShape.mark56, ByShape.mark177, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28565,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37287,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 56), (blockIndex 178), ByShape.mark56, ByShape.mark178, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28550,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37260,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 56), (blockIndex 179), ByShape.mark56, ByShape.mark179, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28586,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37309,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 56), (blockIndex 180), ByShape.mark56, ByShape.mark180, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28525,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38385,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2560
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2592


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 181), ByShape.mark56, ByShape.mark181, ByShape.template133, [
      (EN.Certificate.SharedKeys.v28524,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
      (EN.Certificate.SharedKeys.v38381,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 56), (blockIndex 182), ByShape.mark56, ByShape.mark182, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28484,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38361,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 56), (blockIndex 183), ByShape.mark56, ByShape.mark183, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28514,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38390,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 56), (blockIndex 184), ByShape.mark56, ByShape.mark184, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28519,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38388,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 56), (blockIndex 185), ByShape.mark56, ByShape.mark185, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28501,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38376,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 56), (blockIndex 186), ByShape.mark56, ByShape.mark186, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28493,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38363,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 56), (blockIndex 187), ByShape.mark56, ByShape.mark187, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28526,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38392,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 56), (blockIndex 188), ByShape.mark56, ByShape.mark188, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31461,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v39016,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 56), (blockIndex 189), ByShape.mark56, ByShape.mark189, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31460,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v39010,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 56), (blockIndex 190), ByShape.mark56, ByShape.mark190, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31459,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v39003,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 56), (blockIndex 191), ByShape.mark56, ByShape.mark191, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31413,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38976,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 56), (blockIndex 192), ByShape.mark56, ByShape.mark192, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31453,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v39030,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 56), (blockIndex 193), ByShape.mark56, ByShape.mark193, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31447,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v39021,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 56), (blockIndex 194), ByShape.mark56, ByShape.mark194, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31432,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38995,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 56), (blockIndex 195), ByShape.mark56, ByShape.mark195, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31423,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38965,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 56), (blockIndex 196), ByShape.mark56, ByShape.mark196, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31462,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v39025,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 56), (blockIndex 204), ByShape.mark56, ByShape.mark204, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38248,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40988,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 56), (blockIndex 205), ByShape.mark56, ByShape.mark205, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38249,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40989,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 56), (blockIndex 206), ByShape.mark56, ByShape.mark206, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38247,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40959,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 56), (blockIndex 207), ByShape.mark56, ByShape.mark207, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38235,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40978,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 56), (blockIndex 208), ByShape.mark56, ByShape.mark208, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38239,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40981,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 56), (blockIndex 209), ByShape.mark56, ByShape.mark209, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38241,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v40983,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 56), (blockIndex 210), ByShape.mark56, ByShape.mark210, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38248,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v40966,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 56), (blockIndex 211), ByShape.mark56, ByShape.mark211, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38249,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v40968,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 56), (blockIndex 212), ByShape.mark56, ByShape.mark212, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32611,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39148,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 56), (blockIndex 213), ByShape.mark56, ByShape.mark213, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32629,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39169,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 56), (blockIndex 214), ByShape.mark56, ByShape.mark214, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32633,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39176,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 56), (blockIndex 215), ByShape.mark56, ByShape.mark215, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32618,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39156,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 56), (blockIndex 216), ByShape.mark56, ByShape.mark216, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32637,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39175,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 56), (blockIndex 217), ByShape.mark56, ByShape.mark217, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32594,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39139,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 56), (blockIndex 218), ByShape.mark56, ByShape.mark218, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32603,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39129,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 56), (blockIndex 219), ByShape.mark56, ByShape.mark219, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32624,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39163,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2592
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2624


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 220), ByShape.mark56, ByShape.mark220, ByShape.template137, [
      (EN.Certificate.SharedKeys.v38323,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
      (EN.Certificate.SharedKeys.v41058,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 56), (blockIndex 221), ByShape.mark56, ByShape.mark221, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38324,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41059,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 56), (blockIndex 222), ByShape.mark56, ByShape.mark222, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38320,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41010,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 56), (blockIndex 223), ByShape.mark56, ByShape.mark223, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38290,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41044,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 56), (blockIndex 224), ByShape.mark56, ByShape.mark224, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38309,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41050,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 56), (blockIndex 225), ByShape.mark56, ByShape.mark225, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38300,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v40999,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 56), (blockIndex 226), ByShape.mark56, ByShape.mark226, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38318,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41056,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 56), (blockIndex 227), ByShape.mark56, ByShape.mark227, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38321,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41020,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 56), (blockIndex 228), ByShape.mark56, ByShape.mark228, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38322,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41029,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 56), (blockIndex 229), ByShape.mark56, ByShape.mark229, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32631,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39173,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 56), (blockIndex 230), ByShape.mark56, ByShape.mark230, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32613,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39152,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 56), (blockIndex 231), ByShape.mark56, ByShape.mark231, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32635,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39185,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 56), (blockIndex 232), ByShape.mark56, ByShape.mark232, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32596,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39143,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 56), (blockIndex 233), ByShape.mark56, ByShape.mark233, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32620,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39160,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 56), (blockIndex 234), ByShape.mark56, ByShape.mark234, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32640,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39182,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 56), (blockIndex 235), ByShape.mark56, ByShape.mark235, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32626,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39167,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 56), (blockIndex 236), ByShape.mark56, ByShape.mark236, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32605,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39133,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 56), (blockIndex 237), ByShape.mark56, ByShape.mark237, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38337,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41066,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 56), (blockIndex 238), ByShape.mark56, ByShape.mark238, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38336,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41065,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 56), (blockIndex 239), ByShape.mark56, ByShape.mark239, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38333,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41012,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 56), (blockIndex 240), ByShape.mark56, ByShape.mark240, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38292,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41046,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 56), (blockIndex 241), ByShape.mark56, ByShape.mark241, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38326,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41061,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 56), (blockIndex 242), ByShape.mark56, ByShape.mark242, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38311,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41052,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 56), (blockIndex 243), ByShape.mark56, ByShape.mark243, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38302,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41001,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 56), (blockIndex 244), ByShape.mark56, ByShape.mark244, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38335,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41031,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 56), (blockIndex 245), ByShape.mark56, ByShape.mark245, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38334,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41022,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 56), (blockIndex 246), ByShape.mark56, ByShape.mark246, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37082,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40950,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 56), (blockIndex 247), ByShape.mark56, ByShape.mark247, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37084,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40951,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 56), (blockIndex 248), ByShape.mark56, ByShape.mark248, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37058,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40940,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 56), (blockIndex 249), ByShape.mark56, ByShape.mark249, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37063,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40943,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 56), (blockIndex 250), ByShape.mark56, ByShape.mark250, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37072,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40918,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 56), (blockIndex 251), ByShape.mark56, ByShape.mark251, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37066,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v40945,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove533)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2624
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2656


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 252), ByShape.mark56, ByShape.mark252, ByShape.template140, [
      (EN.Certificate.SharedKeys.v37074,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove296),
      (EN.Certificate.SharedKeys.v40920,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove533)]⟩,
     ⟨(blockIndex 56), (blockIndex 253), ByShape.mark56, ByShape.mark253, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37081,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40928,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 56), (blockIndex 254), ByShape.mark56, ByShape.mark254, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37083,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40930,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove533)]⟩,
     ⟨(blockIndex 56), (blockIndex 255), ByShape.mark56, ByShape.mark255, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38864,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41117,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 56), (blockIndex 256), ByShape.mark56, ByShape.mark256, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38865,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41118,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 56), (blockIndex 257), ByShape.mark56, ByShape.mark257, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38861,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41088,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 56), (blockIndex 258), ByShape.mark56, ByShape.mark258, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38835,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41107,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 56), (blockIndex 259), ByShape.mark56, ByShape.mark259, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38851,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41110,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 56), (blockIndex 260), ByShape.mark56, ByShape.mark260, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38841,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41078,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 56), (blockIndex 261), ByShape.mark56, ByShape.mark261, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38853,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v41112,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 56), (blockIndex 262), ByShape.mark56, ByShape.mark262, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38844,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v41080,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 56), (blockIndex 263), ByShape.mark56, ByShape.mark263, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38862,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41095,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 56), (blockIndex 264), ByShape.mark56, ByShape.mark264, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38863,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41097,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 59), (blockIndex 59), ByShape.mark59, ByShape.mark59, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21282,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31906,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove361)]⟩,
     ⟨(blockIndex 59), (blockIndex 60), ByShape.mark59, ByShape.mark60, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21283,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31907,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove361)]⟩,
     ⟨(blockIndex 59), (blockIndex 61), ByShape.mark59, ByShape.mark61, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21277,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v31900,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove362)]⟩,
     ⟨(blockIndex 59), (blockIndex 62), ByShape.mark59, ByShape.mark62, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21284,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31908,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove361)]⟩,
     ⟨(blockIndex 59), (blockIndex 63), ByShape.mark59, ByShape.mark63, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21286,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31910,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove361)]⟩,
     ⟨(blockIndex 59), (blockIndex 64), ByShape.mark59, ByShape.mark64, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21285,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v31909,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove362)]⟩,
     ⟨(blockIndex 59), (blockIndex 65), ByShape.mark59, ByShape.mark65, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21288,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31912,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove361)]⟩,
     ⟨(blockIndex 59), (blockIndex 66), ByShape.mark59, ByShape.mark66, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21287,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v31911,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove362)]⟩,
     ⟨(blockIndex 59), (blockIndex 92), ByShape.mark59, ByShape.mark92, ByShape.template143, [
       (EN.Certificate.SharedKeys.v29988,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37624,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove379)]⟩,
     ⟨(blockIndex 59), (blockIndex 93), ByShape.mark59, ByShape.mark93, ByShape.template143, [
       (EN.Certificate.SharedKeys.v29991,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37625,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove379)]⟩,
     ⟨(blockIndex 59), (blockIndex 94), ByShape.mark59, ByShape.mark94, ByShape.template143, [
       (EN.Certificate.SharedKeys.v29989,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37604,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove379)]⟩,
     ⟨(blockIndex 59), (blockIndex 95), ByShape.mark59, ByShape.mark95, ByShape.template143, [
       (EN.Certificate.SharedKeys.v29992,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37626,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove379)]⟩,
     ⟨(blockIndex 59), (blockIndex 96), ByShape.mark59, ByShape.mark96, ByShape.template143, [
       (EN.Certificate.SharedKeys.v29995,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37627,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove379)]⟩,
     ⟨(blockIndex 59), (blockIndex 97), ByShape.mark59, ByShape.mark97, ByShape.template143, [
       (EN.Certificate.SharedKeys.v29993,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37618,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove380)]⟩,
     ⟨(blockIndex 59), (blockIndex 98), ByShape.mark59, ByShape.mark98, ByShape.template143, [
       (EN.Certificate.SharedKeys.v29996,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37631,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove379)]⟩,
     ⟨(blockIndex 59), (blockIndex 99), ByShape.mark59, ByShape.mark99, ByShape.template143, [
       (EN.Certificate.SharedKeys.v29998,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37629,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove379)]⟩,
     ⟨(blockIndex 59), (blockIndex 107), ByShape.mark59, ByShape.mark107, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32852,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39459,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 59), (blockIndex 108), ByShape.mark59, ByShape.mark108, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32855,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39460,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 59), (blockIndex 109), ByShape.mark59, ByShape.mark109, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32853,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39438,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2656
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2688


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 110), ByShape.mark59, ByShape.mark110, ByShape.template144, [
      (EN.Certificate.SharedKeys.v32856,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
      (EN.Certificate.SharedKeys.v39461,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 59), (blockIndex 111), ByShape.mark59, ByShape.mark111, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32858,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39463,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 59), (blockIndex 112), ByShape.mark59, ByShape.mark112, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32859,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39466,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 59), (blockIndex 113), ByShape.mark59, ByShape.mark113, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32860,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39464,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 59), (blockIndex 114), ByShape.mark59, ByShape.mark114, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32862,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39468,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 59), (blockIndex 115), ByShape.mark59, ByShape.mark115, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33412,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39901,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 59), (blockIndex 116), ByShape.mark59, ByShape.mark116, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33414,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39902,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 59), (blockIndex 117), ByShape.mark59, ByShape.mark117, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33378,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39903,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 59), (blockIndex 118), ByShape.mark59, ByShape.mark118, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33405,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39905,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 59), (blockIndex 119), ByShape.mark59, ByShape.mark119, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33388,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39903,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove399)]⟩,
     ⟨(blockIndex 59), (blockIndex 120), ByShape.mark59, ByShape.mark120, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33415,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39908,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 59), (blockIndex 121), ByShape.mark59, ByShape.mark121, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33416,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39906,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 59), (blockIndex 122), ByShape.mark59, ByShape.mark122, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33418,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39908,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove399)]⟩,
     ⟨(blockIndex 59), (blockIndex 123), ByShape.mark59, ByShape.mark123, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34038,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40029,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 59), (blockIndex 124), ByShape.mark59, ByShape.mark124, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34040,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40030,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 59), (blockIndex 125), ByShape.mark59, ByShape.mark125, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34027,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40006,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 59), (blockIndex 126), ByShape.mark59, ByShape.mark126, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34041,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40032,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 59), (blockIndex 127), ByShape.mark59, ByShape.mark127, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34044,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40034,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 59), (blockIndex 128), ByShape.mark59, ByShape.mark128, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34042,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40031,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 59), (blockIndex 129), ByShape.mark59, ByShape.mark129, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34046,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40039,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 59), (blockIndex 130), ByShape.mark59, ByShape.mark130, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34045,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40035,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 59), (blockIndex 131), ByShape.mark59, ByShape.mark131, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34048,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40037,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 59), (blockIndex 157), ByShape.mark59, ByShape.mark157, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32871,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39469,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 59), (blockIndex 158), ByShape.mark59, ByShape.mark158, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32855,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39460,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 59), (blockIndex 159), ByShape.mark59, ByShape.mark159, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32855,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v39439,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 59), (blockIndex 160), ByShape.mark59, ByShape.mark160, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32872,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39470,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 59), (blockIndex 161), ByShape.mark59, ByShape.mark161, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32875,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39475,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 59), (blockIndex 162), ByShape.mark59, ByShape.mark162, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32875,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v39473,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 59), (blockIndex 163), ByShape.mark59, ByShape.mark163, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32874,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39472,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 59), (blockIndex 164), ByShape.mark59, ByShape.mark164, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32877,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39477,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 59), (blockIndex 172), ByShape.mark59, ByShape.mark172, ByShape.template148, [
       (EN.Certificate.SharedKeys.v30015,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v37632,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 59), (blockIndex 173), ByShape.mark59, ByShape.mark173, ByShape.template148, [
       (EN.Certificate.SharedKeys.v29991,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v37625,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove461)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2688
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2720


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 174), ByShape.mark59, ByShape.mark174, ByShape.template148, [
      (EN.Certificate.SharedKeys.v30001,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove229),
      (EN.Certificate.SharedKeys.v37605,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 59), (blockIndex 176), ByShape.mark59, ByShape.mark176, ByShape.template148, [
       (EN.Certificate.SharedKeys.v30017,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v37637,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 59), (blockIndex 177), ByShape.mark59, ByShape.mark177, ByShape.template148, [
       (EN.Certificate.SharedKeys.v30016,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v37633,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 59), (blockIndex 178), ByShape.mark59, ByShape.mark178, ByShape.template148, [
       (EN.Certificate.SharedKeys.v30011,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove230),
       (EN.Certificate.SharedKeys.v37619,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 59), (blockIndex 179), ByShape.mark59, ByShape.mark179, ByShape.template148, [
       (EN.Certificate.SharedKeys.v30019,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v37635,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 59), (blockIndex 180), ByShape.mark59, ByShape.mark180, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33425,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39909,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 59), (blockIndex 181), ByShape.mark59, ByShape.mark181, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33414,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39902,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 59), (blockIndex 182), ByShape.mark59, ByShape.mark182, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33380,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39910,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 59), (blockIndex 183), ByShape.mark59, ByShape.mark183, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33426,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39915,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 59), (blockIndex 184), ByShape.mark59, ByShape.mark184, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33427,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39913,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 59), (blockIndex 185), ByShape.mark59, ByShape.mark185, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33407,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39912,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 59), (blockIndex 186), ByShape.mark59, ByShape.mark186, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33390,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39910,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 59), (blockIndex 187), ByShape.mark59, ByShape.mark187, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33429,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39915,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 59), (blockIndex 188), ByShape.mark59, ByShape.mark188, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34059,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40040,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 59), (blockIndex 189), ByShape.mark59, ByShape.mark189, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34040,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40030,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 59), (blockIndex 190), ByShape.mark59, ByShape.mark190, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34029,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40007,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 59), (blockIndex 191), ByShape.mark59, ByShape.mark191, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34060,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40042,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 59), (blockIndex 192), ByShape.mark59, ByShape.mark192, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34065,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40049,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 59), (blockIndex 193), ByShape.mark59, ByShape.mark193, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34064,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40045,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 59), (blockIndex 194), ByShape.mark59, ByShape.mark194, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34063,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40044,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 59), (blockIndex 195), ByShape.mark59, ByShape.mark195, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34061,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40041,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 59), (blockIndex 196), ByShape.mark59, ByShape.mark196, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34067,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40047,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 59), (blockIndex 204), ByShape.mark59, ByShape.mark204, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40961,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42071,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 59), (blockIndex 205), ByShape.mark59, ByShape.mark205, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40962,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42072,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 59), (blockIndex 206), ByShape.mark59, ByShape.mark206, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40955,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42060,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 59), (blockIndex 207), ByShape.mark59, ByShape.mark207, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40964,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42075,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 59), (blockIndex 208), ByShape.mark59, ByShape.mark208, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40965,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42077,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 59), (blockIndex 209), ByShape.mark59, ByShape.mark209, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40967,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42079,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 59), (blockIndex 210), ByShape.mark59, ByShape.mark210, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40969,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42073,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 59), (blockIndex 211), ByShape.mark59, ByShape.mark211, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40970,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42074,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 59), (blockIndex 212), ByShape.mark59, ByShape.mark212, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41121,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v42123,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 59), (blockIndex 213), ByShape.mark59, ByShape.mark213, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41122,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v42124,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove506)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2720
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2752


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 214), ByShape.mark59, ByShape.mark214, ByShape.template152, [
      (EN.Certificate.SharedKeys.v41123,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove271),
      (EN.Certificate.SharedKeys.v42125,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 59), (blockIndex 215), ByShape.mark59, ByShape.mark215, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41123,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v42125,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove507)]⟩,
     ⟨(blockIndex 59), (blockIndex 216), ByShape.mark59, ByShape.mark216, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41123,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v42094,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 59), (blockIndex 217), ByShape.mark59, ByShape.mark217, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41122,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v42124,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove507)]⟩,
     ⟨(blockIndex 59), (blockIndex 218), ByShape.mark59, ByShape.mark218, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41122,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v42110,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 59), (blockIndex 219), ByShape.mark59, ByShape.mark219, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41124,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v42117,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 59), (blockIndex 220), ByShape.mark59, ByShape.mark220, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41198,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42195,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 59), (blockIndex 221), ByShape.mark59, ByShape.mark221, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41200,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42196,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 59), (blockIndex 222), ByShape.mark59, ByShape.mark222, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41187,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42138,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 59), (blockIndex 223), ByShape.mark59, ByShape.mark223, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41202,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42197,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 59), (blockIndex 224), ByShape.mark59, ByShape.mark224, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41204,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42199,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 59), (blockIndex 225), ByShape.mark59, ByShape.mark225, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41201,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42150,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 59), (blockIndex 226), ByShape.mark59, ByShape.mark226, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41207,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42201,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 59), (blockIndex 227), ByShape.mark59, ByShape.mark227, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41205,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42171,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 59), (blockIndex 228), ByShape.mark59, ByShape.mark228, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41206,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42180,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 59), (blockIndex 229), ByShape.mark59, ByShape.mark229, ByShape.template154, [
       (EN.Certificate.SharedKeys.v41125,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v42126,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove529)]⟩,
     ⟨(blockIndex 59), (blockIndex 231), ByShape.mark59, ByShape.mark231, ByShape.template154, [
       (EN.Certificate.SharedKeys.v41127,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v42127,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove529)]⟩,
     ⟨(blockIndex 59), (blockIndex 232), ByShape.mark59, ByShape.mark232, ByShape.template154, [
       (EN.Certificate.SharedKeys.v41131,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v42129,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove529)]⟩,
     ⟨(blockIndex 59), (blockIndex 233), ByShape.mark59, ByShape.mark233, ByShape.template154, [
       (EN.Certificate.SharedKeys.v41129,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v42128,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove529)]⟩,
     ⟨(blockIndex 59), (blockIndex 234), ByShape.mark59, ByShape.mark234, ByShape.template154, [
       (EN.Certificate.SharedKeys.v41128,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v42095,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove529)]⟩,
     ⟨(blockIndex 59), (blockIndex 235), ByShape.mark59, ByShape.mark235, ByShape.template154, [
       (EN.Certificate.SharedKeys.v41134,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v42118,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove529)]⟩,
     ⟨(blockIndex 59), (blockIndex 236), ByShape.mark59, ByShape.mark236, ByShape.template154, [
       (EN.Certificate.SharedKeys.v41133,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v42111,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove529)]⟩,
     ⟨(blockIndex 59), (blockIndex 237), ByShape.mark59, ByShape.mark237, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41219,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42202,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 59), (blockIndex 238), ByShape.mark59, ByShape.mark238, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41200,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42196,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 59), (blockIndex 239), ByShape.mark59, ByShape.mark239, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41189,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42139,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 59), (blockIndex 240), ByShape.mark59, ByShape.mark240, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41221,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42203,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 59), (blockIndex 241), ByShape.mark59, ByShape.mark241, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41226,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42207,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 59), (blockIndex 242), ByShape.mark59, ByShape.mark242, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41223,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42205,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 59), (blockIndex 243), ByShape.mark59, ByShape.mark243, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41220,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42151,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 59), (blockIndex 244), ByShape.mark59, ByShape.mark244, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41225,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42181,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 59), (blockIndex 245), ByShape.mark59, ByShape.mark245, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41224,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42172,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 59), (blockIndex 246), ByShape.mark59, ByShape.mark246, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41907,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v42258,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2752
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2784


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 247), ByShape.mark59, ByShape.mark247, ByShape.template156, [
      (EN.Certificate.SharedKeys.v41908,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove297),
      (EN.Certificate.SharedKeys.v42259,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 59), (blockIndex 248), ByShape.mark59, ByShape.mark248, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41909,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v42260,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 59), (blockIndex 249), ByShape.mark59, ByShape.mark249, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41910,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v42262,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 59), (blockIndex 250), ByShape.mark59, ByShape.mark250, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41909,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v42229,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 59), (blockIndex 251), ByShape.mark59, ByShape.mark251, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41912,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v42264,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 59), (blockIndex 252), ByShape.mark59, ByShape.mark252, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41911,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v42230,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 59), (blockIndex 253), ByShape.mark59, ByShape.mark253, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41912,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v42246,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 59), (blockIndex 254), ByShape.mark59, ByShape.mark254, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41913,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v42247,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 59), (blockIndex 255), ByShape.mark59, ByShape.mark255, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41939,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42318,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 59), (blockIndex 256), ByShape.mark59, ByShape.mark256, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41940,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42319,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 59), (blockIndex 257), ByShape.mark59, ByShape.mark257, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41926,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42279,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 59), (blockIndex 258), ByShape.mark59, ByShape.mark258, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41945,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42320,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 59), (blockIndex 259), ByShape.mark59, ByShape.mark259, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41947,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42322,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 59), (blockIndex 260), ByShape.mark59, ByShape.mark260, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41941,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42289,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 59), (blockIndex 261), ByShape.mark59, ByShape.mark261, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41949,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42324,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 59), (blockIndex 262), ByShape.mark59, ByShape.mark262, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41942,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42290,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 59), (blockIndex 263), ByShape.mark59, ByShape.mark263, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41943,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42306,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 59), (blockIndex 264), ByShape.mark59, ByShape.mark264, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41944,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42307,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 61), (blockIndex 61), ByShape.mark61, ByShape.mark61, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21276,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31899,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove361)]⟩,
     ⟨(blockIndex 61), (blockIndex 62), ByShape.mark61, ByShape.mark62, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21278,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31901,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove361)]⟩,
     ⟨(blockIndex 61), (blockIndex 63), ByShape.mark61, ByShape.mark63, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21281,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31904,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove361)]⟩,
     ⟨(blockIndex 61), (blockIndex 64), ByShape.mark61, ByShape.mark64, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21280,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31903,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove361)]⟩,
     ⟨(blockIndex 61), (blockIndex 92), ByShape.mark61, ByShape.mark92, ByShape.template143, [
       (EN.Certificate.SharedKeys.v29990,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37615,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove379)]⟩,
     ⟨(blockIndex 61), (blockIndex 93), ByShape.mark61, ByShape.mark93, ByShape.template143, [
       (EN.Certificate.SharedKeys.v30009,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37616,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove379)]⟩,
     ⟨(blockIndex 61), (blockIndex 94), ByShape.mark61, ByShape.mark94, ByShape.template143, [
       (EN.Certificate.SharedKeys.v30000,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37603,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove379)]⟩,
     ⟨(blockIndex 61), (blockIndex 97), ByShape.mark61, ByShape.mark97, ByShape.template143, [
       (EN.Certificate.SharedKeys.v30010,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37617,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove379)]⟩,
     ⟨(blockIndex 61), (blockIndex 98), ByShape.mark61, ByShape.mark98, ByShape.template143, [
       (EN.Certificate.SharedKeys.v30012,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37623,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove379)]⟩,
     ⟨(blockIndex 61), (blockIndex 99), ByShape.mark61, ByShape.mark99, ByShape.template143, [
       (EN.Certificate.SharedKeys.v30014,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37621,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove379)]⟩,
     ⟨(blockIndex 61), (blockIndex 107), ByShape.mark61, ByShape.mark107, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32854,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39449,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 61), (blockIndex 108), ByShape.mark61, ByShape.mark108, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32864,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39450,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 61), (blockIndex 109), ByShape.mark61, ByShape.mark109, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32854,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39437,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 61), (blockIndex 110), ByShape.mark61, ByShape.mark110, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32865,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39451,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2784
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2816


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 111), ByShape.mark61, ByShape.mark111, ByShape.template144, [
      (EN.Certificate.SharedKeys.v32867,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
      (EN.Certificate.SharedKeys.v39453,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 61), (blockIndex 112), ByShape.mark61, ByShape.mark112, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32868,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39456,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 61), (blockIndex 113), ByShape.mark61, ByShape.mark113, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32868,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39454,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 61), (blockIndex 114), ByShape.mark61, ByShape.mark114, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32870,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39458,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 61), (blockIndex 115), ByShape.mark61, ByShape.mark115, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33413,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39893,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 61), (blockIndex 116), ByShape.mark61, ByShape.mark116, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33420,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39894,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 61), (blockIndex 117), ByShape.mark61, ByShape.mark117, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33379,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39895,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 61), (blockIndex 118), ByShape.mark61, ByShape.mark118, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33406,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39897,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 61), (blockIndex 119), ByShape.mark61, ByShape.mark119, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33389,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39895,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove399)]⟩,
     ⟨(blockIndex 61), (blockIndex 120), ByShape.mark61, ByShape.mark120, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33421,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39900,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 61), (blockIndex 121), ByShape.mark61, ByShape.mark121, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33422,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39898,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 61), (blockIndex 122), ByShape.mark61, ByShape.mark122, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33424,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39900,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove399)]⟩,
     ⟨(blockIndex 61), (blockIndex 123), ByShape.mark61, ByShape.mark123, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34039,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40018,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 61), (blockIndex 124), ByShape.mark61, ByShape.mark124, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34050,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40019,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 61), (blockIndex 125), ByShape.mark61, ByShape.mark125, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34028,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40005,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 61), (blockIndex 126), ByShape.mark61, ByShape.mark126, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34051,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40021,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 61), (blockIndex 127), ByShape.mark61, ByShape.mark127, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34054,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40023,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 61), (blockIndex 128), ByShape.mark61, ByShape.mark128, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34052,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40020,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 61), (blockIndex 129), ByShape.mark61, ByShape.mark129, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34056,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40028,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 61), (blockIndex 130), ByShape.mark61, ByShape.mark130, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34055,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40024,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 61), (blockIndex 131), ByShape.mark61, ByShape.mark131, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34058,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40026,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 61), (blockIndex 204), ByShape.mark61, ByShape.mark204, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40963,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42065,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 61), (blockIndex 206), ByShape.mark61, ByShape.mark206, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40956,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42059,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 61), (blockIndex 207), ByShape.mark61, ByShape.mark207, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40972,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42068,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 61), (blockIndex 208), ByShape.mark61, ByShape.mark208, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40973,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42070,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 61), (blockIndex 210), ByShape.mark61, ByShape.mark210, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40975,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42067,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 61), (blockIndex 213), ByShape.mark61, ByShape.mark213, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41126,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v42115,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove507)]⟩,
     ⟨(blockIndex 61), (blockIndex 214), ByShape.mark61, ByShape.mark214, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41128,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v42113,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove507)]⟩,
     ⟨(blockIndex 61), (blockIndex 215), ByShape.mark61, ByShape.mark215, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41130,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v42112,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove507)]⟩,
     ⟨(blockIndex 61), (blockIndex 216), ByShape.mark61, ByShape.mark216, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41127,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v42093,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 61), (blockIndex 218), ByShape.mark61, ByShape.mark218, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41131,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v42109,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 61), (blockIndex 219), ByShape.mark61, ByShape.mark219, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41132,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v42114,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove507)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2816
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2848


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 220), ByShape.mark61, ByShape.mark220, ByShape.template153, [
      (EN.Certificate.SharedKeys.v41199,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
      (EN.Certificate.SharedKeys.v42188,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 61), (blockIndex 221), ByShape.mark61, ByShape.mark221, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41210,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42189,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 61), (blockIndex 222), ByShape.mark61, ByShape.mark222, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41188,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42137,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 61), (blockIndex 223), ByShape.mark61, ByShape.mark223, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41212,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42190,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 61), (blockIndex 224), ByShape.mark61, ByShape.mark224, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41214,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42192,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 61), (blockIndex 225), ByShape.mark61, ByShape.mark225, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41211,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42149,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 61), (blockIndex 226), ByShape.mark61, ByShape.mark226, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41217,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42194,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 61), (blockIndex 227), ByShape.mark61, ByShape.mark227, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41215,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42170,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 61), (blockIndex 228), ByShape.mark61, ByShape.mark228, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41216,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42179,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 61), (blockIndex 246), ByShape.mark61, ByShape.mark246, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41908,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v42254,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 61), (blockIndex 248), ByShape.mark61, ByShape.mark248, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41911,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v42255,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 61), (blockIndex 249), ByShape.mark61, ByShape.mark249, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41913,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v42257,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 61), (blockIndex 250), ByShape.mark61, ByShape.mark250, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41909,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v42228,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 61), (blockIndex 253), ByShape.mark61, ByShape.mark253, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41910,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v42245,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 61), (blockIndex 255), ByShape.mark61, ByShape.mark255, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41933,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42314,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 61), (blockIndex 257), ByShape.mark61, ByShape.mark257, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41925,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42278,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 61), (blockIndex 258), ByShape.mark61, ByShape.mark258, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41936,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42315,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 61), (blockIndex 259), ByShape.mark61, ByShape.mark259, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41938,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42317,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 61), (blockIndex 260), ByShape.mark61, ByShape.mark260, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41934,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42288,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 61), (blockIndex 263), ByShape.mark61, ByShape.mark263, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41935,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42305,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 62), (blockIndex 62), ByShape.mark62, ByShape.mark62, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21289,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31914,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove361)]⟩,
     ⟨(blockIndex 62), (blockIndex 63), ByShape.mark62, ByShape.mark63, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21291,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31916,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove361)]⟩,
     ⟨(blockIndex 62), (blockIndex 64), ByShape.mark62, ByShape.mark64, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21290,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v31915,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove362)]⟩,
     ⟨(blockIndex 62), (blockIndex 92), ByShape.mark62, ByShape.mark92, ByShape.template143, [
       (EN.Certificate.SharedKeys.v29992,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37626,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove379)]⟩,
     ⟨(blockIndex 62), (blockIndex 93), ByShape.mark62, ByShape.mark93, ByShape.template143, [
       (EN.Certificate.SharedKeys.v29995,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v37627,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove380)]⟩,
     ⟨(blockIndex 62), (blockIndex 94), ByShape.mark62, ByShape.mark94, ByShape.template143, [
       (EN.Certificate.SharedKeys.v29994,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v37607,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove379)]⟩,
     ⟨(blockIndex 62), (blockIndex 98), ByShape.mark62, ByShape.mark98, ByShape.template143, [
       (EN.Certificate.SharedKeys.v29996,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v37631,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove380)]⟩,
     ⟨(blockIndex 62), (blockIndex 99), ByShape.mark62, ByShape.mark99, ByShape.template143, [
       (EN.Certificate.SharedKeys.v29997,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v37630,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove380)]⟩,
     ⟨(blockIndex 62), (blockIndex 107), ByShape.mark62, ByShape.mark107, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32856,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39461,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 62), (blockIndex 108), ByShape.mark62, ByShape.mark108, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32872,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39470,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 62), (blockIndex 109), ByShape.mark62, ByShape.mark109, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32856,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39440,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 62), (blockIndex 110), ByShape.mark62, ByShape.mark110, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32878,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39478,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2848
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2880


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 111), ByShape.mark62, ByShape.mark111, ByShape.template144, [
      (EN.Certificate.SharedKeys.v32880,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
      (EN.Certificate.SharedKeys.v39480,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 62), (blockIndex 112), ByShape.mark62, ByShape.mark112, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32881,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39483,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 62), (blockIndex 113), ByShape.mark62, ByShape.mark113, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32881,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39481,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 62), (blockIndex 114), ByShape.mark62, ByShape.mark114, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32883,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39485,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 62), (blockIndex 115), ByShape.mark62, ByShape.mark115, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33378,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39903,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 62), (blockIndex 116), ByShape.mark62, ByShape.mark116, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33380,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39910,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 62), (blockIndex 117), ByShape.mark62, ByShape.mark117, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33374,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39916,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 62), (blockIndex 118), ByShape.mark62, ByShape.mark118, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33377,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39919,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 62), (blockIndex 119), ByShape.mark62, ByShape.mark119, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33375,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39917,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 62), (blockIndex 120), ByShape.mark62, ByShape.mark120, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33381,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39922,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 62), (blockIndex 121), ByShape.mark62, ByShape.mark121, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33382,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39920,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 62), (blockIndex 122), ByShape.mark62, ByShape.mark122, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33384,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39924,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 62), (blockIndex 123), ByShape.mark62, ByShape.mark123, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34041,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40032,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 62), (blockIndex 124), ByShape.mark62, ByShape.mark124, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34060,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40042,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 62), (blockIndex 125), ByShape.mark62, ByShape.mark125, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34030,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40009,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 62), (blockIndex 126), ByShape.mark62, ByShape.mark126, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34068,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40059,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 62), (blockIndex 127), ByShape.mark62, ByShape.mark127, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34071,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40061,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 62), (blockIndex 128), ByShape.mark62, ByShape.mark128, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34069,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40051,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 62), (blockIndex 129), ByShape.mark62, ByShape.mark129, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34073,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40066,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 62), (blockIndex 130), ByShape.mark62, ByShape.mark130, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34072,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40062,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 62), (blockIndex 131), ByShape.mark62, ByShape.mark131, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34075,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40064,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 62), (blockIndex 204), ByShape.mark62, ByShape.mark204, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40964,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42075,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 62), (blockIndex 206), ByShape.mark62, ByShape.mark206, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40957,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42061,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 62), (blockIndex 207), ByShape.mark62, ByShape.mark207, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40976,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42080,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 62), (blockIndex 208), ByShape.mark62, ByShape.mark208, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40977,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42082,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 62), (blockIndex 210), ByShape.mark62, ByShape.mark210, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40979,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42075,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove503)]⟩,
     ⟨(blockIndex 62), (blockIndex 213), ByShape.mark62, ByShape.mark213, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41127,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v42127,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 62), (blockIndex 214), ByShape.mark62, ByShape.mark214, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41135,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v42130,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 62), (blockIndex 215), ByShape.mark62, ByShape.mark215, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41137,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v42131,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 62), (blockIndex 216), ByShape.mark62, ByShape.mark216, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41136,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v42096,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 62), (blockIndex 219), ByShape.mark62, ByShape.mark219, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41140,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v42119,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 62), (blockIndex 220), ByShape.mark62, ByShape.mark220, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41202,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42197,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2880
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2912


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 221), ByShape.mark62, ByShape.mark221, ByShape.template153, [
      (EN.Certificate.SharedKeys.v41221,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
      (EN.Certificate.SharedKeys.v42203,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 62), (blockIndex 222), ByShape.mark62, ByShape.mark222, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41191,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42140,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 62), (blockIndex 223), ByShape.mark62, ByShape.mark223, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41236,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42208,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 62), (blockIndex 224), ByShape.mark62, ByShape.mark224, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41238,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42210,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 62), (blockIndex 225), ByShape.mark62, ByShape.mark225, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41229,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42152,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 62), (blockIndex 226), ByShape.mark62, ByShape.mark226, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41241,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42212,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 62), (blockIndex 227), ByShape.mark62, ByShape.mark227, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41239,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42173,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 62), (blockIndex 228), ByShape.mark62, ByShape.mark228, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41240,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42182,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 62), (blockIndex 246), ByShape.mark62, ByShape.mark246, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41909,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v42260,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 62), (blockIndex 248), ByShape.mark62, ByShape.mark248, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41914,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v42265,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 62), (blockIndex 249), ByShape.mark62, ByShape.mark249, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41916,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v42267,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 62), (blockIndex 250), ByShape.mark62, ByShape.mark250, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41915,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v42231,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 62), (blockIndex 253), ByShape.mark62, ByShape.mark253, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41918,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v42248,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 62), (blockIndex 255), ByShape.mark62, ByShape.mark255, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41945,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42320,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 62), (blockIndex 257), ByShape.mark62, ByShape.mark257, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41929,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42280,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 62), (blockIndex 258), ByShape.mark62, ByShape.mark258, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41966,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42325,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 62), (blockIndex 259), ByShape.mark62, ByShape.mark259, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41968,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42327,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 62), (blockIndex 260), ByShape.mark62, ByShape.mark260, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41954,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42291,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 62), (blockIndex 263), ByShape.mark62, ByShape.mark263, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41961,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42308,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 63), (blockIndex 63), ByShape.mark63, ByShape.mark63, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21298,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31925,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove361)]⟩,
     ⟨(blockIndex 63), (blockIndex 64), ByShape.mark63, ByShape.mark64, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21294,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v31920,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove362)]⟩,
     ⟨(blockIndex 63), (blockIndex 65), ByShape.mark63, ByShape.mark65, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21299,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31926,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove361)]⟩,
     ⟨(blockIndex 63), (blockIndex 66), ByShape.mark63, ByShape.mark66, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21297,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v31923,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove363)]⟩,
     ⟨(blockIndex 63), (blockIndex 93), ByShape.mark63, ByShape.mark93, ByShape.template143, [
       (EN.Certificate.SharedKeys.v30016,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37633,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove379)]⟩,
     ⟨(blockIndex 63), (blockIndex 94), ByShape.mark63, ByShape.mark94, ByShape.template143, [
       (EN.Certificate.SharedKeys.v30004,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37609,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove379)]⟩,
     ⟨(blockIndex 63), (blockIndex 98), ByShape.mark63, ByShape.mark98, ByShape.template143, [
       (EN.Certificate.SharedKeys.v30017,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v37637,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove380)]⟩,
     ⟨(blockIndex 63), (blockIndex 99), ByShape.mark63, ByShape.mark99, ByShape.template143, [
       (EN.Certificate.SharedKeys.v30018,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v37636,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove380)]⟩,
     ⟨(blockIndex 63), (blockIndex 107), ByShape.mark63, ByShape.mark107, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32858,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39463,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 63), (blockIndex 108), ByShape.mark63, ByShape.mark108, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32874,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39472,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 63), (blockIndex 109), ByShape.mark63, ByShape.mark109, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32858,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39442,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 63), (blockIndex 110), ByShape.mark63, ByShape.mark110, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32880,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39480,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 63), (blockIndex 111), ByShape.mark63, ByShape.mark111, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32889,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39493,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2912
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2944


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 112), ByShape.mark63, ByShape.mark112, ByShape.template144, [
      (EN.Certificate.SharedKeys.v32890,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
      (EN.Certificate.SharedKeys.v39496,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 63), (blockIndex 113), ByShape.mark63, ByShape.mark113, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32890,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39494,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 63), (blockIndex 114), ByShape.mark63, ByShape.mark114, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32892,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39498,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 63), (blockIndex 115), ByShape.mark63, ByShape.mark115, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33405,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39905,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 63), (blockIndex 116), ByShape.mark63, ByShape.mark116, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33407,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39912,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 63), (blockIndex 117), ByShape.mark63, ByShape.mark117, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33377,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39919,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 63), (blockIndex 118), ByShape.mark63, ByShape.mark118, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33404,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39930,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 63), (blockIndex 119), ByShape.mark63, ByShape.mark119, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33387,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39919,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove399)]⟩,
     ⟨(blockIndex 63), (blockIndex 120), ByShape.mark63, ByShape.mark120, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33408,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39933,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 63), (blockIndex 121), ByShape.mark63, ByShape.mark121, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33409,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39931,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 63), (blockIndex 122), ByShape.mark63, ByShape.mark122, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33411,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39933,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove399)]⟩,
     ⟨(blockIndex 63), (blockIndex 123), ByShape.mark63, ByShape.mark123, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34044,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40034,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 63), (blockIndex 124), ByShape.mark63, ByShape.mark124, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34063,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40044,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 63), (blockIndex 125), ByShape.mark63, ByShape.mark125, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34033,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40011,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 63), (blockIndex 126), ByShape.mark63, ByShape.mark126, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34071,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40061,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 63), (blockIndex 127), ByShape.mark63, ByShape.mark127, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34089,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40074,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 63), (blockIndex 128), ByShape.mark63, ByShape.mark128, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34078,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40053,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 63), (blockIndex 129), ByShape.mark63, ByShape.mark129, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34091,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40079,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 63), (blockIndex 130), ByShape.mark63, ByShape.mark130, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34090,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40075,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 63), (blockIndex 131), ByShape.mark63, ByShape.mark131, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34093,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40077,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 63), (blockIndex 157), ByShape.mark63, ByShape.mark157, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32875,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39475,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 63), (blockIndex 158), ByShape.mark63, ByShape.mark158, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32859,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39466,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 63), (blockIndex 159), ByShape.mark63, ByShape.mark159, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32860,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v39445,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 63), (blockIndex 160), ByShape.mark63, ByShape.mark160, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32881,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39483,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 63), (blockIndex 161), ByShape.mark63, ByShape.mark161, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32893,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39508,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 63), (blockIndex 162), ByShape.mark63, ByShape.mark162, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32894,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39501,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 63), (blockIndex 163), ByShape.mark63, ByShape.mark163, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32890,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39496,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 63), (blockIndex 164), ByShape.mark63, ByShape.mark164, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32896,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39510,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 63), (blockIndex 174), ByShape.mark63, ByShape.mark174, ByShape.template148, [
       (EN.Certificate.SharedKeys.v30005,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v37613,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 63), (blockIndex 176), ByShape.mark63, ByShape.mark176, ByShape.template148, [
       (EN.Certificate.SharedKeys.v30020,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v37644,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 63), (blockIndex 179), ByShape.mark63, ByShape.mark179, ByShape.template148, [
       (EN.Certificate.SharedKeys.v30021,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove230),
       (EN.Certificate.SharedKeys.v37643,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 63), (blockIndex 180), ByShape.mark63, ByShape.mark180, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33426,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39915,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2944
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2976


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 181), ByShape.mark63, ByShape.mark181, ByShape.template149, [
      (EN.Certificate.SharedKeys.v33415,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
      (EN.Certificate.SharedKeys.v39908,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 63), (blockIndex 182), ByShape.mark63, ByShape.mark182, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33381,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39922,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 63), (blockIndex 183), ByShape.mark63, ByShape.mark183, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33430,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39941,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 63), (blockIndex 184), ByShape.mark63, ByShape.mark184, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33431,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39936,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 63), (blockIndex 185), ByShape.mark63, ByShape.mark185, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33408,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39933,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 63), (blockIndex 186), ByShape.mark63, ByShape.mark186, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33391,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39924,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 63), (blockIndex 187), ByShape.mark63, ByShape.mark187, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33433,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39942,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 63), (blockIndex 188), ByShape.mark63, ByShape.mark188, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34065,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40049,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 63), (blockIndex 189), ByShape.mark63, ByShape.mark189, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34046,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40039,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 63), (blockIndex 190), ByShape.mark63, ByShape.mark190, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34035,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40016,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 63), (blockIndex 191), ByShape.mark63, ByShape.mark191, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34073,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40066,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 63), (blockIndex 192), ByShape.mark63, ByShape.mark192, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34098,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40094,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 63), (blockIndex 193), ByShape.mark63, ByShape.mark193, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34095,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40084,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 63), (blockIndex 194), ByShape.mark63, ByShape.mark194, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34091,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40079,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 63), (blockIndex 195), ByShape.mark63, ByShape.mark195, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34080,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40058,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 63), (blockIndex 196), ByShape.mark63, ByShape.mark196, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34100,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40091,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 63), (blockIndex 204), ByShape.mark63, ByShape.mark204, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40965,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42077,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 63), (blockIndex 205), ByShape.mark63, ByShape.mark205, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40967,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v42079,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove502)]⟩,
     ⟨(blockIndex 63), (blockIndex 206), ByShape.mark63, ByShape.mark206, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40958,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42063,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 63), (blockIndex 207), ByShape.mark63, ByShape.mark207, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40977,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42082,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 63), (blockIndex 208), ByShape.mark63, ByShape.mark208, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40980,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42087,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 63), (blockIndex 209), ByShape.mark63, ByShape.mark209, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40982,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42088,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 63), (blockIndex 210), ByShape.mark63, ByShape.mark210, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40984,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42077,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove503)]⟩,
     ⟨(blockIndex 63), (blockIndex 211), ByShape.mark63, ByShape.mark211, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40985,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42079,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove504)]⟩,
     ⟨(blockIndex 63), (blockIndex 213), ByShape.mark63, ByShape.mark213, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41129,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v42128,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 63), (blockIndex 214), ByShape.mark63, ByShape.mark214, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41137,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v42131,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 63), (blockIndex 216), ByShape.mark63, ByShape.mark216, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41138,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v42098,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 63), (blockIndex 219), ByShape.mark63, ByShape.mark219, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41139,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v42120,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 63), (blockIndex 220), ByShape.mark63, ByShape.mark220, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41204,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42199,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 63), (blockIndex 221), ByShape.mark63, ByShape.mark221, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41223,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42205,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 63), (blockIndex 222), ByShape.mark63, ByShape.mark222, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41193,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42142,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 63), (blockIndex 223), ByShape.mark63, ByShape.mark223, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41238,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42210,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2976
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3008


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 224), ByShape.mark63, ByShape.mark224, ByShape.template153, [
      (EN.Certificate.SharedKeys.v41249,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
      (EN.Certificate.SharedKeys.v42217,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 63), (blockIndex 225), ByShape.mark63, ByShape.mark225, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41231,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42154,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 63), (blockIndex 226), ByShape.mark63, ByShape.mark226, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41252,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42219,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 63), (blockIndex 227), ByShape.mark63, ByShape.mark227, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41250,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42175,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 63), (blockIndex 228), ByShape.mark63, ByShape.mark228, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41251,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42184,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 63), (blockIndex 229), ByShape.mark63, ByShape.mark229, ByShape.template154, [
       (EN.Certificate.SharedKeys.v41131,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v42129,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove529)]⟩,
     ⟨(blockIndex 63), (blockIndex 234), ByShape.mark63, ByShape.mark234, ByShape.template154, [
       (EN.Certificate.SharedKeys.v41130,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v42100,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove529)]⟩,
     ⟨(blockIndex 63), (blockIndex 235), ByShape.mark63, ByShape.mark235, ByShape.template154, [
       (EN.Certificate.SharedKeys.v41132,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v42122,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove529)]⟩,
     ⟨(blockIndex 63), (blockIndex 237), ByShape.mark63, ByShape.mark237, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41226,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42207,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 63), (blockIndex 238), ByShape.mark63, ByShape.mark238, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41207,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42201,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 63), (blockIndex 239), ByShape.mark63, ByShape.mark239, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41196,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42144,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 63), (blockIndex 240), ByShape.mark63, ByShape.mark240, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41241,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42212,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 63), (blockIndex 241), ByShape.mark63, ByShape.mark241, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41261,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42222,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 63), (blockIndex 242), ByShape.mark63, ByShape.mark242, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41252,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42219,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 63), (blockIndex 243), ByShape.mark63, ByShape.mark243, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41234,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42156,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 63), (blockIndex 244), ByShape.mark63, ByShape.mark244, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41259,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42186,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 63), (blockIndex 245), ByShape.mark63, ByShape.mark245, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41256,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42177,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 63), (blockIndex 246), ByShape.mark63, ByShape.mark246, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41910,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v42262,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 63), (blockIndex 247), ByShape.mark63, ByShape.mark247, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41912,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v42264,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 63), (blockIndex 248), ByShape.mark63, ByShape.mark248, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41916,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v42267,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 63), (blockIndex 249), ByShape.mark63, ByShape.mark249, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41919,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v42272,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 63), (blockIndex 250), ByShape.mark63, ByShape.mark250, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41917,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v42233,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 63), (blockIndex 251), ByShape.mark63, ByShape.mark251, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41921,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v42273,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 63), (blockIndex 252), ByShape.mark63, ByShape.mark252, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41918,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v42235,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 63), (blockIndex 253), ByShape.mark63, ByShape.mark253, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41922,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v42250,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 63), (blockIndex 254), ByShape.mark63, ByShape.mark254, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41923,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v42252,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 63), (blockIndex 255), ByShape.mark63, ByShape.mark255, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41947,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42322,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 63), (blockIndex 256), ByShape.mark63, ByShape.mark256, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41949,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v42324,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 63), (blockIndex 257), ByShape.mark63, ByShape.mark257, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41931,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42282,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 63), (blockIndex 258), ByShape.mark63, ByShape.mark258, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41968,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42327,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 63), (blockIndex 259), ByShape.mark63, ByShape.mark259, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41973,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42332,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 63), (blockIndex 260), ByShape.mark63, ByShape.mark260, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41956,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42293,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3008
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3040


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 261), ByShape.mark63, ByShape.mark261, ByShape.template157, [
      (EN.Certificate.SharedKeys.v41974,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v42333,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 63), (blockIndex 262), ByShape.mark63, ByShape.mark262, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41958,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v42295,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 63), (blockIndex 263), ByShape.mark63, ByShape.mark263, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41963,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42310,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 63), (blockIndex 264), ByShape.mark63, ByShape.mark264, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41965,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v42312,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 64), (blockIndex 64), ByShape.mark64, ByShape.mark64, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21293,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31919,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove361)]⟩,
     ⟨(blockIndex 64), (blockIndex 66), ByShape.mark64, ByShape.mark66, ByShape.template142, [
       (EN.Certificate.SharedKeys.v21296,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31922,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove361)]⟩,
     ⟨(blockIndex 64), (blockIndex 94), ByShape.mark64, ByShape.mark94, ByShape.template143, [
       (EN.Certificate.SharedKeys.v30003,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37608,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove379)]⟩,
     ⟨(blockIndex 64), (blockIndex 99), ByShape.mark64, ByShape.mark99, ByShape.template143, [
       (EN.Certificate.SharedKeys.v30006,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v37612,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove380)]⟩,
     ⟨(blockIndex 64), (blockIndex 107), ByShape.mark64, ByShape.mark107, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32857,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39462,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 64), (blockIndex 108), ByShape.mark64, ByShape.mark108, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32873,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39471,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 64), (blockIndex 109), ByShape.mark64, ByShape.mark109, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32857,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39441,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 64), (blockIndex 110), ByShape.mark64, ByShape.mark110, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32879,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39479,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 64), (blockIndex 111), ByShape.mark64, ByShape.mark111, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32885,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39487,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 64), (blockIndex 112), ByShape.mark64, ByShape.mark112, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32886,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39490,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 64), (blockIndex 113), ByShape.mark64, ByShape.mark113, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32886,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39488,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 64), (blockIndex 114), ByShape.mark64, ByShape.mark114, ByShape.template144, [
       (EN.Certificate.SharedKeys.v32888,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v39492,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove395)]⟩,
     ⟨(blockIndex 64), (blockIndex 115), ByShape.mark64, ByShape.mark115, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33397,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39904,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 64), (blockIndex 116), ByShape.mark64, ByShape.mark116, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33399,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39911,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 64), (blockIndex 117), ByShape.mark64, ByShape.mark117, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33376,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39918,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 64), (blockIndex 118), ByShape.mark64, ByShape.mark118, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33396,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39926,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 64), (blockIndex 119), ByShape.mark64, ByShape.mark119, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33386,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39918,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove399)]⟩,
     ⟨(blockIndex 64), (blockIndex 120), ByShape.mark64, ByShape.mark120, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33400,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39929,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 64), (blockIndex 121), ByShape.mark64, ByShape.mark121, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33401,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39927,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove398)]⟩,
     ⟨(blockIndex 64), (blockIndex 122), ByShape.mark64, ByShape.mark122, ByShape.template145, [
       (EN.Certificate.SharedKeys.v33403,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v39929,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove399)]⟩,
     ⟨(blockIndex 64), (blockIndex 123), ByShape.mark64, ByShape.mark123, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34043,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40033,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 64), (blockIndex 124), ByShape.mark64, ByShape.mark124, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34062,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40043,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 64), (blockIndex 125), ByShape.mark64, ByShape.mark125, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34032,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40010,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 64), (blockIndex 126), ByShape.mark64, ByShape.mark126, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34070,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40060,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 64), (blockIndex 127), ByShape.mark64, ByShape.mark127, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34084,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40068,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 64), (blockIndex 128), ByShape.mark64, ByShape.mark128, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34077,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40052,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 64), (blockIndex 129), ByShape.mark64, ByShape.mark129, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34086,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40073,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 64), (blockIndex 130), ByShape.mark64, ByShape.mark130, ByShape.template146, [
       (EN.Certificate.SharedKeys.v34085,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v40069,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3040
end
end
end

/- ENReplay.Batches.ProofsBlock343.B0012 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3072


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 131), ByShape.mark64, ByShape.mark131, ByShape.template146, [
      (EN.Certificate.SharedKeys.v34088,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove188),
      (EN.Certificate.SharedKeys.v40071,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove401)]⟩,
     ⟨(blockIndex 64), (blockIndex 157), ByShape.mark64, ByShape.mark157, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32876,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39474,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 64), (blockIndex 158), ByShape.mark64, ByShape.mark158, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32861,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39465,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 64), (blockIndex 159), ByShape.mark64, ByShape.mark159, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32861,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v39444,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 64), (blockIndex 160), ByShape.mark64, ByShape.mark160, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32882,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39482,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 64), (blockIndex 161), ByShape.mark64, ByShape.mark161, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32895,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39505,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 64), (blockIndex 162), ByShape.mark64, ByShape.mark162, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32895,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v39500,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 64), (blockIndex 163), ByShape.mark64, ByShape.mark163, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32891,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39495,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 64), (blockIndex 164), ByShape.mark64, ByShape.mark164, ByShape.template147, [
       (EN.Certificate.SharedKeys.v32898,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v39507,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 64), (blockIndex 179), ByShape.mark64, ByShape.mark179, ByShape.template148, [
       (EN.Certificate.SharedKeys.v30023,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v37642,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 64), (blockIndex 180), ByShape.mark64, ByShape.mark180, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33428,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39914,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 64), (blockIndex 181), ByShape.mark64, ByShape.mark181, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33417,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39907,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 64), (blockIndex 182), ByShape.mark64, ByShape.mark182, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33383,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39921,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 64), (blockIndex 183), ByShape.mark64, ByShape.mark183, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33432,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39938,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 64), (blockIndex 184), ByShape.mark64, ByShape.mark184, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33435,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39935,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 64), (blockIndex 185), ByShape.mark64, ByShape.mark185, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33410,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39932,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 64), (blockIndex 186), ByShape.mark64, ByShape.mark186, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33393,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39923,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 64), (blockIndex 187), ByShape.mark64, ByShape.mark187, ByShape.template149, [
       (EN.Certificate.SharedKeys.v33438,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v39940,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 64), (blockIndex 188), ByShape.mark64, ByShape.mark188, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34066,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40048,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 64), (blockIndex 189), ByShape.mark64, ByShape.mark189, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34047,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40038,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 64), (blockIndex 190), ByShape.mark64, ByShape.mark190, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34036,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40015,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 64), (blockIndex 191), ByShape.mark64, ByShape.mark191, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34074,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40065,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 64), (blockIndex 192), ByShape.mark64, ByShape.mark192, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34099,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40093,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 64), (blockIndex 193), ByShape.mark64, ByShape.mark193, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34096,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40083,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 64), (blockIndex 194), ByShape.mark64, ByShape.mark194, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34092,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40078,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 64), (blockIndex 195), ByShape.mark64, ByShape.mark195, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34081,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40057,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 64), (blockIndex 196), ByShape.mark64, ByShape.mark196, ByShape.template150, [
       (EN.Certificate.SharedKeys.v34102,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v40090,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 64), (blockIndex 204), ByShape.mark64, ByShape.mark204, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40966,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42076,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 64), (blockIndex 205), ByShape.mark64, ByShape.mark205, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40968,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v42078,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove502)]⟩,
     ⟨(blockIndex 64), (blockIndex 206), ByShape.mark64, ByShape.mark206, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40959,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42062,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 64), (blockIndex 207), ByShape.mark64, ByShape.mark207, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40978,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42081,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 64), (blockIndex 208), ByShape.mark64, ByShape.mark208, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40981,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42084,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3072
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3104


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 209), ByShape.mark64, ByShape.mark209, ByShape.template151, [
      (EN.Certificate.SharedKeys.v40983,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove269),
      (EN.Certificate.SharedKeys.v42086,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove501)]⟩,
     ⟨(blockIndex 64), (blockIndex 210), ByShape.mark64, ByShape.mark210, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40988,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42076,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove503)]⟩,
     ⟨(blockIndex 64), (blockIndex 211), ByShape.mark64, ByShape.mark211, ByShape.template151, [
       (EN.Certificate.SharedKeys.v40989,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v42078,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove504)]⟩,
     ⟨(blockIndex 64), (blockIndex 216), ByShape.mark64, ByShape.mark216, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41137,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v42097,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove506)]⟩,
     ⟨(blockIndex 64), (blockIndex 219), ByShape.mark64, ByShape.mark219, ByShape.template152, [
       (EN.Certificate.SharedKeys.v41140,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v42099,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove507)]⟩,
     ⟨(blockIndex 64), (blockIndex 220), ByShape.mark64, ByShape.mark220, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41203,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42198,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 64), (blockIndex 221), ByShape.mark64, ByShape.mark221, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41222,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42204,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 64), (blockIndex 222), ByShape.mark64, ByShape.mark222, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41192,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42141,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 64), (blockIndex 223), ByShape.mark64, ByShape.mark223, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41237,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42209,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 64), (blockIndex 224), ByShape.mark64, ByShape.mark224, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41244,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42214,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 64), (blockIndex 225), ByShape.mark64, ByShape.mark225, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41230,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42153,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 64), (blockIndex 226), ByShape.mark64, ByShape.mark226, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41247,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42216,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 64), (blockIndex 227), ByShape.mark64, ByShape.mark227, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41245,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42174,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 64), (blockIndex 228), ByShape.mark64, ByShape.mark228, ByShape.template153, [
       (EN.Certificate.SharedKeys.v41246,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v42183,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove509)]⟩,
     ⟨(blockIndex 64), (blockIndex 235), ByShape.mark64, ByShape.mark235, ByShape.template154, [
       (EN.Certificate.SharedKeys.v41142,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v42121,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove529)]⟩,
     ⟨(blockIndex 64), (blockIndex 237), ByShape.mark64, ByShape.mark237, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41227,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42206,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 64), (blockIndex 238), ByShape.mark64, ByShape.mark238, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41208,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42200,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 64), (blockIndex 239), ByShape.mark64, ByShape.mark239, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41197,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42143,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 64), (blockIndex 240), ByShape.mark64, ByShape.mark240, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41242,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42211,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 64), (blockIndex 241), ByShape.mark64, ByShape.mark241, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41262,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42221,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 64), (blockIndex 242), ByShape.mark64, ByShape.mark242, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41253,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42218,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 64), (blockIndex 243), ByShape.mark64, ByShape.mark243, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41235,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42155,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 64), (blockIndex 244), ByShape.mark64, ByShape.mark244, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41260,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42185,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 64), (blockIndex 245), ByShape.mark64, ByShape.mark245, ByShape.template155, [
       (EN.Certificate.SharedKeys.v41257,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v42176,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 64), (blockIndex 246), ByShape.mark64, ByShape.mark246, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41910,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v42261,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 64), (blockIndex 247), ByShape.mark64, ByShape.mark247, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41913,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v42263,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 64), (blockIndex 248), ByShape.mark64, ByShape.mark248, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41917,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v42266,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 64), (blockIndex 249), ByShape.mark64, ByShape.mark249, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41920,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v42269,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 64), (blockIndex 250), ByShape.mark64, ByShape.mark250, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41916,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v42232,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 64), (blockIndex 251), ByShape.mark64, ByShape.mark251, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41922,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v42271,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 64), (blockIndex 252), ByShape.mark64, ByShape.mark252, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41918,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v42234,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 64), (blockIndex 253), ByShape.mark64, ByShape.mark253, ByShape.template156, [
       (EN.Certificate.SharedKeys.v41921,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v42249,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove534)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3104
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3136


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 254), ByShape.mark64, ByShape.mark254, ByShape.template156, [
      (EN.Certificate.SharedKeys.v41922,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove298),
      (EN.Certificate.SharedKeys.v42251,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 64), (blockIndex 255), ByShape.mark64, ByShape.mark255, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41946,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42321,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 64), (blockIndex 256), ByShape.mark64, ByShape.mark256, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41948,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v42323,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 64), (blockIndex 257), ByShape.mark64, ByShape.mark257, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41930,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42281,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 64), (blockIndex 258), ByShape.mark64, ByShape.mark258, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41967,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42326,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 64), (blockIndex 259), ByShape.mark64, ByShape.mark259, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41970,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42329,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 64), (blockIndex 260), ByShape.mark64, ByShape.mark260, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41955,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42292,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 64), (blockIndex 261), ByShape.mark64, ByShape.mark261, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41972,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42331,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 64), (blockIndex 262), ByShape.mark64, ByShape.mark262, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41957,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v42294,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 64), (blockIndex 263), ByShape.mark64, ByShape.mark263, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41962,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v42309,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 64), (blockIndex 264), ByShape.mark64, ByShape.mark264, ByShape.template157, [
       (EN.Certificate.SharedKeys.v41964,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v42311,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 107), (blockIndex 107), ByShape.mark107, ByShape.mark107, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35194,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v44033,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove402)]⟩,
     ⟨(blockIndex 107), (blockIndex 108), ByShape.mark107, ByShape.mark108, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35195,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v44035,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove402)]⟩,
     ⟨(blockIndex 107), (blockIndex 109), ByShape.mark107, ByShape.mark109, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35196,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v44034,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove403)]⟩,
     ⟨(blockIndex 107), (blockIndex 110), ByShape.mark107, ByShape.mark110, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35198,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v44036,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove402)]⟩,
     ⟨(blockIndex 107), (blockIndex 111), ByShape.mark107, ByShape.mark111, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35201,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v44037,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove402)]⟩,
     ⟨(blockIndex 107), (blockIndex 112), ByShape.mark107, ByShape.mark112, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35197,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v44038,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove402)]⟩,
     ⟨(blockIndex 107), (blockIndex 113), ByShape.mark107, ByShape.mark113, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35199,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v44039,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove403)]⟩,
     ⟨(blockIndex 107), (blockIndex 114), ByShape.mark107, ByShape.mark114, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35200,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v44040,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove403)]⟩,
     ⟨(blockIndex 107), (blockIndex 115), ByShape.mark107, ByShape.mark115, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38875,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v44294,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove409)]⟩,
     ⟨(blockIndex 107), (blockIndex 116), ByShape.mark107, ByShape.mark116, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38877,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v44296,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove409)]⟩,
     ⟨(blockIndex 107), (blockIndex 117), ByShape.mark107, ByShape.mark117, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38878,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v44297,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove409)]⟩,
     ⟨(blockIndex 107), (blockIndex 118), ByShape.mark107, ByShape.mark118, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38880,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v44298,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove409)]⟩,
     ⟨(blockIndex 107), (blockIndex 119), ByShape.mark107, ByShape.mark119, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38879,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v44297,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 107), (blockIndex 120), ByShape.mark107, ByShape.mark120, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38881,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v44300,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove409)]⟩,
     ⟨(blockIndex 107), (blockIndex 121), ByShape.mark107, ByShape.mark121, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38882,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v44299,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove409)]⟩,
     ⟨(blockIndex 107), (blockIndex 122), ByShape.mark107, ByShape.mark122, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38884,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v44300,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 107), (blockIndex 123), ByShape.mark107, ByShape.mark123, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39436,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44349,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 107), (blockIndex 124), ByShape.mark107, ByShape.mark124, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39439,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44351,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 107), (blockIndex 125), ByShape.mark107, ByShape.mark125, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39437,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44340,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 107), (blockIndex 126), ByShape.mark107, ByShape.mark126, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39440,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44353,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 107), (blockIndex 127), ByShape.mark107, ByShape.mark127, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39442,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44354,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3136
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3168


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 107), (blockIndex 128), ByShape.mark107, ByShape.mark128, ByShape.template160,
      [(EN.Certificate.SharedKeys.v39441,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
      (EN.Certificate.SharedKeys.v44352,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 107), (blockIndex 129), ByShape.mark107, ByShape.mark129, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39443,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44358,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 107), (blockIndex 130), ByShape.mark107, ByShape.mark130, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39444,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44355,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 107), (blockIndex 131), ByShape.mark107, ByShape.mark131, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39446,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44356,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 107), (blockIndex 157), ByShape.mark107, ByShape.mark157, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44804,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v45140,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 107), (blockIndex 158), ByShape.mark107, ByShape.mark158, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44805,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v45141,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 107), (blockIndex 159), ByShape.mark107, ByShape.mark159, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44805,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v45130,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 107), (blockIndex 160), ByShape.mark107, ByShape.mark160, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44808,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v45143,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 107), (blockIndex 161), ByShape.mark107, ByShape.mark161, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44811,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v45144,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 107), (blockIndex 162), ByShape.mark107, ByShape.mark162, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44811,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v45142,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 107), (blockIndex 163), ByShape.mark107, ByShape.mark163, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44807,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v45149,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 107), (blockIndex 164), ByShape.mark107, ByShape.mark164, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44812,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v45146,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 107), (blockIndex 180), ByShape.mark107, ByShape.mark180, ByShape.template162,
       [(EN.Certificate.SharedKeys.v44813,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v45162,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 107), (blockIndex 181), ByShape.mark107, ByShape.mark181, ByShape.template162,
       [(EN.Certificate.SharedKeys.v44814,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v45159,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 107), (blockIndex 183), ByShape.mark107, ByShape.mark183, ByShape.template162,
       [(EN.Certificate.SharedKeys.v44817,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v45166,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 107), (blockIndex 184), ByShape.mark107, ByShape.mark184, ByShape.template162,
       [(EN.Certificate.SharedKeys.v44818,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v45165,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 107), (blockIndex 185), ByShape.mark107, ByShape.mark185, ByShape.template162,
       [(EN.Certificate.SharedKeys.v44807,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v45149,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 107), (blockIndex 186), ByShape.mark107, ByShape.mark186, ByShape.template162,
       [(EN.Certificate.SharedKeys.v44811,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v45139,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 107), (blockIndex 187), ByShape.mark107, ByShape.mark187, ByShape.template162,
       [(EN.Certificate.SharedKeys.v44817,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v45157,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 107), (blockIndex 188), ByShape.mark107, ByShape.mark188, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44893,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45329,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 107), (blockIndex 189), ByShape.mark107, ByShape.mark189, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44895,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45321,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 107), (blockIndex 190), ByShape.mark107, ByShape.mark190, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44894,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45311,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 107), (blockIndex 191), ByShape.mark107, ByShape.mark191, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44899,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45323,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 107), (blockIndex 192), ByShape.mark107, ByShape.mark192, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44904,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45335,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 107), (blockIndex 193), ByShape.mark107, ByShape.mark193, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44902,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45333,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 107), (blockIndex 194), ByShape.mark107, ByShape.mark194, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44897,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45330,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 107), (blockIndex 195), ByShape.mark107, ByShape.mark195, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44898,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45314,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 107), (blockIndex 196), ByShape.mark107, ByShape.mark196, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44903,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45334,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 107), (blockIndex 204), ByShape.mark107, ByShape.mark204, ByShape.template164,
       [(EN.Certificate.SharedKeys.v38902,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v44311,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove540)]⟩,
     ⟨(blockIndex 107), (blockIndex 206), ByShape.mark107, ByShape.mark206, ByShape.template164,
       [(EN.Certificate.SharedKeys.v38903,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v44309,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove540)]⟩,
     ⟨(blockIndex 107), (blockIndex 207), ByShape.mark107, ByShape.mark207, ByShape.template164,
       [(EN.Certificate.SharedKeys.v38897,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v44306,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove540)]⟩,
     ⟨(blockIndex 107), (blockIndex 208), ByShape.mark107, ByShape.mark208, ByShape.template164,
       [(EN.Certificate.SharedKeys.v38897,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v44306,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove542)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3168
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3200


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 107), (blockIndex 209), ByShape.mark107, ByShape.mark209, ByShape.template164,
      [(EN.Certificate.SharedKeys.v38881,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove307),
      (EN.Certificate.SharedKeys.v44300,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove540)]⟩,
     ⟨(blockIndex 107), (blockIndex 210), ByShape.mark107, ByShape.mark210, ByShape.template164,
       [(EN.Certificate.SharedKeys.v38904,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v44312,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove542)]⟩,
     ⟨(blockIndex 107), (blockIndex 211), ByShape.mark107, ByShape.mark211, ByShape.template164,
       [(EN.Certificate.SharedKeys.v38890,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v44301,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove543)]⟩,
     ⟨(blockIndex 107), (blockIndex 220), ByShape.mark107, ByShape.mark220, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45128,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45662,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 107), (blockIndex 221), ByShape.mark107, ByShape.mark221, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45130,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45664,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 107), (blockIndex 222), ByShape.mark107, ByShape.mark222, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45129,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v45629,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 107), (blockIndex 223), ByShape.mark107, ByShape.mark223, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45133,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45665,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 107), (blockIndex 224), ByShape.mark107, ByShape.mark224, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45139,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45666,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 107), (blockIndex 225), ByShape.mark107, ByShape.mark225, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45137,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45638,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 107), (blockIndex 226), ByShape.mark107, ByShape.mark226, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45132,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45667,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 107), (blockIndex 227), ByShape.mark107, ByShape.mark227, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45135,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45647,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 107), (blockIndex 228), ByShape.mark107, ByShape.mark228, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45138,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45656,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 107), (blockIndex 237), ByShape.mark107, ByShape.mark237, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39499,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44396,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 107), (blockIndex 238), ByShape.mark107, ByShape.mark238, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39481,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44380,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 107), (blockIndex 239), ByShape.mark107, ByShape.mark239, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39500,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44389,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 107), (blockIndex 240), ByShape.mark107, ByShape.mark240, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39473,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44367,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 107), (blockIndex 241), ByShape.mark107, ByShape.mark241, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39494,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44385,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 107), (blockIndex 242), ByShape.mark107, ByShape.mark242, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39443,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44358,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 107), (blockIndex 243), ByShape.mark107, ByShape.mark243, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39454,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44347,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 107), (blockIndex 244), ByShape.mark107, ByShape.mark244, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39502,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44393,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 107), (blockIndex 245), ByShape.mark107, ByShape.mark245, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39488,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44374,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 107), (blockIndex 246), ByShape.mark107, ByShape.mark246, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45150,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45682,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 107), (blockIndex 247), ByShape.mark107, ByShape.mark247, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45151,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45677,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 107), (blockIndex 248), ByShape.mark107, ByShape.mark248, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45142,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45673,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 107), (blockIndex 249), ByShape.mark107, ByShape.mark249, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45157,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45680,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 107), (blockIndex 250), ByShape.mark107, ByShape.mark250, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45156,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45660,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 107), (blockIndex 251), ByShape.mark107, ByShape.mark251, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45132,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45667,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 107), (blockIndex 252), ByShape.mark107, ByShape.mark252, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45137,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v45633,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 107), (blockIndex 253), ByShape.mark107, ByShape.mark253, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45153,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45652,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 107), (blockIndex 254), ByShape.mark107, ByShape.mark254, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45155,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45642,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 107), (blockIndex 255), ByShape.mark107, ByShape.mark255, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45296,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45713,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 107), (blockIndex 256), ByShape.mark107, ByShape.mark256, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45298,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45715,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3200
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3232


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 107), (blockIndex 257), ByShape.mark107, ByShape.mark257, ByShape.template168,
      [(EN.Certificate.SharedKeys.v45297,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
      (EN.Certificate.SharedKeys.v45691,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 107), (blockIndex 258), ByShape.mark107, ByShape.mark258, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45302,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45716,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 107), (blockIndex 259), ByShape.mark107, ByShape.mark259, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45308,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45717,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 107), (blockIndex 260), ByShape.mark107, ByShape.mark260, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45306,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45700,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 107), (blockIndex 261), ByShape.mark107, ByShape.mark261, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45300,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45718,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 107), (blockIndex 262), ByShape.mark107, ByShape.mark262, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45301,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45695,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 107), (blockIndex 263), ByShape.mark107, ByShape.mark263, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45304,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45708,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 107), (blockIndex 264), ByShape.mark107, ByShape.mark264, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45307,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45704,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 108), (blockIndex 108), ByShape.mark108, ByShape.mark108, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35202,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v44042,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove402)]⟩,
     ⟨(blockIndex 108), (blockIndex 109), ByShape.mark108, ByShape.mark109, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35203,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v44035,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove405)]⟩,
     ⟨(blockIndex 108), (blockIndex 110), ByShape.mark108, ByShape.mark110, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35204,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v44043,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove402)]⟩,
     ⟨(blockIndex 108), (blockIndex 111), ByShape.mark108, ByShape.mark111, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35207,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v44044,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove402)]⟩,
     ⟨(blockIndex 108), (blockIndex 113), ByShape.mark108, ByShape.mark113, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35205,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v44036,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove408)]⟩,
     ⟨(blockIndex 108), (blockIndex 114), ByShape.mark108, ByShape.mark114, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35206,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v44045,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove403)]⟩,
     ⟨(blockIndex 108), (blockIndex 115), ByShape.mark108, ByShape.mark115, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38877,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v44296,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove409)]⟩,
     ⟨(blockIndex 108), (blockIndex 116), ByShape.mark108, ByShape.mark116, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38895,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v44303,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove409)]⟩,
     ⟨(blockIndex 108), (blockIndex 118), ByShape.mark108, ByShape.mark118, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38896,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v44304,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove409)]⟩,
     ⟨(blockIndex 108), (blockIndex 119), ByShape.mark108, ByShape.mark119, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38889,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v44298,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove414)]⟩,
     ⟨(blockIndex 108), (blockIndex 121), ByShape.mark108, ByShape.mark121, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38898,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v44305,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove409)]⟩,
     ⟨(blockIndex 108), (blockIndex 122), ByShape.mark108, ByShape.mark122, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38900,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v44306,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 108), (blockIndex 123), ByShape.mark108, ByShape.mark123, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39439,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44351,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 108), (blockIndex 124), ByShape.mark108, ByShape.mark124, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39469,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44361,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 108), (blockIndex 125), ByShape.mark108, ByShape.mark125, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39450,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44341,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 108), (blockIndex 126), ByShape.mark108, ByShape.mark126, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39470,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44363,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 108), (blockIndex 127), ByShape.mark108, ByShape.mark127, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39472,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44364,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 108), (blockIndex 128), ByShape.mark108, ByShape.mark128, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39471,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44362,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 108), (blockIndex 129), ByShape.mark108, ByShape.mark129, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39473,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44367,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 108), (blockIndex 130), ByShape.mark108, ByShape.mark130, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39474,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44365,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 108), (blockIndex 131), ByShape.mark108, ByShape.mark131, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39476,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44366,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 108), (blockIndex 157), ByShape.mark108, ByShape.mark157, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44805,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v45141,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 108), (blockIndex 159), ByShape.mark108, ByShape.mark159, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44806,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v45131,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 108), (blockIndex 160), ByShape.mark108, ByShape.mark160, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44808,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v45143,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove470)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3232
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3264


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 108), (blockIndex 162), ByShape.mark108, ByShape.mark162, ByShape.template161,
      [(EN.Certificate.SharedKeys.v44809,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove235),
      (EN.Certificate.SharedKeys.v45147,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 108), (blockIndex 163), ByShape.mark108, ByShape.mark163, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44811,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v45144,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 108), (blockIndex 164), ByShape.mark108, ByShape.mark164, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44810,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v45148,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 108), (blockIndex 180), ByShape.mark108, ByShape.mark180, ByShape.template162,
       [(EN.Certificate.SharedKeys.v44814,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v45159,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 108), (blockIndex 181), ByShape.mark108, ByShape.mark181, ByShape.template162,
       [(EN.Certificate.SharedKeys.v44819,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v45158,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 108), (blockIndex 184), ByShape.mark108, ByShape.mark184, ByShape.template162,
       [(EN.Certificate.SharedKeys.v44820,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v45161,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 108), (blockIndex 186), ByShape.mark108, ByShape.mark186, ByShape.template162,
       [(EN.Certificate.SharedKeys.v44808,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v45133,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 108), (blockIndex 187), ByShape.mark108, ByShape.mark187, ByShape.template162,
       [(EN.Certificate.SharedKeys.v44814,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v45151,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 108), (blockIndex 188), ByShape.mark108, ByShape.mark188, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44895,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45321,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 108), (blockIndex 189), ByShape.mark108, ByShape.mark189, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44913,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45320,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 108), (blockIndex 190), ByShape.mark108, ByShape.mark190, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44906,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45310,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 108), (blockIndex 191), ByShape.mark108, ByShape.mark191, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44914,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45322,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 108), (blockIndex 192), ByShape.mark108, ByShape.mark192, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44918,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45328,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 108), (blockIndex 193), ByShape.mark108, ByShape.mark193, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44916,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45326,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 108), (blockIndex 194), ByShape.mark108, ByShape.mark194, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44899,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v45323,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 108), (blockIndex 195), ByShape.mark108, ByShape.mark195, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44908,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v45313,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove474)]⟩,
     ⟨(blockIndex 108), (blockIndex 196), ByShape.mark108, ByShape.mark196, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44917,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45327,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 108), (blockIndex 206), ByShape.mark108, ByShape.mark206, ByShape.template164,
       [(EN.Certificate.SharedKeys.v38885,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v44302,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove542)]⟩,
     ⟨(blockIndex 108), (blockIndex 207), ByShape.mark108, ByShape.mark207, ByShape.template164,
       [(EN.Certificate.SharedKeys.v38880,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v44298,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove542)]⟩,
     ⟨(blockIndex 108), (blockIndex 209), ByShape.mark108, ByShape.mark209, ByShape.template164,
       [(EN.Certificate.SharedKeys.v38878,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v44297,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove540)]⟩,
     ⟨(blockIndex 108), (blockIndex 210), ByShape.mark108, ByShape.mark210, ByShape.template164,
       [(EN.Certificate.SharedKeys.v38883,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v44301,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove542)]⟩,
     ⟨(blockIndex 108), (blockIndex 211), ByShape.mark108, ByShape.mark211, ByShape.template164,
       [(EN.Certificate.SharedKeys.v38876,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v44295,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove542)]⟩,
     ⟨(blockIndex 108), (blockIndex 220), ByShape.mark108, ByShape.mark220, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45130,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45664,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 108), (blockIndex 221), ByShape.mark108, ByShape.mark221, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45140,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45670,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 108), (blockIndex 222), ByShape.mark108, ByShape.mark222, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45131,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v45630,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 108), (blockIndex 223), ByShape.mark108, ByShape.mark223, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45143,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45671,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 108), (blockIndex 224), ByShape.mark108, ByShape.mark224, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45149,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45672,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 108), (blockIndex 225), ByShape.mark108, ByShape.mark225, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45147,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45639,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 108), (blockIndex 226), ByShape.mark108, ByShape.mark226, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45142,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45673,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 108), (blockIndex 227), ByShape.mark108, ByShape.mark227, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45145,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45649,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 108), (blockIndex 228), ByShape.mark108, ByShape.mark228, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45148,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45657,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 108), (blockIndex 237), ByShape.mark108, ByShape.mark237, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39481,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44380,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3264
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3296


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 108), (blockIndex 238), ByShape.mark108, ByShape.mark238, ByShape.template166,
      [(EN.Certificate.SharedKeys.v39478,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
      (EN.Certificate.SharedKeys.v44376,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 108), (blockIndex 239), ByShape.mark108, ByShape.mark239, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39482,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44378,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 108), (blockIndex 240), ByShape.mark108, ByShape.mark240, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39470,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44363,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 108), (blockIndex 241), ByShape.mark108, ByShape.mark241, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39480,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44377,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 108), (blockIndex 242), ByShape.mark108, ByShape.mark242, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39440,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44353,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 108), (blockIndex 243), ByShape.mark108, ByShape.mark243, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39451,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44343,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 108), (blockIndex 244), ByShape.mark108, ByShape.mark244, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39484,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44379,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 108), (blockIndex 245), ByShape.mark108, ByShape.mark245, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39479,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44370,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 108), (blockIndex 246), ByShape.mark108, ByShape.mark246, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45151,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45677,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 108), (blockIndex 247), ByShape.mark108, ByShape.mark247, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45158,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45675,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 108), (blockIndex 248), ByShape.mark108, ByShape.mark248, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45143,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45671,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 108), (blockIndex 249), ByShape.mark108, ByShape.mark249, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45159,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v45676,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 108), (blockIndex 250), ByShape.mark108, ByShape.mark250, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45161,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v45658,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 108), (blockIndex 251), ByShape.mark108, ByShape.mark251, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45133,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45665,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 108), (blockIndex 252), ByShape.mark108, ByShape.mark252, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45133,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v45631,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 108), (blockIndex 253), ByShape.mark108, ByShape.mark253, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45160,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45650,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 108), (blockIndex 254), ByShape.mark108, ByShape.mark254, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45151,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v45640,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 108), (blockIndex 255), ByShape.mark108, ByShape.mark255, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45298,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45715,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 108), (blockIndex 256), ByShape.mark108, ByShape.mark256, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45320,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45721,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 108), (blockIndex 257), ByShape.mark108, ByShape.mark257, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45310,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45692,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 108), (blockIndex 258), ByShape.mark108, ByShape.mark258, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45322,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45722,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 108), (blockIndex 259), ByShape.mark108, ByShape.mark259, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45328,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45723,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 108), (blockIndex 260), ByShape.mark108, ByShape.mark260, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45326,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45701,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 108), (blockIndex 261), ByShape.mark108, ByShape.mark261, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45302,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v45716,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 108), (blockIndex 262), ByShape.mark108, ByShape.mark262, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45313,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v45693,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 108), (blockIndex 263), ByShape.mark108, ByShape.mark263, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45324,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45710,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 108), (blockIndex 264), ByShape.mark108, ByShape.mark264, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45327,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45702,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 109), (blockIndex 109), ByShape.mark109, ByShape.mark109, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35209,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v44034,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove407)]⟩,
     ⟨(blockIndex 109), (blockIndex 111), ByShape.mark109, ByShape.mark111, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35214,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v44037,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove404)]⟩,
     ⟨(blockIndex 109), (blockIndex 113), ByShape.mark109, ByShape.mark113, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35211,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v44039,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove406)]⟩,
     ⟨(blockIndex 109), (blockIndex 114), ByShape.mark109, ByShape.mark114, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35213,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v44041,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove404)]⟩,
     ⟨(blockIndex 109), (blockIndex 116), ByShape.mark109, ByShape.mark116, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38887,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v44296,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove410)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3296
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3328


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 109), (blockIndex 119), ByShape.mark109, ByShape.mark119, ByShape.template159,
      [(EN.Certificate.SharedKeys.v38888,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
      (EN.Certificate.SharedKeys.v44297,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove412)]⟩,
     ⟨(blockIndex 109), (blockIndex 121), ByShape.mark109, ByShape.mark121, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38891,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v44299,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 109), (blockIndex 122), ByShape.mark109, ByShape.mark122, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38893,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v44301,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove412)]⟩,
     ⟨(blockIndex 109), (blockIndex 123), ByShape.mark109, ByShape.mark123, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39438,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44350,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 109), (blockIndex 124), ByShape.mark109, ByShape.mark124, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39460,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44351,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 109), (blockIndex 125), ByShape.mark109, ByShape.mark125, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39449,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44340,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 109), (blockIndex 126), ByShape.mark109, ByShape.mark126, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39461,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44353,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 109), (blockIndex 127), ByShape.mark109, ByShape.mark127, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39463,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44354,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 109), (blockIndex 128), ByShape.mark109, ByShape.mark128, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39462,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44352,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 109), (blockIndex 129), ByShape.mark109, ByShape.mark129, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39464,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44359,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 109), (blockIndex 130), ByShape.mark109, ByShape.mark130, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39465,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44355,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 109), (blockIndex 131), ByShape.mark109, ByShape.mark131, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39467,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44357,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 109), (blockIndex 159), ByShape.mark109, ByShape.mark159, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44805,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v45129,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 109), (blockIndex 162), ByShape.mark109, ByShape.mark162, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44811,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v45137,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 109), (blockIndex 163), ByShape.mark109, ByShape.mark163, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44809,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v45134,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 109), (blockIndex 164), ByShape.mark109, ByShape.mark164, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44812,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v45138,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 109), (blockIndex 180), ByShape.mark109, ByShape.mark180, ByShape.template162,
       [(EN.Certificate.SharedKeys.v44815,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v45152,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 109), (blockIndex 184), ByShape.mark109, ByShape.mark184, ByShape.template162,
       [(EN.Certificate.SharedKeys.v44818,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v45156,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 109), (blockIndex 187), ByShape.mark109, ByShape.mark187, ByShape.template162,
       [(EN.Certificate.SharedKeys.v44817,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v45155,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 109), (blockIndex 188), ByShape.mark109, ByShape.mark188, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44896,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45299,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 109), (blockIndex 189), ByShape.mark109, ByShape.mark189, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44895,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v45298,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 109), (blockIndex 190), ByShape.mark109, ByShape.mark190, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44894,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v45297,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 109), (blockIndex 191), ByShape.mark109, ByShape.mark191, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44899,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v45302,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 109), (blockIndex 192), ByShape.mark109, ByShape.mark192, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44904,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v45308,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 109), (blockIndex 193), ByShape.mark109, ByShape.mark193, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44902,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v45306,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 109), (blockIndex 194), ByShape.mark109, ByShape.mark194, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44900,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v45303,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 109), (blockIndex 195), ByShape.mark109, ByShape.mark195, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44898,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v45301,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 109), (blockIndex 196), ByShape.mark109, ByShape.mark196, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44903,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v45307,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 109), (blockIndex 206), ByShape.mark109, ByShape.mark206, ByShape.template164,
       [(EN.Certificate.SharedKeys.v38906,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v44309,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 109), (blockIndex 207), ByShape.mark109, ByShape.mark207, ByShape.template164,
       [(EN.Certificate.SharedKeys.v38899,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v44306,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 109), (blockIndex 210), ByShape.mark109, ByShape.mark210, ByShape.template164,
       [(EN.Certificate.SharedKeys.v38910,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v44313,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 109), (blockIndex 220), ByShape.mark109, ByShape.mark220, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45131,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45663,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3328
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3360


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 109), (blockIndex 221), ByShape.mark109, ByShape.mark221, ByShape.template165,
      [(EN.Certificate.SharedKeys.v45141,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
      (EN.Certificate.SharedKeys.v45664,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 109), (blockIndex 222), ByShape.mark109, ByShape.mark222, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45130,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v45629,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 109), (blockIndex 223), ByShape.mark109, ByShape.mark223, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45143,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v45665,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 109), (blockIndex 224), ByShape.mark109, ByShape.mark224, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45144,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v45666,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 109), (blockIndex 225), ByShape.mark109, ByShape.mark225, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45142,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v45638,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 109), (blockIndex 226), ByShape.mark109, ByShape.mark226, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45147,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v45668,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 109), (blockIndex 227), ByShape.mark109, ByShape.mark227, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45145,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v45648,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 109), (blockIndex 228), ByShape.mark109, ByShape.mark228, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45146,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v45656,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 109), (blockIndex 237), ByShape.mark109, ByShape.mark237, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39501,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44397,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 109), (blockIndex 238), ByShape.mark109, ByShape.mark238, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39483,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44380,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 109), (blockIndex 239), ByShape.mark109, ByShape.mark239, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39505,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44389,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 109), (blockIndex 240), ByShape.mark109, ByShape.mark240, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39475,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44367,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 109), (blockIndex 241), ByShape.mark109, ByShape.mark241, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39496,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44385,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 109), (blockIndex 242), ByShape.mark109, ByShape.mark242, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39445,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44359,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 109), (blockIndex 243), ByShape.mark109, ByShape.mark243, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39456,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44347,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 109), (blockIndex 244), ByShape.mark109, ByShape.mark244, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39509,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44394,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 109), (blockIndex 245), ByShape.mark109, ByShape.mark245, ByShape.template166,
       [(EN.Certificate.SharedKeys.v39490,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v44374,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove549)]⟩,
     ⟨(blockIndex 109), (blockIndex 246), ByShape.mark109, ByShape.mark246, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45152,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45683,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 109), (blockIndex 247), ByShape.mark109, ByShape.mark247, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45159,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45677,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove553)]⟩,
     ⟨(blockIndex 109), (blockIndex 248), ByShape.mark109, ByShape.mark248, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45144,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45673,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove553)]⟩,
     ⟨(blockIndex 109), (blockIndex 249), ByShape.mark109, ByShape.mark249, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45166,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45680,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove553)]⟩,
     ⟨(blockIndex 109), (blockIndex 250), ByShape.mark109, ByShape.mark250, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45165,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45660,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove553)]⟩,
     ⟨(blockIndex 109), (blockIndex 251), ByShape.mark109, ByShape.mark251, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45134,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45668,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 109), (blockIndex 252), ByShape.mark109, ByShape.mark252, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45139,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v45633,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove553)]⟩,
     ⟨(blockIndex 109), (blockIndex 253), ByShape.mark109, ByShape.mark253, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45163,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v45653,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 109), (blockIndex 254), ByShape.mark109, ByShape.mark254, ByShape.template167,
       [(EN.Certificate.SharedKeys.v45157,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v45642,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove553)]⟩,
     ⟨(blockIndex 109), (blockIndex 255), ByShape.mark109, ByShape.mark255, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45299,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45714,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 109), (blockIndex 256), ByShape.mark109, ByShape.mark256, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45321,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45715,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 109), (blockIndex 257), ByShape.mark109, ByShape.mark257, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45311,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45691,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 109), (blockIndex 258), ByShape.mark109, ByShape.mark258, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45323,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v45716,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 109), (blockIndex 259), ByShape.mark109, ByShape.mark259, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45335,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45717,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 109), (blockIndex 260), ByShape.mark109, ByShape.mark260, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45333,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45700,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove555)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3360
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3392


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 109), (blockIndex 261), ByShape.mark109, ByShape.mark261, ByShape.template168,
      [(EN.Certificate.SharedKeys.v45303,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove321),
      (EN.Certificate.SharedKeys.v45719,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 109), (blockIndex 262), ByShape.mark109, ByShape.mark262, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45314,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v45695,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove557)]⟩,
     ⟨(blockIndex 109), (blockIndex 263), ByShape.mark109, ByShape.mark263, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45331,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45709,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 109), (blockIndex 264), ByShape.mark109, ByShape.mark264, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45334,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45704,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove557)]⟩,
     ⟨(blockIndex 111), (blockIndex 111), ByShape.mark111, ByShape.mark111, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35218,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v44046,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove402)]⟩,
     ⟨(blockIndex 111), (blockIndex 114), ByShape.mark111, ByShape.mark114, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35217,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v44047,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove403)]⟩,
     ⟨(blockIndex 111), (blockIndex 116), ByShape.mark111, ByShape.mark116, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38896,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v44304,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove409)]⟩,
     ⟨(blockIndex 111), (blockIndex 121), ByShape.mark111, ByShape.mark121, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38901,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v44307,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove413)]⟩,
     ⟨(blockIndex 111), (blockIndex 123), ByShape.mark111, ByShape.mark123, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39442,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44354,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 111), (blockIndex 124), ByShape.mark111, ByShape.mark124, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39472,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44364,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 111), (blockIndex 125), ByShape.mark111, ByShape.mark125, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39453,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44344,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 111), (blockIndex 126), ByShape.mark111, ByShape.mark126, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39480,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44377,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 111), (blockIndex 127), ByShape.mark111, ByShape.mark127, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39493,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44382,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 111), (blockIndex 128), ByShape.mark111, ByShape.mark128, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39487,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44371,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 111), (blockIndex 129), ByShape.mark111, ByShape.mark129, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39494,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44385,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 111), (blockIndex 130), ByShape.mark111, ByShape.mark130, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39495,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44383,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 111), (blockIndex 131), ByShape.mark111, ByShape.mark131, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39497,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44384,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 111), (blockIndex 163), ByShape.mark111, ByShape.mark163, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44817,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v45166,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 111), (blockIndex 164), ByShape.mark111, ByShape.mark164, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44816,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v45164,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 111), (blockIndex 188), ByShape.mark111, ByShape.mark188, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44904,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45335,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 111), (blockIndex 189), ByShape.mark111, ByShape.mark189, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44918,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45328,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 111), (blockIndex 190), ByShape.mark111, ByShape.mark190, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44912,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45319,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 111), (blockIndex 192), ByShape.mark111, ByShape.mark192, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44925,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45346,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 111), (blockIndex 193), ByShape.mark111, ByShape.mark193, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44924,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45345,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 111), (blockIndex 220), ByShape.mark111, ByShape.mark220, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45139,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45666,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 111), (blockIndex 221), ByShape.mark111, ByShape.mark221, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45149,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45672,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 111), (blockIndex 222), ByShape.mark111, ByShape.mark222, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45134,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v45632,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 111), (blockIndex 223), ByShape.mark111, ByShape.mark223, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45159,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v45676,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 111), (blockIndex 224), ByShape.mark111, ByShape.mark224, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45162,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v45679,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 111), (blockIndex 225), ByShape.mark111, ByShape.mark225, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45152,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v45641,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 111), (blockIndex 226), ByShape.mark111, ByShape.mark226, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45157,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45680,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 111), (blockIndex 227), ByShape.mark111, ByShape.mark227, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45163,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v45651,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3392
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3424


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 111), (blockIndex 228), ByShape.mark111, ByShape.mark228, ByShape.template165,
      [(EN.Certificate.SharedKeys.v45164,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
      (EN.Certificate.SharedKeys.v45659,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 111), (blockIndex 255), ByShape.mark111, ByShape.mark255, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45308,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45717,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 111), (blockIndex 256), ByShape.mark111, ByShape.mark256, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45328,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45723,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 111), (blockIndex 257), ByShape.mark111, ByShape.mark257, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45319,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45694,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 111), (blockIndex 259), ByShape.mark111, ByShape.mark259, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45346,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45725,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 111), (blockIndex 260), ByShape.mark111, ByShape.mark260, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45345,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45703,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 111), (blockIndex 263), ByShape.mark111, ByShape.mark263, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45339,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45711,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 114), (blockIndex 114), ByShape.mark114, ByShape.mark114, ByShape.template158,
       [(EN.Certificate.SharedKeys.v35216,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v44049,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove402)]⟩,
     ⟨(blockIndex 114), (blockIndex 121), ByShape.mark114, ByShape.mark121, ByShape.template159,
       [(EN.Certificate.SharedKeys.v38908,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v44310,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove409)]⟩,
     ⟨(blockIndex 114), (blockIndex 123), ByShape.mark114, ByShape.mark123, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39447,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44360,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 114), (blockIndex 124), ByShape.mark114, ByShape.mark124, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39477,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44368,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 114), (blockIndex 125), ByShape.mark114, ByShape.mark125, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39458,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44348,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 114), (blockIndex 126), ByShape.mark114, ByShape.mark126, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39485,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44381,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 114), (blockIndex 127), ByShape.mark114, ByShape.mark127, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39498,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44386,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 114), (blockIndex 128), ByShape.mark114, ByShape.mark128, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39492,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44375,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 114), (blockIndex 129), ByShape.mark114, ByShape.mark129, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39503,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44398,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 114), (blockIndex 130), ByShape.mark114, ByShape.mark130, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39507,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44390,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 114), (blockIndex 131), ByShape.mark114, ByShape.mark131, ByShape.template160,
       [(EN.Certificate.SharedKeys.v39512,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v44395,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 114), (blockIndex 164), ByShape.mark114, ByShape.mark164, ByShape.template161,
       [(EN.Certificate.SharedKeys.v44822,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v45170,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 114), (blockIndex 188), ByShape.mark114, ByShape.mark188, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44901,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45332,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 114), (blockIndex 189), ByShape.mark114, ByShape.mark189, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44915,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45325,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 114), (blockIndex 190), ByShape.mark114, ByShape.mark190, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44909,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45316,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 114), (blockIndex 192), ByShape.mark114, ByShape.mark192, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44921,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45342,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 114), (blockIndex 193), ByShape.mark114, ByShape.mark193, ByShape.template163,
       [(EN.Certificate.SharedKeys.v44920,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v45341,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 114), (blockIndex 220), ByShape.mark114, ByShape.mark220, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45136,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45669,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 114), (blockIndex 221), ByShape.mark114, ByShape.mark221, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45146,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45674,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 114), (blockIndex 222), ByShape.mark114, ByShape.mark222, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45138,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v45634,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 114), (blockIndex 223), ByShape.mark114, ByShape.mark223, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45161,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45678,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 114), (blockIndex 224), ByShape.mark114, ByShape.mark224, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45165,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v45681,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 114), (blockIndex 225), ByShape.mark114, ByShape.mark225, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45156,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v45643,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 114), (blockIndex 226), ByShape.mark114, ByShape.mark226, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45154,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45684,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 114), (blockIndex 227), ByShape.mark114, ByShape.mark227, ByShape.template165,
       [(EN.Certificate.SharedKeys.v45168,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v45654,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3424
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3456


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 114), (blockIndex 228), ByShape.mark114, ByShape.mark228, ByShape.template165,
      [(EN.Certificate.SharedKeys.v45170,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove309),
      (EN.Certificate.SharedKeys.v45661,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 114), (blockIndex 255), ByShape.mark114, ByShape.mark255, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45305,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45720,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 114), (blockIndex 256), ByShape.mark114, ByShape.mark256, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45325,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45724,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 114), (blockIndex 257), ByShape.mark114, ByShape.mark257, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45316,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45696,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 114), (blockIndex 259), ByShape.mark114, ByShape.mark259, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45342,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45726,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 114), (blockIndex 260), ByShape.mark114, ByShape.mark260, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45341,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45705,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 114), (blockIndex 263), ByShape.mark114, ByShape.mark263, ByShape.template168,
       [(EN.Certificate.SharedKeys.v45337,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v45712,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 123), (blockIndex 123), ByShape.mark123, ByShape.mark123, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40625,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v44612,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 123), (blockIndex 124), ByShape.mark123, ByShape.mark124, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40627,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v44613,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 123), (blockIndex 125), ByShape.mark123, ByShape.mark125, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40626,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v44600,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove418)]⟩,
     ⟨(blockIndex 123), (blockIndex 126), ByShape.mark123, ByShape.mark126, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40628,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v44614,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 123), (blockIndex 127), ByShape.mark123, ByShape.mark127, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40630,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v44615,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 123), (blockIndex 128), ByShape.mark123, ByShape.mark128, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40629,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v44604,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove419)]⟩,
     ⟨(blockIndex 123), (blockIndex 129), ByShape.mark123, ByShape.mark129, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40631,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v44619,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 123), (blockIndex 130), ByShape.mark123, ByShape.mark130, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40632,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v44617,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove418)]⟩,
     ⟨(blockIndex 123), (blockIndex 131), ByShape.mark123, ByShape.mark131, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40633,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v44618,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove418)]⟩,
     ⟨(blockIndex 123), (blockIndex 188), ByShape.mark123, ByShape.mark188, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45420,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v46213,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 123), (blockIndex 189), ByShape.mark123, ByShape.mark189, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45421,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v46214,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 123), (blockIndex 190), ByShape.mark123, ByShape.mark190, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45409,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v46201,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 123), (blockIndex 191), ByShape.mark123, ByShape.mark191, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45423,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v46220,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 123), (blockIndex 192), ByShape.mark123, ByShape.mark192, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45425,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v46221,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 123), (blockIndex 193), ByShape.mark123, ByShape.mark193, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45422,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v46215,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 123), (blockIndex 194), ByShape.mark123, ByShape.mark194, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45429,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v46224,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 123), (blockIndex 195), ByShape.mark123, ByShape.mark195, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45426,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v46217,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 123), (blockIndex 196), ByShape.mark123, ByShape.mark196, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45427,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v46218,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 123), (blockIndex 220), ByShape.mark123, ByShape.mark220, ByShape.template171,
       [(EN.Certificate.SharedKeys.v45440,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v46252,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 123), (blockIndex 221), ByShape.mark123, ByShape.mark221, ByShape.template171,
       [(EN.Certificate.SharedKeys.v45442,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v46253,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 123), (blockIndex 222), ByShape.mark123, ByShape.mark222, ByShape.template171,
       [(EN.Certificate.SharedKeys.v45432,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v46230,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 123), (blockIndex 223), ByShape.mark123, ByShape.mark223, ByShape.template171,
       [(EN.Certificate.SharedKeys.v45423,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v46220,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 123), (blockIndex 225), ByShape.mark123, ByShape.mark225, ByShape.template171,
       [(EN.Certificate.SharedKeys.v45412,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v46208,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 123), (blockIndex 226), ByShape.mark123, ByShape.mark226, ByShape.template171,
       [(EN.Certificate.SharedKeys.v45442,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v46253,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 123), (blockIndex 227), ByShape.mark123, ByShape.mark227, ByShape.template171,
       [(EN.Certificate.SharedKeys.v45441,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v46243,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove546)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3456
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3488


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 123), (blockIndex 228), ByShape.mark123, ByShape.mark228, ByShape.template171,
      [(EN.Certificate.SharedKeys.v45443,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove311),
      (EN.Certificate.SharedKeys.v46248,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 123), (blockIndex 237), ByShape.mark123, ByShape.mark237, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46379,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v46499,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 123), (blockIndex 238), ByShape.mark123, ByShape.mark238, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46380,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v46500,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 123), (blockIndex 239), ByShape.mark123, ByShape.mark239, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46366,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v46457,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 123), (blockIndex 240), ByShape.mark123, ByShape.mark240, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46383,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v46501,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 123), (blockIndex 241), ByShape.mark123, ByShape.mark241, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46385,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v46502,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 123), (blockIndex 242), ByShape.mark123, ByShape.mark242, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46386,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v46503,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 123), (blockIndex 243), ByShape.mark123, ByShape.mark243, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46376,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v46476,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 123), (blockIndex 244), ByShape.mark123, ByShape.mark244, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46381,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v46485,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 123), (blockIndex 245), ByShape.mark123, ByShape.mark245, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46382,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v46493,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 123), (blockIndex 246), ByShape.mark123, ByShape.mark246, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46388,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v46504,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 123), (blockIndex 247), ByShape.mark123, ByShape.mark247, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46392,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v46506,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 123), (blockIndex 248), ByShape.mark123, ByShape.mark248, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46383,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v46501,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 123), (blockIndex 249), ByShape.mark123, ByShape.mark249, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46390,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v46505,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 123), (blockIndex 250), ByShape.mark123, ByShape.mark250, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46368,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v46460,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 123), (blockIndex 252), ByShape.mark123, ByShape.mark252, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46384,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v46488,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 123), (blockIndex 253), ByShape.mark123, ByShape.mark253, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46374,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v46479,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 123), (blockIndex 254), ByShape.mark123, ByShape.mark254, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46391,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v46496,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 123), (blockIndex 255), ByShape.mark123, ByShape.mark255, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46435,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46558,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 123), (blockIndex 256), ByShape.mark123, ByShape.mark256, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46436,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46559,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 123), (blockIndex 257), ByShape.mark123, ByShape.mark257, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46400,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46515,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 123), (blockIndex 258), ByShape.mark123, ByShape.mark258, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46437,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46560,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 123), (blockIndex 259), ByShape.mark123, ByShape.mark259, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46438,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46561,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 123), (blockIndex 260), ByShape.mark123, ByShape.mark260, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46403,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v46518,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 123), (blockIndex 261), ByShape.mark123, ByShape.mark261, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46441,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46564,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 123), (blockIndex 262), ByShape.mark123, ByShape.mark262, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46412,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46535,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 123), (blockIndex 263), ByShape.mark123, ByShape.mark263, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46415,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v46538,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 123), (blockIndex 264), ByShape.mark123, ByShape.mark264, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46422,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46545,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 124), (blockIndex 124), ByShape.mark124, ByShape.mark124, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40645,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v44620,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 124), (blockIndex 125), ByShape.mark124, ByShape.mark125, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40636,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v44601,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove418)]⟩,
     ⟨(blockIndex 124), (blockIndex 127), ByShape.mark124, ByShape.mark127, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40646,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v44621,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 124), (blockIndex 128), ByShape.mark124, ByShape.mark128, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40639,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v44605,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove419)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3488
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3520


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 124), (blockIndex 129), ByShape.mark124, ByShape.mark129, ByShape.template169,
      [(EN.Certificate.SharedKeys.v40647,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove194),
      (EN.Certificate.SharedKeys.v44625,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 124), (blockIndex 130), ByShape.mark124, ByShape.mark130, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40648,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v44623,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove418)]⟩,
     ⟨(blockIndex 124), (blockIndex 131), ByShape.mark124, ByShape.mark131, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40649,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v44624,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove418)]⟩,
     ⟨(blockIndex 124), (blockIndex 188), ByShape.mark124, ByShape.mark188, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45421,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v46214,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 124), (blockIndex 190), ByShape.mark124, ByShape.mark190, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45410,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v46202,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 124), (blockIndex 192), ByShape.mark124, ByShape.mark192, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45429,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v46224,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 124), (blockIndex 193), ByShape.mark124, ByShape.mark193, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45428,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v46222,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 124), (blockIndex 194), ByShape.mark124, ByShape.mark194, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45425,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v46221,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 124), (blockIndex 195), ByShape.mark124, ByShape.mark195, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45424,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v46219,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 124), (blockIndex 196), ByShape.mark124, ByShape.mark196, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45430,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v46223,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 124), (blockIndex 221), ByShape.mark124, ByShape.mark221, ByShape.template171,
       [(EN.Certificate.SharedKeys.v45450,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v46254,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 124), (blockIndex 222), ByShape.mark124, ByShape.mark222, ByShape.template171,
       [(EN.Certificate.SharedKeys.v45434,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v46231,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 124), (blockIndex 225), ByShape.mark124, ByShape.mark225, ByShape.template171,
       [(EN.Certificate.SharedKeys.v45414,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v46209,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 124), (blockIndex 226), ByShape.mark124, ByShape.mark226, ByShape.template171,
       [(EN.Certificate.SharedKeys.v45452,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v46255,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 124), (blockIndex 227), ByShape.mark124, ByShape.mark227, ByShape.template171,
       [(EN.Certificate.SharedKeys.v45448,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v46244,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 124), (blockIndex 228), ByShape.mark124, ByShape.mark228, ByShape.template171,
       [(EN.Certificate.SharedKeys.v45451,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v46249,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 124), (blockIndex 237), ByShape.mark124, ByShape.mark237, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46380,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v46500,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 124), (blockIndex 239), ByShape.mark124, ByShape.mark239, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46367,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v46458,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 124), (blockIndex 240), ByShape.mark124, ByShape.mark240, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46390,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v46505,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 124), (blockIndex 241), ByShape.mark124, ByShape.mark241, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46392,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v46506,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 124), (blockIndex 243), ByShape.mark124, ByShape.mark243, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46377,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v46477,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 124), (blockIndex 244), ByShape.mark124, ByShape.mark244, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46382,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v46486,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 124), (blockIndex 245), ByShape.mark124, ByShape.mark245, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46389,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v46494,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 124), (blockIndex 247), ByShape.mark124, ByShape.mark247, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46393,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v46507,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 124), (blockIndex 248), ByShape.mark124, ByShape.mark248, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46385,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v46502,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 124), (blockIndex 250), ByShape.mark124, ByShape.mark250, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46369,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v46461,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 124), (blockIndex 252), ByShape.mark124, ByShape.mark252, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46385,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v46489,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 124), (blockIndex 253), ByShape.mark124, ByShape.mark253, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46378,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v46480,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 124), (blockIndex 254), ByShape.mark124, ByShape.mark254, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46392,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v46497,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 124), (blockIndex 255), ByShape.mark124, ByShape.mark255, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46436,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46559,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 124), (blockIndex 256), ByShape.mark124, ByShape.mark256, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46442,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46565,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 124), (blockIndex 257), ByShape.mark124, ByShape.mark257, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46401,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46516,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3520
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3552


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 124), (blockIndex 258), ByShape.mark124, ByShape.mark258, ByShape.template174,
      [(EN.Certificate.SharedKeys.v46438,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove327),
      (EN.Certificate.SharedKeys.v46561,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 124), (blockIndex 259), ByShape.mark124, ByShape.mark259, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46443,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46566,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 124), (blockIndex 260), ByShape.mark124, ByShape.mark260, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46404,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v46519,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 124), (blockIndex 261), ByShape.mark124, ByShape.mark261, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46446,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46569,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 124), (blockIndex 262), ByShape.mark124, ByShape.mark262, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46413,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46536,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 124), (blockIndex 263), ByShape.mark124, ByShape.mark263, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46416,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v46539,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 124), (blockIndex 264), ByShape.mark124, ByShape.mark264, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46423,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46546,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 125), (blockIndex 125), ByShape.mark125, ByShape.mark125, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40635,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v44599,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 125), (blockIndex 128), ByShape.mark125, ByShape.mark128, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40638,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v44603,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 125), (blockIndex 129), ByShape.mark125, ByShape.mark129, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40640,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v44611,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 125), (blockIndex 130), ByShape.mark125, ByShape.mark130, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40642,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v44609,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 125), (blockIndex 131), ByShape.mark125, ByShape.mark131, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40644,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v44610,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 125), (blockIndex 190), ByShape.mark125, ByShape.mark190, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45408,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v46200,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 125), (blockIndex 192), ByShape.mark125, ByShape.mark192, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45418,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v46212,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 125), (blockIndex 193), ByShape.mark125, ByShape.mark193, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45417,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v46210,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 125), (blockIndex 195), ByShape.mark125, ByShape.mark195, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45413,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v46207,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 125), (blockIndex 196), ByShape.mark125, ByShape.mark196, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45419,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v46211,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 125), (blockIndex 221), ByShape.mark125, ByShape.mark221, ByShape.template171,
       [(EN.Certificate.SharedKeys.v45445,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v46246,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 125), (blockIndex 222), ByShape.mark125, ByShape.mark222, ByShape.template171,
       [(EN.Certificate.SharedKeys.v45433,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v46229,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove546)]⟩,
     ⟨(blockIndex 125), (blockIndex 227), ByShape.mark125, ByShape.mark227, ByShape.template171,
       [(EN.Certificate.SharedKeys.v45446,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v46242,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 125), (blockIndex 228), ByShape.mark125, ByShape.mark228, ByShape.template171,
       [(EN.Certificate.SharedKeys.v45447,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v46245,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 125), (blockIndex 237), ByShape.mark125, ByShape.mark237, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46373,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v46482,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove551)]⟩,
     ⟨(blockIndex 125), (blockIndex 239), ByShape.mark125, ByShape.mark239, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46365,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v46456,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 125), (blockIndex 243), ByShape.mark125, ByShape.mark243, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46375,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v46475,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 125), (blockIndex 244), ByShape.mark125, ByShape.mark244, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46376,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v46481,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove551)]⟩,
     ⟨(blockIndex 125), (blockIndex 245), ByShape.mark125, ByShape.mark245, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46377,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v46478,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove551)]⟩,
     ⟨(blockIndex 125), (blockIndex 248), ByShape.mark125, ByShape.mark248, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46384,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v46498,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 125), (blockIndex 250), ByShape.mark125, ByShape.mark250, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46368,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v46459,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 125), (blockIndex 252), ByShape.mark125, ByShape.mark252, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46383,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v46487,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 125), (blockIndex 254), ByShape.mark125, ByShape.mark254, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46390,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v46495,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 125), (blockIndex 255), ByShape.mark125, ByShape.mark255, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46427,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46550,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 125), (blockIndex 256), ByShape.mark125, ByShape.mark256, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46428,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46551,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3552
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3584


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 125), (blockIndex 257), ByShape.mark125, ByShape.mark257, ByShape.template174,
      [(EN.Certificate.SharedKeys.v46399,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
      (EN.Certificate.SharedKeys.v46514,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 125), (blockIndex 258), ByShape.mark125, ByShape.mark258, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46430,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46553,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 125), (blockIndex 259), ByShape.mark125, ByShape.mark259, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46431,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46554,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 125), (blockIndex 260), ByShape.mark125, ByShape.mark260, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46402,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v46517,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 125), (blockIndex 261), ByShape.mark125, ByShape.mark261, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46434,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46557,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 125), (blockIndex 262), ByShape.mark125, ByShape.mark262, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46411,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46534,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 125), (blockIndex 263), ByShape.mark125, ByShape.mark263, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46414,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v46537,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 125), (blockIndex 264), ByShape.mark125, ByShape.mark264, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46421,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46544,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 129), (blockIndex 129), ByShape.mark129, ByShape.mark129, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40650,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v44634,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 129), (blockIndex 130), ByShape.mark129, ByShape.mark130, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40651,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v44633,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove418)]⟩,
     ⟨(blockIndex 129), (blockIndex 192), ByShape.mark129, ByShape.mark192, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45452,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v46255,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 129), (blockIndex 193), ByShape.mark129, ByShape.mark193, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45438,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v46234,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 129), (blockIndex 196), ByShape.mark129, ByShape.mark196, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45453,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v46251,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 129), (blockIndex 237), ByShape.mark129, ByShape.mark237, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46386,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v46503,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 129), (blockIndex 239), ByShape.mark129, ByShape.mark239, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46371,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v46464,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 129), (blockIndex 244), ByShape.mark129, ByShape.mark244, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46387,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v46491,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 129), (blockIndex 255), ByShape.mark129, ByShape.mark255, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46441,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46564,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 129), (blockIndex 256), ByShape.mark129, ByShape.mark256, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46446,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46569,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 129), (blockIndex 257), ByShape.mark129, ByShape.mark257, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46407,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46522,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 129), (blockIndex 261), ByShape.mark129, ByShape.mark261, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46450,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46573,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 129), (blockIndex 262), ByShape.mark129, ByShape.mark262, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46419,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46542,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 129), (blockIndex 264), ByShape.mark129, ByShape.mark264, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46425,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46548,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 130), (blockIndex 130), ByShape.mark130, ByShape.mark130, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40653,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v44631,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 130), (blockIndex 131), ByShape.mark130, ByShape.mark131, ByShape.template169,
       [(EN.Certificate.SharedKeys.v40655,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v44632,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 130), (blockIndex 193), ByShape.mark130, ByShape.mark193, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45437,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v46232,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 130), (blockIndex 196), ByShape.mark130, ByShape.mark196, ByShape.template170,
       [(EN.Certificate.SharedKeys.v45439,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v46233,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 130), (blockIndex 228), ByShape.mark130, ByShape.mark228, ByShape.template171,
       [(EN.Certificate.SharedKeys.v45455,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v46250,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 130), (blockIndex 239), ByShape.mark130, ByShape.mark239, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46370,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v46462,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove550)]⟩,
     ⟨(blockIndex 130), (blockIndex 244), ByShape.mark130, ByShape.mark244, ByShape.template172,
       [(EN.Certificate.SharedKeys.v46371,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v46463,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove551)]⟩,
     ⟨(blockIndex 130), (blockIndex 252), ByShape.mark130, ByShape.mark252, ByShape.template173,
       [(EN.Certificate.SharedKeys.v46386,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v46490,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 130), (blockIndex 255), ByShape.mark130, ByShape.mark255, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46439,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46562,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 130), (blockIndex 256), ByShape.mark130, ByShape.mark256, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46444,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46567,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3584
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives3616


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 130), (blockIndex 257), ByShape.mark130, ByShape.mark257, ByShape.template174,
      [(EN.Certificate.SharedKeys.v46405,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
      (EN.Certificate.SharedKeys.v46520,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 130), (blockIndex 258), ByShape.mark130, ByShape.mark258, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46440,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v46563,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 130), (blockIndex 259), ByShape.mark130, ByShape.mark259, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46445,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v46568,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 130), (blockIndex 260), ByShape.mark130, ByShape.mark260, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46406,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v46521,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 130), (blockIndex 261), ByShape.mark130, ByShape.mark261, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46449,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46572,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 130), (blockIndex 262), ByShape.mark130, ByShape.mark262, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46417,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46540,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 130), (blockIndex 263), ByShape.mark130, ByShape.mark263, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46418,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v46541,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 130), (blockIndex 264), ByShape.mark130, ByShape.mark264, ByShape.template174,
       [(EN.Certificate.SharedKeys.v46424,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v46547,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 255), (blockIndex 255), ByShape.mark255, ByShape.mark255, ByShape.template175,
       [(EN.Certificate.SharedKeys.v47318,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v47333,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 255), (blockIndex 256), ByShape.mark255, ByShape.mark256, ByShape.template175,
       [(EN.Certificate.SharedKeys.v47319,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v47334,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 255), (blockIndex 257), ByShape.mark255, ByShape.mark257, ByShape.template175,
       [(EN.Certificate.SharedKeys.v47315,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v47330,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 255), (blockIndex 258), ByShape.mark255, ByShape.mark258, ByShape.template175,
       [(EN.Certificate.SharedKeys.v47320,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v47335,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 255), (blockIndex 260), ByShape.mark255, ByShape.mark260, ByShape.template175,
       [(EN.Certificate.SharedKeys.v47316,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v47331,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 255), (blockIndex 262), ByShape.mark255, ByShape.mark262, ByShape.template175,
       [(EN.Certificate.SharedKeys.v47317,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v47332,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove565)]⟩,
     ⟨(blockIndex 257), (blockIndex 257), ByShape.mark257, ByShape.mark257, ByShape.template175,
       [(EN.Certificate.SharedKeys.v47312,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v47327,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 257), (blockIndex 260), ByShape.mark257, ByShape.mark260, ByShape.template175,
       [(EN.Certificate.SharedKeys.v47313,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v47328,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 257), (blockIndex 263), ByShape.mark257, ByShape.mark263, ByShape.template175,
       [(EN.Certificate.SharedKeys.v47314,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v47329,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove562)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives3616
end
end
end
