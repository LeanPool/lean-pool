/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock343.B0000.FirstHalf

public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block343
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block343.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block343.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock343MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P067

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
section
section
section
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1280


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 85), ByShape.mark13, ByShape.mark85, ByShape.template72, [
      (EN.Certificate.SharedKeys.v18966,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
      (EN.Certificate.SharedKeys.v27762,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove368)]⟩,
     ⟨(blockIndex 13), (blockIndex 86), ByShape.mark13, ByShape.mark86, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18971,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27774,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove368)]⟩,
     ⟨(blockIndex 13), (blockIndex 87), ByShape.mark13, ByShape.mark87, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18979,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27767,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove369)]⟩,
     ⟨(blockIndex 13), (blockIndex 88), ByShape.mark13, ByShape.mark88, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18982,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27773,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove369)]⟩,
     ⟨(blockIndex 13), (blockIndex 89), ByShape.mark13, ByShape.mark89, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18979,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v27759,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove369)]⟩,
     ⟨(blockIndex 13), (blockIndex 90), ByShape.mark13, ByShape.mark90, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18983,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27776,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove369)]⟩,
     ⟨(blockIndex 13), (blockIndex 91), ByShape.mark13, ByShape.mark91, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18983,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v27775,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove369)]⟩,
     ⟨(blockIndex 13), (blockIndex 92), ByShape.mark13, ByShape.mark92, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19104,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27828,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 13), (blockIndex 93), ByShape.mark13, ByShape.mark93, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19119,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27843,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 13), (blockIndex 94), ByShape.mark13, ByShape.mark94, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19112,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27819,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 13), (blockIndex 95), ByShape.mark13, ByShape.mark95, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19134,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27854,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 13), (blockIndex 96), ByShape.mark13, ByShape.mark96, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19137,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27858,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 13), (blockIndex 97), ByShape.mark13, ByShape.mark97, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19130,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27849,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 13), (blockIndex 98), ByShape.mark13, ByShape.mark98, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19139,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27861,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 13), (blockIndex 99), ByShape.mark13, ByShape.mark99, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19138,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27859,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 13), (blockIndex 100), ByShape.mark13, ByShape.mark100, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22149,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28440,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 13), (blockIndex 101), ByShape.mark13, ByShape.mark101, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22156,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28448,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 13), (blockIndex 102), ByShape.mark13, ByShape.mark102, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22167,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28473,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 13), (blockIndex 103), ByShape.mark13, ByShape.mark103, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22171,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28475,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 13), (blockIndex 104), ByShape.mark13, ByShape.mark104, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22172,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28476,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 13), (blockIndex 105), ByShape.mark13, ByShape.mark105, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22173,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28461,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 13), (blockIndex 106), ByShape.mark13, ByShape.mark106, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22174,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28466,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 13), (blockIndex 107), ByShape.mark13, ByShape.mark107, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22331,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28495,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 13), (blockIndex 108), ByShape.mark13, ByShape.mark108, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22338,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28503,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 13), (blockIndex 109), ByShape.mark13, ByShape.mark109, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22331,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v28486,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 13), (blockIndex 110), ByShape.mark13, ByShape.mark110, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22347,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28528,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 13), (blockIndex 111), ByShape.mark13, ByShape.mark111, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22350,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28530,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 13), (blockIndex 112), ByShape.mark13, ByShape.mark112, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22351,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28531,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 13), (blockIndex 113), ByShape.mark13, ByShape.mark113, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22351,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v28516,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 13), (blockIndex 114), ByShape.mark13, ByShape.mark114, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22352,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28521,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 13), (blockIndex 115), ByShape.mark13, ByShape.mark115, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22889,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29090,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 13), (blockIndex 116), ByShape.mark13, ByShape.mark116, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22895,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29099,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1280
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1312


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 117), ByShape.mark13, ByShape.mark117, ByShape.template76, [
      (EN.Certificate.SharedKeys.v22905,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
      (EN.Certificate.SharedKeys.v29132,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 13), (blockIndex 118), ByShape.mark13, ByShape.mark118, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22909,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29134,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 13), (blockIndex 119), ByShape.mark13, ByShape.mark119, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22905,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v29114,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 13), (blockIndex 120), ByShape.mark13, ByShape.mark120, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22911,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29135,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 13), (blockIndex 121), ByShape.mark13, ByShape.mark121, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22910,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29120,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 13), (blockIndex 122), ByShape.mark13, ByShape.mark122, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22911,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v29125,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 13), (blockIndex 123), ByShape.mark13, ByShape.mark123, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22970,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29156,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 13), (blockIndex 124), ByShape.mark13, ByShape.mark124, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22978,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29165,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 13), (blockIndex 125), ByShape.mark13, ByShape.mark125, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22961,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29146,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 13), (blockIndex 126), ByShape.mark13, ByShape.mark126, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22996,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29198,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 13), (blockIndex 127), ByShape.mark13, ByShape.mark127, ByShape.template77, [
       (EN.Certificate.SharedKeys.v23000,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29200,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 13), (blockIndex 128), ByShape.mark13, ByShape.mark128, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22991,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29180,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 13), (blockIndex 129), ByShape.mark13, ByShape.mark129, ByShape.template77, [
       (EN.Certificate.SharedKeys.v23003,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29201,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 13), (blockIndex 130), ByShape.mark13, ByShape.mark130, ByShape.template77, [
       (EN.Certificate.SharedKeys.v23001,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29186,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 13), (blockIndex 131), ByShape.mark13, ByShape.mark131, ByShape.template77, [
       (EN.Certificate.SharedKeys.v23002,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29191,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 13), (blockIndex 133), ByShape.mark13, ByShape.mark133, ByShape.template79, [
       (EN.Certificate.SharedKeys.v17981,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v27460,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove421)]⟩,
     ⟨(blockIndex 13), (blockIndex 143), ByShape.mark13, ByShape.mark143, ByShape.template80, [
       (EN.Certificate.SharedKeys.v18227,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v27539,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 13), (blockIndex 144), ByShape.mark13, ByShape.mark144, ByShape.template80, [
       (EN.Certificate.SharedKeys.v18220,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v27526,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 13), (blockIndex 145), ByShape.mark13, ByShape.mark145, ByShape.template80, [
       (EN.Certificate.SharedKeys.v18233,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v27518,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 13), (blockIndex 146), ByShape.mark13, ByShape.mark146, ByShape.template80, [
       (EN.Certificate.SharedKeys.v18244,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v27544,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 13), (blockIndex 147), ByShape.mark13, ByShape.mark147, ByShape.template80, [
       (EN.Certificate.SharedKeys.v18242,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v27554,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 13), (blockIndex 148), ByShape.mark13, ByShape.mark148, ByShape.template80, [
       (EN.Certificate.SharedKeys.v18245,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v27548,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 13), (blockIndex 149), ByShape.mark13, ByShape.mark149, ByShape.template80, [
       (EN.Certificate.SharedKeys.v18243,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v27551,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 13), (blockIndex 150), ByShape.mark13, ByShape.mark150, ByShape.template81, [
       (EN.Certificate.SharedKeys.v22157,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v28449,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 13), (blockIndex 151), ByShape.mark13, ByShape.mark151, ByShape.template81, [
       (EN.Certificate.SharedKeys.v22150,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v28441,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 13), (blockIndex 152), ByShape.mark13, ByShape.mark152, ByShape.template81, [
       (EN.Certificate.SharedKeys.v22168,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v28474,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 13), (blockIndex 153), ByShape.mark13, ByShape.mark153, ByShape.template81, [
       (EN.Certificate.SharedKeys.v22175,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v28477,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 13), (blockIndex 154), ByShape.mark13, ByShape.mark154, ByShape.template81, [
       (EN.Certificate.SharedKeys.v22176,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v28462,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 13), (blockIndex 155), ByShape.mark13, ByShape.mark155, ByShape.template81, [
       (EN.Certificate.SharedKeys.v22172,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v28476,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 13), (blockIndex 156), ByShape.mark13, ByShape.mark156, ByShape.template81, [
       (EN.Certificate.SharedKeys.v22177,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v28467,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 13), (blockIndex 157), ByShape.mark13, ByShape.mark157, ByShape.template82, [
       (EN.Certificate.SharedKeys.v22339,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v28504,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 13), (blockIndex 158), ByShape.mark13, ByShape.mark158, ByShape.template82, [
       (EN.Certificate.SharedKeys.v22332,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v28496,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove426)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1312
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1344


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 159), ByShape.mark13, ByShape.mark159, ByShape.template82, [
      (EN.Certificate.SharedKeys.v22333,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove202),
      (EN.Certificate.SharedKeys.v28487,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 13), (blockIndex 160), ByShape.mark13, ByShape.mark160, ByShape.template82, [
       (EN.Certificate.SharedKeys.v22348,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v28529,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 13), (blockIndex 161), ByShape.mark13, ByShape.mark161, ByShape.template82, [
       (EN.Certificate.SharedKeys.v22353,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v28532,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 13), (blockIndex 162), ByShape.mark13, ByShape.mark162, ByShape.template82, [
       (EN.Certificate.SharedKeys.v22354,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v28517,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 13), (blockIndex 163), ByShape.mark13, ByShape.mark163, ByShape.template82, [
       (EN.Certificate.SharedKeys.v22351,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v28531,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 13), (blockIndex 164), ByShape.mark13, ByShape.mark164, ByShape.template82, [
       (EN.Certificate.SharedKeys.v22355,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v28522,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 13), (blockIndex 165), ByShape.mark13, ByShape.mark165, ByShape.template83, [
       (EN.Certificate.SharedKeys.v18972,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v27777,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 13), (blockIndex 166), ByShape.mark13, ByShape.mark166, ByShape.template83, [
       (EN.Certificate.SharedKeys.v18967,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v27765,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 13), (blockIndex 167), ByShape.mark13, ByShape.mark167, ByShape.template83, [
       (EN.Certificate.SharedKeys.v18980,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v27771,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove442)]⟩,
     ⟨(blockIndex 13), (blockIndex 168), ByShape.mark13, ByShape.mark168, ByShape.template83, [
       (EN.Certificate.SharedKeys.v18984,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v27780,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove442)]⟩,
     ⟨(blockIndex 13), (blockIndex 169), ByShape.mark13, ByShape.mark169, ByShape.template83, [
       (EN.Certificate.SharedKeys.v18983,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v27776,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove442)]⟩,
     ⟨(blockIndex 13), (blockIndex 170), ByShape.mark13, ByShape.mark170, ByShape.template83, [
       (EN.Certificate.SharedKeys.v18981,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v27764,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove442)]⟩,
     ⟨(blockIndex 13), (blockIndex 171), ByShape.mark13, ByShape.mark171, ByShape.template83, [
       (EN.Certificate.SharedKeys.v18985,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v27779,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove442)]⟩,
     ⟨(blockIndex 13), (blockIndex 172), ByShape.mark13, ByShape.mark172, ByShape.template84, [
       (EN.Certificate.SharedKeys.v19121,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v27846,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove443)]⟩,
     ⟨(blockIndex 13), (blockIndex 173), ByShape.mark13, ByShape.mark173, ByShape.template84, [
       (EN.Certificate.SharedKeys.v19106,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v27831,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove443)]⟩,
     ⟨(blockIndex 13), (blockIndex 174), ByShape.mark13, ByShape.mark174, ByShape.template84, [
       (EN.Certificate.SharedKeys.v19114,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v27822,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove443)]⟩,
     ⟨(blockIndex 13), (blockIndex 175), ByShape.mark13, ByShape.mark175, ByShape.template84, [
       (EN.Certificate.SharedKeys.v19136,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v27857,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove443)]⟩,
     ⟨(blockIndex 13), (blockIndex 176), ByShape.mark13, ByShape.mark176, ByShape.template84, [
       (EN.Certificate.SharedKeys.v19142,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v27867,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove443)]⟩,
     ⟨(blockIndex 13), (blockIndex 177), ByShape.mark13, ByShape.mark177, ByShape.template84, [
       (EN.Certificate.SharedKeys.v19139,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v27861,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove443)]⟩,
     ⟨(blockIndex 13), (blockIndex 178), ByShape.mark13, ByShape.mark178, ByShape.template84, [
       (EN.Certificate.SharedKeys.v19132,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v27852,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove443)]⟩,
     ⟨(blockIndex 13), (blockIndex 179), ByShape.mark13, ByShape.mark179, ByShape.template84, [
       (EN.Certificate.SharedKeys.v19141,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v27864,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove443)]⟩,
     ⟨(blockIndex 13), (blockIndex 180), ByShape.mark13, ByShape.mark180, ByShape.template85, [
       (EN.Certificate.SharedKeys.v22897,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v29100,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove452)]⟩,
     ⟨(blockIndex 13), (blockIndex 181), ByShape.mark13, ByShape.mark181, ByShape.template85, [
       (EN.Certificate.SharedKeys.v22891,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v29091,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove452)]⟩,
     ⟨(blockIndex 13), (blockIndex 182), ByShape.mark13, ByShape.mark182, ByShape.template85, [
       (EN.Certificate.SharedKeys.v22907,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v29133,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove452)]⟩,
     ⟨(blockIndex 13), (blockIndex 183), ByShape.mark13, ByShape.mark183, ByShape.template85, [
       (EN.Certificate.SharedKeys.v22914,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v29136,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove452)]⟩,
     ⟨(blockIndex 13), (blockIndex 184), ByShape.mark13, ByShape.mark184, ByShape.template85, [
       (EN.Certificate.SharedKeys.v22913,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v29121,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove452)]⟩,
     ⟨(blockIndex 13), (blockIndex 185), ByShape.mark13, ByShape.mark185, ByShape.template85, [
       (EN.Certificate.SharedKeys.v22911,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v29135,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove452)]⟩,
     ⟨(blockIndex 13), (blockIndex 186), ByShape.mark13, ByShape.mark186, ByShape.template85, [
       (EN.Certificate.SharedKeys.v22908,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v29115,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove452)]⟩,
     ⟨(blockIndex 13), (blockIndex 187), ByShape.mark13, ByShape.mark187, ByShape.template85, [
       (EN.Certificate.SharedKeys.v22915,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v29126,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove452)]⟩,
     ⟨(blockIndex 13), (blockIndex 188), ByShape.mark13, ByShape.mark188, ByShape.template86, [
       (EN.Certificate.SharedKeys.v22981,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v29166,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 13), (blockIndex 189), ByShape.mark13, ByShape.mark189, ByShape.template86, [
       (EN.Certificate.SharedKeys.v22973,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v29157,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 13), (blockIndex 190), ByShape.mark13, ByShape.mark190, ByShape.template86, [
       (EN.Certificate.SharedKeys.v22964,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v29147,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove453)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1344
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1376


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 191), ByShape.mark13, ByShape.mark191, ByShape.template86, [
      (EN.Certificate.SharedKeys.v22999,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove225),
      (EN.Certificate.SharedKeys.v29199,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 13), (blockIndex 192), ByShape.mark13, ByShape.mark192, ByShape.template86, [
       (EN.Certificate.SharedKeys.v23009,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v29202,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 13), (blockIndex 193), ByShape.mark13, ByShape.mark193, ByShape.template86, [
       (EN.Certificate.SharedKeys.v23006,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v29187,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 13), (blockIndex 194), ByShape.mark13, ByShape.mark194, ByShape.template86, [
       (EN.Certificate.SharedKeys.v23003,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v29201,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 13), (blockIndex 195), ByShape.mark13, ByShape.mark195, ByShape.template86, [
       (EN.Certificate.SharedKeys.v22994,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v29181,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 13), (blockIndex 196), ByShape.mark13, ByShape.mark196, ByShape.template86, [
       (EN.Certificate.SharedKeys.v23008,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v29192,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 13), (blockIndex 197), ByShape.mark13, ByShape.mark197, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24631,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v29667,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 13), (blockIndex 198), ByShape.mark13, ByShape.mark198, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24628,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v29668,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove478)]⟩,
     ⟨(blockIndex 13), (blockIndex 199), ByShape.mark13, ByShape.mark199, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24640,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v29674,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 13), (blockIndex 200), ByShape.mark13, ByShape.mark200, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24635,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v29675,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 13), (blockIndex 201), ByShape.mark13, ByShape.mark201, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24637,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v29676,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 13), (blockIndex 202), ByShape.mark13, ByShape.mark202, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24638,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v29667,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 13), (blockIndex 203), ByShape.mark13, ByShape.mark203, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24636,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v29668,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove480)]⟩,
     ⟨(blockIndex 13), (blockIndex 204), ByShape.mark13, ByShape.mark204, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25674,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29689,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 13), (blockIndex 205), ByShape.mark13, ByShape.mark205, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25673,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v29690,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 13), (blockIndex 206), ByShape.mark13, ByShape.mark206, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25680,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v29681,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 13), (blockIndex 207), ByShape.mark13, ByShape.mark207, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25693,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v29696,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 13), (blockIndex 208), ByShape.mark13, ByShape.mark208, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25691,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v29697,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 13), (blockIndex 209), ByShape.mark13, ByShape.mark209, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25692,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29698,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 13), (blockIndex 210), ByShape.mark13, ByShape.mark210, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25688,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29689,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 13), (blockIndex 211), ByShape.mark13, ByShape.mark211, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25687,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v29690,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove484)]⟩,
     ⟨(blockIndex 13), (blockIndex 212), ByShape.mark13, ByShape.mark212, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26066,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29737,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 13), (blockIndex 213), ByShape.mark13, ByShape.mark213, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26074,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29742,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 13), (blockIndex 214), ByShape.mark13, ByShape.mark214, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26092,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29749,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 13), (blockIndex 215), ByShape.mark13, ByShape.mark215, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26096,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29751,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 13), (blockIndex 216), ByShape.mark13, ByShape.mark216, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26087,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29707,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 13), (blockIndex 217), ByShape.mark13, ByShape.mark217, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26099,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29752,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 13), (blockIndex 218), ByShape.mark13, ByShape.mark218, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26097,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29716,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 13), (blockIndex 219), ByShape.mark13, ByShape.mark219, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26098,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29724,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 13), (blockIndex 220), ByShape.mark13, ByShape.mark220, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26176,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29803,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 13), (blockIndex 221), ByShape.mark13, ByShape.mark221, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26184,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29808,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 13), (blockIndex 222), ByShape.mark13, ByShape.mark222, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26167,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29763,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1376
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1408


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 223), ByShape.mark13, ByShape.mark223, ByShape.template90, [
      (EN.Certificate.SharedKeys.v26202,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
      (EN.Certificate.SharedKeys.v29815,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 13), (blockIndex 224), ByShape.mark13, ByShape.mark224, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26206,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29817,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 13), (blockIndex 225), ByShape.mark13, ByShape.mark225, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26197,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29773,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 13), (blockIndex 226), ByShape.mark13, ByShape.mark226, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26209,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29818,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 13), (blockIndex 227), ByShape.mark13, ByShape.mark227, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26207,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29782,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 13), (blockIndex 228), ByShape.mark13, ByShape.mark228, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26208,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29790,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 13), (blockIndex 229), ByShape.mark13, ByShape.mark229, ByShape.template91, [
       (EN.Certificate.SharedKeys.v26077,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v29743,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove510)]⟩,
     ⟨(blockIndex 13), (blockIndex 230), ByShape.mark13, ByShape.mark230, ByShape.template91, [
       (EN.Certificate.SharedKeys.v26069,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v29738,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove510)]⟩,
     ⟨(blockIndex 13), (blockIndex 231), ByShape.mark13, ByShape.mark231, ByShape.template91, [
       (EN.Certificate.SharedKeys.v26095,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v29750,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove510)]⟩,
     ⟨(blockIndex 13), (blockIndex 232), ByShape.mark13, ByShape.mark232, ByShape.template91, [
       (EN.Certificate.SharedKeys.v26105,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v29753,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove510)]⟩,
     ⟨(blockIndex 13), (blockIndex 233), ByShape.mark13, ByShape.mark233, ByShape.template91, [
       (EN.Certificate.SharedKeys.v26099,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v29752,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove510)]⟩,
     ⟨(blockIndex 13), (blockIndex 234), ByShape.mark13, ByShape.mark234, ByShape.template91, [
       (EN.Certificate.SharedKeys.v26090,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v29708,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove510)]⟩,
     ⟨(blockIndex 13), (blockIndex 235), ByShape.mark13, ByShape.mark235, ByShape.template91, [
       (EN.Certificate.SharedKeys.v26104,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v29725,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove510)]⟩,
     ⟨(blockIndex 13), (blockIndex 236), ByShape.mark13, ByShape.mark236, ByShape.template91, [
       (EN.Certificate.SharedKeys.v26102,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v29717,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove510)]⟩,
     ⟨(blockIndex 13), (blockIndex 237), ByShape.mark13, ByShape.mark237, ByShape.template92, [
       (EN.Certificate.SharedKeys.v26187,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v29809,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove511)]⟩,
     ⟨(blockIndex 13), (blockIndex 238), ByShape.mark13, ByShape.mark238, ByShape.template92, [
       (EN.Certificate.SharedKeys.v26179,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v29804,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove511)]⟩,
     ⟨(blockIndex 13), (blockIndex 239), ByShape.mark13, ByShape.mark239, ByShape.template92, [
       (EN.Certificate.SharedKeys.v26170,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v29764,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove511)]⟩,
     ⟨(blockIndex 13), (blockIndex 240), ByShape.mark13, ByShape.mark240, ByShape.template92, [
       (EN.Certificate.SharedKeys.v26205,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v29816,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove511)]⟩,
     ⟨(blockIndex 13), (blockIndex 241), ByShape.mark13, ByShape.mark241, ByShape.template92, [
       (EN.Certificate.SharedKeys.v26215,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v29819,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove511)]⟩,
     ⟨(blockIndex 13), (blockIndex 242), ByShape.mark13, ByShape.mark242, ByShape.template92, [
       (EN.Certificate.SharedKeys.v26209,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v29818,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove511)]⟩,
     ⟨(blockIndex 13), (blockIndex 243), ByShape.mark13, ByShape.mark243, ByShape.template92, [
       (EN.Certificate.SharedKeys.v26200,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v29774,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove511)]⟩,
     ⟨(blockIndex 13), (blockIndex 244), ByShape.mark13, ByShape.mark244, ByShape.template92, [
       (EN.Certificate.SharedKeys.v26214,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v29791,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove511)]⟩,
     ⟨(blockIndex 13), (blockIndex 245), ByShape.mark13, ByShape.mark245, ByShape.template92, [
       (EN.Certificate.SharedKeys.v26212,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v29783,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove511)]⟩,
     ⟨(blockIndex 13), (blockIndex 246), ByShape.mark13, ByShape.mark246, ByShape.template93, [
       (EN.Certificate.SharedKeys.v26991,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29849,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 13), (blockIndex 247), ByShape.mark13, ByShape.mark247, ByShape.template93, [
       (EN.Certificate.SharedKeys.v26992,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v29850,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove519)]⟩,
     ⟨(blockIndex 13), (blockIndex 248), ByShape.mark13, ByShape.mark248, ByShape.template93, [
       (EN.Certificate.SharedKeys.v27011,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29855,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 13), (blockIndex 249), ByShape.mark13, ByShape.mark249, ByShape.template93, [
       (EN.Certificate.SharedKeys.v27012,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29856,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 13), (blockIndex 250), ByShape.mark13, ByShape.mark250, ByShape.template93, [
       (EN.Certificate.SharedKeys.v27003,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29829,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 13), (blockIndex 251), ByShape.mark13, ByShape.mark251, ByShape.template93, [
       (EN.Certificate.SharedKeys.v27013,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29857,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 13), (blockIndex 252), ByShape.mark13, ByShape.mark252, ByShape.template93, [
       (EN.Certificate.SharedKeys.v27004,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v29830,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove519)]⟩,
     ⟨(blockIndex 13), (blockIndex 253), ByShape.mark13, ByShape.mark253, ByShape.template93, [
       (EN.Certificate.SharedKeys.v27008,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29838,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 13), (blockIndex 254), ByShape.mark13, ByShape.mark254, ByShape.template93, [
       (EN.Certificate.SharedKeys.v27009,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v29839,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove519)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1408
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1440


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 255), ByShape.mark13, ByShape.mark255, ByShape.template94, [
      (EN.Certificate.SharedKeys.v27029,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
      (EN.Certificate.SharedKeys.v29895,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 13), (blockIndex 256), ByShape.mark13, ByShape.mark256, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27030,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v29896,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove521)]⟩,
     ⟨(blockIndex 13), (blockIndex 257), ByShape.mark13, ByShape.mark257, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27020,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29865,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 13), (blockIndex 258), ByShape.mark13, ByShape.mark258, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27049,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29901,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 13), (blockIndex 259), ByShape.mark13, ByShape.mark259, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27050,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29902,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 13), (blockIndex 260), ByShape.mark13, ByShape.mark260, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27041,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29875,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 13), (blockIndex 261), ByShape.mark13, ByShape.mark261, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27051,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29903,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 13), (blockIndex 262), ByShape.mark13, ByShape.mark262, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27042,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v29876,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove521)]⟩,
     ⟨(blockIndex 13), (blockIndex 263), ByShape.mark13, ByShape.mark263, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27046,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29884,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 13), (blockIndex 264), ByShape.mark13, ByShape.mark264, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27047,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v29885,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove521)]⟩,
     ⟨(blockIndex 27), (blockIndex 27), ByShape.mark27, ByShape.mark27, ByShape.template95, [
       (EN.Certificate.SharedKeys.v17542,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove104),
       (EN.Certificate.SharedKeys.v25438,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove339)]⟩,
     ⟨(blockIndex 27), (blockIndex 28), ByShape.mark27, ByShape.mark28, ByShape.template95, [
       (EN.Certificate.SharedKeys.v17543,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove104),
       (EN.Certificate.SharedKeys.v25439,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove339)]⟩,
     ⟨(blockIndex 27), (blockIndex 29), ByShape.mark27, ByShape.mark29, ByShape.template95, [
       (EN.Certificate.SharedKeys.v17543,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25430,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove340)]⟩,
     ⟨(blockIndex 27), (blockIndex 30), ByShape.mark27, ByShape.mark30, ByShape.template95, [
       (EN.Certificate.SharedKeys.v17544,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove104),
       (EN.Certificate.SharedKeys.v25440,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove339)]⟩,
     ⟨(blockIndex 27), (blockIndex 31), ByShape.mark27, ByShape.mark31, ByShape.template95, [
       (EN.Certificate.SharedKeys.v17545,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove104),
       (EN.Certificate.SharedKeys.v25441,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove339)]⟩,
     ⟨(blockIndex 27), (blockIndex 32), ByShape.mark27, ByShape.mark32, ByShape.template95, [
       (EN.Certificate.SharedKeys.v17545,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25432,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove341)]⟩,
     ⟨(blockIndex 27), (blockIndex 33), ByShape.mark27, ByShape.mark33, ByShape.template95, [
       (EN.Certificate.SharedKeys.v17546,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove104),
       (EN.Certificate.SharedKeys.v25442,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove339)]⟩,
     ⟨(blockIndex 27), (blockIndex 45), ByShape.mark27, ByShape.mark45, ByShape.template96, [
       (EN.Certificate.SharedKeys.v19940,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27944,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove346)]⟩,
     ⟨(blockIndex 27), (blockIndex 46), ByShape.mark27, ByShape.mark46, ByShape.template96, [
       (EN.Certificate.SharedKeys.v19942,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27945,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove346)]⟩,
     ⟨(blockIndex 27), (blockIndex 47), ByShape.mark27, ByShape.mark47, ByShape.template96, [
       (EN.Certificate.SharedKeys.v19941,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27936,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove346)]⟩,
     ⟨(blockIndex 27), (blockIndex 48), ByShape.mark27, ByShape.mark48, ByShape.template96, [
       (EN.Certificate.SharedKeys.v19943,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27946,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove346)]⟩,
     ⟨(blockIndex 27), (blockIndex 49), ByShape.mark27, ByShape.mark49, ByShape.template96, [
       (EN.Certificate.SharedKeys.v19944,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27948,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove346)]⟩,
     ⟨(blockIndex 27), (blockIndex 50), ByShape.mark27, ByShape.mark50, ByShape.template96, [
       (EN.Certificate.SharedKeys.v19945,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27950,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove346)]⟩,
     ⟨(blockIndex 27), (blockIndex 51), ByShape.mark27, ByShape.mark51, ByShape.template96, [
       (EN.Certificate.SharedKeys.v19946,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27949,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove346)]⟩,
     ⟨(blockIndex 27), (blockIndex 52), ByShape.mark27, ByShape.mark52, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20155,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29092,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 27), (blockIndex 53), ByShape.mark27, ByShape.mark53, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20156,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29093,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 27), (blockIndex 54), ByShape.mark27, ByShape.mark54, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20138,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29094,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 27), (blockIndex 55), ByShape.mark27, ByShape.mark55, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20150,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29097,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 27), (blockIndex 56), ByShape.mark27, ByShape.mark56, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20144,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29095,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 27), (blockIndex 57), ByShape.mark27, ByShape.mark57, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20157,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29099,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 27), (blockIndex 58), ByShape.mark27, ByShape.mark58, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20158,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29098,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 27), (blockIndex 59), ByShape.mark27, ByShape.mark59, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20471,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29368,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1440
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1472


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 60), ByShape.mark27, ByShape.mark60, ByShape.template98, [
      (EN.Certificate.SharedKeys.v20472,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
      (EN.Certificate.SharedKeys.v29369,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 27), (blockIndex 61), ByShape.mark27, ByShape.mark61, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20464,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29349,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 27), (blockIndex 62), ByShape.mark27, ByShape.mark62, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20473,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29370,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 27), (blockIndex 63), ByShape.mark27, ByShape.mark63, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20475,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29373,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 27), (blockIndex 64), ByShape.mark27, ByShape.mark64, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20474,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29371,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 27), (blockIndex 65), ByShape.mark27, ByShape.mark65, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20477,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29375,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 27), (blockIndex 66), ByShape.mark27, ByShape.mark66, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20476,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29374,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 27), (blockIndex 78), ByShape.mark27, ByShape.mark78, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20135,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29109,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 27), (blockIndex 79), ByShape.mark27, ByShape.mark79, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20137,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29112,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 27), (blockIndex 80), ByShape.mark27, ByShape.mark80, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20136,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29110,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 27), (blockIndex 81), ByShape.mark27, ByShape.mark81, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20138,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29094,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 27), (blockIndex 82), ByShape.mark27, ByShape.mark82, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20139,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29102,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 27), (blockIndex 83), ByShape.mark27, ByShape.mark83, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20140,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29114,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 27), (blockIndex 84), ByShape.mark27, ByShape.mark84, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20141,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29113,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 27), (blockIndex 85), ByShape.mark27, ByShape.mark85, ByShape.template100, [
       (EN.Certificate.SharedKeys.v19947,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v27952,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove371)]⟩,
     ⟨(blockIndex 27), (blockIndex 86), ByShape.mark27, ByShape.mark86, ByShape.template100, [
       (EN.Certificate.SharedKeys.v19948,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v27954,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove371)]⟩,
     ⟨(blockIndex 27), (blockIndex 87), ByShape.mark27, ByShape.mark87, ByShape.template100, [
       (EN.Certificate.SharedKeys.v19943,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v27946,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove371)]⟩,
     ⟨(blockIndex 27), (blockIndex 89), ByShape.mark27, ByShape.mark89, ByShape.template100, [
       (EN.Certificate.SharedKeys.v19943,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v27938,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove371)]⟩,
     ⟨(blockIndex 27), (blockIndex 90), ByShape.mark27, ByShape.mark90, ByShape.template100, [
       (EN.Certificate.SharedKeys.v19948,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v27954,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove372)]⟩,
     ⟨(blockIndex 27), (blockIndex 91), ByShape.mark27, ByShape.mark91, ByShape.template100, [
       (EN.Certificate.SharedKeys.v19948,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v27953,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove372)]⟩,
     ⟨(blockIndex 27), (blockIndex 92), ByShape.mark27, ByShape.mark92, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20486,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v29385,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 27), (blockIndex 93), ByShape.mark27, ByShape.mark93, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20488,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v29388,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 27), (blockIndex 94), ByShape.mark27, ByShape.mark94, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20487,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v29386,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 27), (blockIndex 95), ByShape.mark27, ByShape.mark95, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20473,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v29370,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 27), (blockIndex 96), ByShape.mark27, ByShape.mark96, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20480,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v29378,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 27), (blockIndex 97), ByShape.mark27, ByShape.mark97, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20466,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v29351,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 27), (blockIndex 98), ByShape.mark27, ByShape.mark98, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20490,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v29390,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 27), (blockIndex 99), ByShape.mark27, ByShape.mark99, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20489,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v29389,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 27), (blockIndex 100), ByShape.mark27, ByShape.mark100, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23648,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v33305,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 27), (blockIndex 101), ByShape.mark27, ByShape.mark101, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23649,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v33307,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 27), (blockIndex 102), ByShape.mark27, ByShape.mark102, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23650,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v33308,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 27), (blockIndex 103), ByShape.mark27, ByShape.mark103, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23651,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v33310,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1472
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1504


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 104), ByShape.mark27, ByShape.mark104, ByShape.template102, [
      (EN.Certificate.SharedKeys.v23652,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove160),
      (EN.Certificate.SharedKeys.v33314,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 27), (blockIndex 105), ByShape.mark27, ByShape.mark105, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23653,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v33311,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 27), (blockIndex 106), ByShape.mark27, ByShape.mark106, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23654,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v33312,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 27), (blockIndex 107), ByShape.mark27, ByShape.mark107, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23776,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33385,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 27), (blockIndex 108), ByShape.mark27, ByShape.mark108, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23778,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33387,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 27), (blockIndex 109), ByShape.mark27, ByShape.mark109, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23777,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33375,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 27), (blockIndex 110), ByShape.mark27, ByShape.mark110, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23779,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33388,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 27), (blockIndex 111), ByShape.mark27, ByShape.mark111, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23780,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33390,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 27), (blockIndex 112), ByShape.mark27, ByShape.mark112, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23781,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33394,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 27), (blockIndex 113), ByShape.mark27, ByShape.mark113, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23782,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33391,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 27), (blockIndex 114), ByShape.mark27, ByShape.mark114, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23783,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33392,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 27), (blockIndex 115), ByShape.mark27, ByShape.mark115, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23791,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33412,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 27), (blockIndex 116), ByShape.mark27, ByShape.mark116, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23792,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33414,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 27), (blockIndex 117), ByShape.mark27, ByShape.mark117, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23779,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33388,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 27), (blockIndex 118), ByShape.mark27, ByShape.mark118, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23786,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33405,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 27), (blockIndex 119), ByShape.mark27, ByShape.mark119, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23779,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v33378,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 27), (blockIndex 120), ByShape.mark27, ByShape.mark120, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23793,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33418,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 27), (blockIndex 121), ByShape.mark27, ByShape.mark121, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23794,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33416,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 27), (blockIndex 122), ByShape.mark27, ByShape.mark122, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23793,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v33415,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 27), (blockIndex 123), ByShape.mark27, ByShape.mark123, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23965,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33944,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 27), (blockIndex 124), ByShape.mark27, ByShape.mark124, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23966,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33946,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 27), (blockIndex 125), ByShape.mark27, ByShape.mark125, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23957,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33933,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 27), (blockIndex 126), ByShape.mark27, ByShape.mark126, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23967,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33947,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 27), (blockIndex 127), ByShape.mark27, ByShape.mark127, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23968,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33949,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 27), (blockIndex 128), ByShape.mark27, ByShape.mark128, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23960,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v33937,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove390)]⟩,
     ⟨(blockIndex 27), (blockIndex 129), ByShape.mark27, ByShape.mark129, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23971,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33953,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 27), (blockIndex 130), ByShape.mark27, ByShape.mark130, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23969,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33950,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 27), (blockIndex 131), ByShape.mark27, ByShape.mark131, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23970,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33951,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 27), (blockIndex 143), ByShape.mark27, ByShape.mark143, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24895,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34934,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 27), (blockIndex 144), ByShape.mark27, ByShape.mark144, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24887,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34935,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 27), (blockIndex 145), ByShape.mark27, ByShape.mark145, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24896,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34928,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 27), (blockIndex 146), ByShape.mark27, ByShape.mark146, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24899,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34936,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1504
end
end
end

/- ENReplay.Batches.ProofsBlock343.B0006 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1536


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 147), ByShape.mark27, ByShape.mark147, ByShape.template106, [
      (EN.Certificate.SharedKeys.v24898,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
      (EN.Certificate.SharedKeys.v34937,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 27), (blockIndex 148), ByShape.mark27, ByShape.mark148, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24902,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34939,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 27), (blockIndex 149), ByShape.mark27, ByShape.mark149, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24901,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34938,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 27), (blockIndex 150), ByShape.mark27, ByShape.mark150, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24921,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34948,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 27), (blockIndex 151), ByShape.mark27, ByShape.mark151, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24917,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34949,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 27), (blockIndex 152), ByShape.mark27, ByShape.mark152, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24899,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34936,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 27), (blockIndex 153), ByShape.mark27, ByShape.mark153, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24891,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34942,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 27), (blockIndex 154), ByShape.mark27, ByShape.mark154, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24906,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34930,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 27), (blockIndex 155), ByShape.mark27, ByShape.mark155, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24924,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34951,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 27), (blockIndex 156), ByShape.mark27, ByShape.mark156, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24923,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34950,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 27), (blockIndex 157), ByShape.mark27, ByShape.mark157, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25438,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35202,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 27), (blockIndex 158), ByShape.mark27, ByShape.mark158, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25430,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35203,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 27), (blockIndex 159), ByShape.mark27, ByShape.mark159, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25430,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v35195,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 27), (blockIndex 160), ByShape.mark27, ByShape.mark160, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25440,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35204,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 27), (blockIndex 161), ByShape.mark27, ByShape.mark161, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25432,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v35205,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 27), (blockIndex 162), ByShape.mark27, ByShape.mark162, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25432,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v35198,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 27), (blockIndex 163), ByShape.mark27, ByShape.mark163, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25442,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35207,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 27), (blockIndex 164), ByShape.mark27, ByShape.mark164, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25443,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35206,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 27), (blockIndex 165), ByShape.mark27, ByShape.mark165, ByShape.template109, [
       (EN.Certificate.SharedKeys.v27773,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v35671,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove444)]⟩,
     ⟨(blockIndex 27), (blockIndex 166), ByShape.mark27, ByShape.mark166, ByShape.template109, [
       (EN.Certificate.SharedKeys.v27759,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v35672,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove444)]⟩,
     ⟨(blockIndex 27), (blockIndex 167), ByShape.mark27, ByShape.mark167, ByShape.template109, [
       (EN.Certificate.SharedKeys.v27762,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v35673,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove444)]⟩,
     ⟨(blockIndex 27), (blockIndex 168), ByShape.mark27, ByShape.mark168, ByShape.template109, [
       (EN.Certificate.SharedKeys.v27775,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v35674,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove444)]⟩,
     ⟨(blockIndex 27), (blockIndex 169), ByShape.mark27, ByShape.mark169, ByShape.template109, [
       (EN.Certificate.SharedKeys.v27774,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v35675,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove447)]⟩,
     ⟨(blockIndex 27), (blockIndex 170), ByShape.mark27, ByShape.mark170, ByShape.template109, [
       (EN.Certificate.SharedKeys.v27769,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v35673,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove445)]⟩,
     ⟨(blockIndex 27), (blockIndex 171), ByShape.mark27, ByShape.mark171, ByShape.template109, [
       (EN.Certificate.SharedKeys.v27777,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v35674,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove445)]⟩,
     ⟨(blockIndex 27), (blockIndex 172), ByShape.mark27, ByShape.mark172, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27944,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v35692,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 27), (blockIndex 173), ByShape.mark27, ByShape.mark173, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27937,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v35693,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 27), (blockIndex 174), ByShape.mark27, ByShape.mark174, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27936,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v35685,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 27), (blockIndex 175), ByShape.mark27, ByShape.mark175, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27946,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v35696,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 27), (blockIndex 176), ByShape.mark27, ByShape.mark176, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27947,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v35697,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 27), (blockIndex 177), ByShape.mark27, ByShape.mark177, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27950,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v35698,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 27), (blockIndex 178), ByShape.mark27, ByShape.mark178, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27949,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v35694,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1536
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1568


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 179), ByShape.mark27, ByShape.mark179, ByShape.template110, [
      (EN.Certificate.SharedKeys.v27951,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove221),
      (EN.Certificate.SharedKeys.v35695,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 27), (blockIndex 180), ByShape.mark27, ByShape.mark180, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29092,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35881,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 27), (blockIndex 181), ByShape.mark27, ByShape.mark181, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29083,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35882,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 27), (blockIndex 182), ByShape.mark27, ByShape.mark182, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29094,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35884,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 27), (blockIndex 183), ByShape.mark27, ByShape.mark183, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29096,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35885,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 27), (blockIndex 184), ByShape.mark27, ByShape.mark184, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29095,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35883,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 27), (blockIndex 185), ByShape.mark27, ByShape.mark185, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29099,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35886,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 27), (blockIndex 186), ByShape.mark27, ByShape.mark186, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29098,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35884,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 27), (blockIndex 187), ByShape.mark27, ByShape.mark187, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29100,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35885,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 27), (blockIndex 188), ByShape.mark27, ByShape.mark188, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29368,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35918,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 27), (blockIndex 189), ByShape.mark27, ByShape.mark189, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29359,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35919,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 27), (blockIndex 190), ByShape.mark27, ByShape.mark190, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29349,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35910,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 27), (blockIndex 191), ByShape.mark27, ByShape.mark191, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29370,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35923,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 27), (blockIndex 192), ByShape.mark27, ByShape.mark192, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29372,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35924,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 27), (blockIndex 193), ByShape.mark27, ByShape.mark193, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29371,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35920,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 27), (blockIndex 194), ByShape.mark27, ByShape.mark194, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29375,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35925,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 27), (blockIndex 195), ByShape.mark27, ByShape.mark195, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29374,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35921,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 27), (blockIndex 196), ByShape.mark27, ByShape.mark196, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29376,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35922,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 27), (blockIndex 197), ByShape.mark27, ByShape.mark197, ByShape.template113, [
       (EN.Certificate.SharedKeys.v27757,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v35676,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove487)]⟩,
     ⟨(blockIndex 27), (blockIndex 198), ByShape.mark27, ByShape.mark198, ByShape.template113, [
       (EN.Certificate.SharedKeys.v27763,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v35679,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove487)]⟩,
     ⟨(blockIndex 27), (blockIndex 199), ByShape.mark27, ByShape.mark199, ByShape.template113, [
       (EN.Certificate.SharedKeys.v27762,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v35673,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove485)]⟩,
     ⟨(blockIndex 27), (blockIndex 200), ByShape.mark27, ByShape.mark200, ByShape.template113, [
       (EN.Certificate.SharedKeys.v27760,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove257),
       (EN.Certificate.SharedKeys.v35678,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove487)]⟩,
     ⟨(blockIndex 27), (blockIndex 202), ByShape.mark27, ByShape.mark202, ByShape.template113, [
       (EN.Certificate.SharedKeys.v27758,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v35677,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove487)]⟩,
     ⟨(blockIndex 27), (blockIndex 203), ByShape.mark27, ByShape.mark203, ByShape.template113, [
       (EN.Certificate.SharedKeys.v27764,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v35680,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove487)]⟩,
     ⟨(blockIndex 27), (blockIndex 204), ByShape.mark27, ByShape.mark204, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29109,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35898,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove489)]⟩,
     ⟨(blockIndex 27), (blockIndex 205), ByShape.mark27, ByShape.mark205, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29111,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35899,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove489)]⟩,
     ⟨(blockIndex 27), (blockIndex 206), ByShape.mark27, ByShape.mark206, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29110,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35895,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove489)]⟩,
     ⟨(blockIndex 27), (blockIndex 207), ByShape.mark27, ByShape.mark207, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29094,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35884,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove489)]⟩,
     ⟨(blockIndex 27), (blockIndex 208), ByShape.mark27, ByShape.mark208, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29085,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35890,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove489)]⟩,
     ⟨(blockIndex 27), (blockIndex 209), ByShape.mark27, ByShape.mark209, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29114,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35902,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove489)]⟩,
     ⟨(blockIndex 27), (blockIndex 210), ByShape.mark27, ByShape.mark210, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29113,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35900,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove489)]⟩,
     ⟨(blockIndex 27), (blockIndex 211), ByShape.mark27, ByShape.mark211, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29115,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35901,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove489)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1568
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1600


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 212), ByShape.mark27, ByShape.mark212, ByShape.template115, [
      (EN.Certificate.SharedKeys.v27952,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove262),
      (EN.Certificate.SharedKeys.v35719,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩,
     ⟨(blockIndex 27), (blockIndex 213), ByShape.mark27, ByShape.mark213, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27953,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v35720,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩,
     ⟨(blockIndex 27), (blockIndex 214), ByShape.mark27, ByShape.mark214, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27946,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v35696,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩,
     ⟨(blockIndex 27), (blockIndex 215), ByShape.mark27, ByShape.mark215, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27938,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove263),
       (EN.Certificate.SharedKeys.v35704,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩,
     ⟨(blockIndex 27), (blockIndex 216), ByShape.mark27, ByShape.mark216, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27938,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v35689,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩,
     ⟨(blockIndex 27), (blockIndex 217), ByShape.mark27, ByShape.mark217, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27954,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove263),
       (EN.Certificate.SharedKeys.v35721,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩,
     ⟨(blockIndex 27), (blockIndex 218), ByShape.mark27, ByShape.mark218, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27953,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove263),
       (EN.Certificate.SharedKeys.v35710,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩,
     ⟨(blockIndex 27), (blockIndex 219), ByShape.mark27, ByShape.mark219, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27955,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v35715,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩,
     ⟨(blockIndex 27), (blockIndex 220), ByShape.mark27, ByShape.mark220, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29385,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35953,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 27), (blockIndex 221), ByShape.mark27, ByShape.mark221, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29387,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35954,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 27), (blockIndex 222), ByShape.mark27, ByShape.mark222, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29386,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35939,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 27), (blockIndex 223), ByShape.mark27, ByShape.mark223, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29370,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35923,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 27), (blockIndex 224), ByShape.mark27, ByShape.mark224, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29361,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35932,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 27), (blockIndex 225), ByShape.mark27, ByShape.mark225, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29351,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35915,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 27), (blockIndex 226), ByShape.mark27, ByShape.mark226, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29390,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35955,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 27), (blockIndex 227), ByShape.mark27, ByShape.mark227, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29389,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35944,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 27), (blockIndex 228), ByShape.mark27, ByShape.mark228, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29391,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35949,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 27), (blockIndex 229), ByShape.mark27, ByShape.mark229, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33305,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36154,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 27), (blockIndex 230), ByShape.mark27, ByShape.mark230, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33306,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36155,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 27), (blockIndex 231), ByShape.mark27, ByShape.mark231, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33308,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36156,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 27), (blockIndex 232), ByShape.mark27, ByShape.mark232, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33309,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36157,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 27), (blockIndex 233), ByShape.mark27, ByShape.mark233, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33314,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36158,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 27), (blockIndex 234), ByShape.mark27, ByShape.mark234, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33311,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36143,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 27), (blockIndex 235), ByShape.mark27, ByShape.mark235, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33312,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36145,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove514)]⟩,
     ⟨(blockIndex 27), (blockIndex 236), ByShape.mark27, ByShape.mark236, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33313,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36150,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 27), (blockIndex 237), ByShape.mark27, ByShape.mark237, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33385,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36198,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 27), (blockIndex 238), ByShape.mark27, ByShape.mark238, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33386,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36199,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 27), (blockIndex 239), ByShape.mark27, ByShape.mark239, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33375,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36169,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 27), (blockIndex 240), ByShape.mark27, ByShape.mark240, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33388,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36200,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 27), (blockIndex 241), ByShape.mark27, ByShape.mark241, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33389,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36201,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 27), (blockIndex 242), ByShape.mark27, ByShape.mark242, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33394,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36202,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 27), (blockIndex 243), ByShape.mark27, ByShape.mark243, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33391,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36177,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1600
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1632


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 244), ByShape.mark27, ByShape.mark244, ByShape.template118, [
      (EN.Certificate.SharedKeys.v33392,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
      (EN.Certificate.SharedKeys.v36184,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 27), (blockIndex 245), ByShape.mark27, ByShape.mark245, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33393,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36191,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 27), (blockIndex 246), ByShape.mark27, ByShape.mark246, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33412,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36209,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 27), (blockIndex 247), ByShape.mark27, ByShape.mark247, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33413,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36210,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 27), (blockIndex 248), ByShape.mark27, ByShape.mark248, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33388,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36200,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 27), (blockIndex 249), ByShape.mark27, ByShape.mark249, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33397,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36205,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 27), (blockIndex 250), ByShape.mark27, ByShape.mark250, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33378,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36171,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 27), (blockIndex 251), ByShape.mark27, ByShape.mark251, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33418,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36211,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 27), (blockIndex 252), ByShape.mark27, ByShape.mark252, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33416,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36186,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 27), (blockIndex 253), ByShape.mark27, ByShape.mark253, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33415,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36179,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 27), (blockIndex 254), ByShape.mark27, ByShape.mark254, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33417,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36194,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 27), (blockIndex 255), ByShape.mark27, ByShape.mark255, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33944,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36240,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 27), (blockIndex 256), ByShape.mark27, ByShape.mark256, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33945,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36241,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 27), (blockIndex 257), ByShape.mark27, ByShape.mark257, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33933,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36221,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 27), (blockIndex 258), ByShape.mark27, ByShape.mark258, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33947,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36242,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 27), (blockIndex 259), ByShape.mark27, ByShape.mark259, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33948,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36243,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 27), (blockIndex 260), ByShape.mark27, ByShape.mark260, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33937,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v36223,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 27), (blockIndex 261), ByShape.mark27, ByShape.mark261, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33953,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36244,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 27), (blockIndex 262), ByShape.mark27, ByShape.mark262, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33950,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36229,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 27), (blockIndex 263), ByShape.mark27, ByShape.mark263, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33951,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36231,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 27), (blockIndex 264), ByShape.mark27, ByShape.mark264, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33952,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36236,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 28), (blockIndex 28), ByShape.mark28, ByShape.mark28, ByShape.template95, [
       (EN.Certificate.SharedKeys.v17547,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove104),
       (EN.Certificate.SharedKeys.v25444,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove339)]⟩,
     ⟨(blockIndex 28), (blockIndex 29), ByShape.mark28, ByShape.mark29, ByShape.template95, [
       (EN.Certificate.SharedKeys.v17548,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v25431,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove340)]⟩,
     ⟨(blockIndex 28), (blockIndex 31), ByShape.mark28, ByShape.mark31, ByShape.template95, [
       (EN.Certificate.SharedKeys.v17549,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove104),
       (EN.Certificate.SharedKeys.v25445,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove339)]⟩,
     ⟨(blockIndex 28), (blockIndex 32), ByShape.mark28, ByShape.mark32, ByShape.template95, [
       (EN.Certificate.SharedKeys.v17550,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v25435,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove341)]⟩,
     ⟨(blockIndex 28), (blockIndex 33), ByShape.mark28, ByShape.mark33, ByShape.template95, [
       (EN.Certificate.SharedKeys.v17551,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove104),
       (EN.Certificate.SharedKeys.v25446,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove339)]⟩,
     ⟨(blockIndex 28), (blockIndex 45), ByShape.mark28, ByShape.mark45, ByShape.template96, [
       (EN.Certificate.SharedKeys.v19942,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27945,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove346)]⟩,
     ⟨(blockIndex 28), (blockIndex 47), ByShape.mark28, ByShape.mark47, ByShape.template96, [
       (EN.Certificate.SharedKeys.v19942,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v27937,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove346)]⟩,
     ⟨(blockIndex 28), (blockIndex 49), ByShape.mark28, ByShape.mark49, ByShape.template96, [
       (EN.Certificate.SharedKeys.v19945,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v27950,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove347)]⟩,
     ⟨(blockIndex 28), (blockIndex 50), ByShape.mark28, ByShape.mark50, ByShape.template96, [
       (EN.Certificate.SharedKeys.v19944,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v27948,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove347)]⟩,
     ⟨(blockIndex 28), (blockIndex 51), ByShape.mark28, ByShape.mark51, ByShape.template96, [
       (EN.Certificate.SharedKeys.v19944,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v27947,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove347)]⟩,
     ⟨(blockIndex 28), (blockIndex 52), ByShape.mark28, ByShape.mark52, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20156,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29093,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1632
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1664


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 53), ByShape.mark28, ByShape.mark53, ByShape.template97, [
      (EN.Certificate.SharedKeys.v20159,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
      (EN.Certificate.SharedKeys.v29101,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 28), (blockIndex 54), ByShape.mark28, ByShape.mark54, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20139,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29102,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 28), (blockIndex 55), ByShape.mark28, ByShape.mark55, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20151,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29105,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 28), (blockIndex 56), ByShape.mark28, ByShape.mark56, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20145,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29103,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 28), (blockIndex 57), ByShape.mark28, ByShape.mark57, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20161,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29107,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 28), (blockIndex 58), ByShape.mark28, ByShape.mark58, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20162,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29106,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 28), (blockIndex 59), ByShape.mark28, ByShape.mark59, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20472,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29369,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 28), (blockIndex 60), ByShape.mark28, ByShape.mark60, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20478,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29377,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 28), (blockIndex 61), ByShape.mark28, ByShape.mark61, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20465,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29350,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 28), (blockIndex 62), ByShape.mark28, ByShape.mark62, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20480,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29378,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 28), (blockIndex 63), ByShape.mark28, ByShape.mark63, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20482,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29381,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 28), (blockIndex 64), ByShape.mark28, ByShape.mark64, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20481,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29379,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 28), (blockIndex 65), ByShape.mark28, ByShape.mark65, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20485,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29383,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 28), (blockIndex 66), ByShape.mark28, ByShape.mark66, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20484,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29382,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 28), (blockIndex 78), ByShape.mark28, ByShape.mark78, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20137,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29112,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 28), (blockIndex 79), ByShape.mark28, ByShape.mark79, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20148,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29127,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 28), (blockIndex 80), ByShape.mark28, ByShape.mark80, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20143,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29118,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 28), (blockIndex 81), ByShape.mark28, ByShape.mark81, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20150,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29097,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 28), (blockIndex 82), ByShape.mark28, ByShape.mark82, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20151,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29105,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 28), (blockIndex 83), ByShape.mark28, ByShape.mark83, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20153,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29129,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 28), (blockIndex 84), ByShape.mark28, ByShape.mark84, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20154,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29128,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 28), (blockIndex 86), ByShape.mark28, ByShape.mark86, ByShape.template100, [
       (EN.Certificate.SharedKeys.v19949,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v27961,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove371)]⟩,
     ⟨(blockIndex 28), (blockIndex 89), ByShape.mark28, ByShape.mark89, ByShape.template100, [
       (EN.Certificate.SharedKeys.v19944,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v27940,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove371)]⟩,
     ⟨(blockIndex 28), (blockIndex 90), ByShape.mark28, ByShape.mark90, ByShape.template100, [
       (EN.Certificate.SharedKeys.v19951,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v27962,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove371)]⟩,
     ⟨(blockIndex 28), (blockIndex 91), ByShape.mark28, ByShape.mark91, ByShape.template100, [
       (EN.Certificate.SharedKeys.v19951,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v27959,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove372)]⟩,
     ⟨(blockIndex 28), (blockIndex 92), ByShape.mark28, ByShape.mark92, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20488,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v29388,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 28), (blockIndex 93), ByShape.mark28, ByShape.mark93, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20495,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v29403,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 28), (blockIndex 94), ByShape.mark28, ByShape.mark94, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20492,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v29394,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 28), (blockIndex 95), ByShape.mark28, ByShape.mark95, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20475,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v29373,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 28), (blockIndex 96), ByShape.mark28, ByShape.mark96, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20482,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v29381,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 28), (blockIndex 97), ByShape.mark28, ByShape.mark97, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20468,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v29354,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 28), (blockIndex 98), ByShape.mark28, ByShape.mark98, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20498,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v29405,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1664
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1696


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 99), ByShape.mark28, ByShape.mark99, ByShape.template101, [
      (EN.Certificate.SharedKeys.v20497,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove150),
      (EN.Certificate.SharedKeys.v29404,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 28), (blockIndex 100), ByShape.mark28, ByShape.mark100, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23649,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v33307,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 28), (blockIndex 101), ByShape.mark28, ByShape.mark101, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23655,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v33323,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 28), (blockIndex 102), ByShape.mark28, ByShape.mark102, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23651,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v33310,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove384)]⟩,
     ⟨(blockIndex 28), (blockIndex 103), ByShape.mark28, ByShape.mark103, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23657,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v33324,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 28), (blockIndex 104), ByShape.mark28, ByShape.mark104, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23659,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v33328,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 28), (blockIndex 105), ByShape.mark28, ByShape.mark105, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23660,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v33325,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 28), (blockIndex 106), ByShape.mark28, ByShape.mark106, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23661,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v33326,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 28), (blockIndex 107), ByShape.mark28, ByShape.mark107, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23778,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33387,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 28), (blockIndex 108), ByShape.mark28, ByShape.mark108, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23784,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33404,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 28), (blockIndex 109), ByShape.mark28, ByShape.mark109, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23778,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v33377,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 28), (blockIndex 110), ByShape.mark28, ByShape.mark110, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23786,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33405,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 28), (blockIndex 111), ByShape.mark28, ByShape.mark111, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23787,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33407,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 28), (blockIndex 112), ByShape.mark28, ByShape.mark112, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23789,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33411,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 28), (blockIndex 113), ByShape.mark28, ByShape.mark113, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23789,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v33408,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 28), (blockIndex 114), ByShape.mark28, ByShape.mark114, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23790,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33409,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 28), (blockIndex 115), ByShape.mark28, ByShape.mark115, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23792,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33414,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 28), (blockIndex 116), ByShape.mark28, ByShape.mark116, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23795,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33425,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 28), (blockIndex 117), ByShape.mark28, ByShape.mark117, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23780,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33390,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 28), (blockIndex 118), ByShape.mark28, ByShape.mark118, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23787,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33407,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 28), (blockIndex 119), ByShape.mark28, ByShape.mark119, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23780,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v33380,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 28), (blockIndex 120), ByShape.mark28, ByShape.mark120, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23797,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33429,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 28), (blockIndex 121), ByShape.mark28, ByShape.mark121, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23798,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33427,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 28), (blockIndex 122), ByShape.mark28, ByShape.mark122, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23797,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v33426,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 28), (blockIndex 123), ByShape.mark28, ByShape.mark123, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23966,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33946,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 28), (blockIndex 124), ByShape.mark28, ByShape.mark124, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23972,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33962,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 28), (blockIndex 125), ByShape.mark28, ByShape.mark125, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23958,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33935,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 28), (blockIndex 126), ByShape.mark28, ByShape.mark126, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23968,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v33949,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove390)]⟩,
     ⟨(blockIndex 28), (blockIndex 127), ByShape.mark28, ByShape.mark127, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23974,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33963,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 28), (blockIndex 128), ByShape.mark28, ByShape.mark128, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23961,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v33939,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove390)]⟩,
     ⟨(blockIndex 28), (blockIndex 129), ByShape.mark28, ByShape.mark129, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23978,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33967,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 28), (blockIndex 130), ByShape.mark28, ByShape.mark130, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23976,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33964,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1696
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1728


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 131), ByShape.mark28, ByShape.mark131, ByShape.template105, [
      (EN.Certificate.SharedKeys.v23977,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
      (EN.Certificate.SharedKeys.v33965,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 28), (blockIndex 143), ByShape.mark28, ByShape.mark143, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24887,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34935,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 28), (blockIndex 144), ByShape.mark28, ByShape.mark144, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24886,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34940,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 28), (blockIndex 145), ByShape.mark28, ByShape.mark145, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24888,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34929,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 28), (blockIndex 146), ByShape.mark28, ByShape.mark146, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24891,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34942,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 28), (blockIndex 147), ByShape.mark28, ByShape.mark147, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24890,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34943,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 28), (blockIndex 148), ByShape.mark28, ByShape.mark148, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24894,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34947,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 28), (blockIndex 149), ByShape.mark28, ByShape.mark149, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24893,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34945,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 28), (blockIndex 150), ByShape.mark28, ByShape.mark150, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24917,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34949,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 28), (blockIndex 151), ByShape.mark28, ByShape.mark151, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24916,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34952,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 28), (blockIndex 152), ByShape.mark28, ByShape.mark152, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24898,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34937,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 28), (blockIndex 153), ByShape.mark28, ByShape.mark153, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24890,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34943,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 28), (blockIndex 154), ByShape.mark28, ByShape.mark154, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24905,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34931,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 28), (blockIndex 155), ByShape.mark28, ByShape.mark155, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24920,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34956,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 28), (blockIndex 156), ByShape.mark28, ByShape.mark156, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24919,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34954,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 28), (blockIndex 157), ByShape.mark28, ByShape.mark157, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25430,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35203,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 28), (blockIndex 158), ByShape.mark28, ByShape.mark158, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25428,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35208,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 28), (blockIndex 159), ByShape.mark28, ByShape.mark159, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25429,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35196,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 28), (blockIndex 160), ByShape.mark28, ByShape.mark160, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25432,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35205,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 28), (blockIndex 161), ByShape.mark28, ByShape.mark161, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25433,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35210,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 28), (blockIndex 162), ByShape.mark28, ByShape.mark162, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25434,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35199,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 28), (blockIndex 163), ByShape.mark28, ByShape.mark163, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25436,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35214,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 28), (blockIndex 164), ByShape.mark28, ByShape.mark164, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25437,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35212,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 28), (blockIndex 165), ByShape.mark28, ByShape.mark165, ByShape.template109, [
       (EN.Certificate.SharedKeys.v27759,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v35672,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove444)]⟩,
     ⟨(blockIndex 28), (blockIndex 167), ByShape.mark28, ByShape.mark167, ByShape.template109, [
       (EN.Certificate.SharedKeys.v27760,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v35678,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove447)]⟩,
     ⟨(blockIndex 28), (blockIndex 168), ByShape.mark28, ByShape.mark168, ByShape.template109, [
       (EN.Certificate.SharedKeys.v27763,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v35679,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove444)]⟩,
     ⟨(blockIndex 28), (blockIndex 170), ByShape.mark28, ByShape.mark170, ByShape.template109, [
       (EN.Certificate.SharedKeys.v27761,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v35678,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove448)]⟩,
     ⟨(blockIndex 28), (blockIndex 171), ByShape.mark28, ByShape.mark171, ByShape.template109, [
       (EN.Certificate.SharedKeys.v27765,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v35679,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove445)]⟩,
     ⟨(blockIndex 28), (blockIndex 172), ByShape.mark28, ByShape.mark172, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27937,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v35693,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 28), (blockIndex 173), ByShape.mark28, ByShape.mark173, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27934,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v35699,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 28), (blockIndex 174), ByShape.mark28, ByShape.mark174, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27935,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v35686,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 28), (blockIndex 175), ByShape.mark28, ByShape.mark175, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27938,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v35704,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1728
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1760


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 176), ByShape.mark28, ByShape.mark176, ByShape.template110, [
      (EN.Certificate.SharedKeys.v27941,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
      (EN.Certificate.SharedKeys.v35705,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 28), (blockIndex 177), ByShape.mark28, ByShape.mark177, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27940,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v35707,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 28), (blockIndex 178), ByShape.mark28, ByShape.mark178, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27939,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v35701,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 28), (blockIndex 179), ByShape.mark28, ByShape.mark179, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27943,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v35702,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 28), (blockIndex 180), ByShape.mark28, ByShape.mark180, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29083,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35882,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 28), (blockIndex 181), ByShape.mark28, ByShape.mark181, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29082,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35887,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 28), (blockIndex 182), ByShape.mark28, ByShape.mark182, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29085,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35890,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 28), (blockIndex 183), ByShape.mark28, ByShape.mark183, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29087,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35891,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 28), (blockIndex 184), ByShape.mark28, ByShape.mark184, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29086,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35889,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 28), (blockIndex 185), ByShape.mark28, ByShape.mark185, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29090,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35893,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 28), (blockIndex 186), ByShape.mark28, ByShape.mark186, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29089,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35890,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 28), (blockIndex 187), ByShape.mark28, ByShape.mark187, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29091,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35891,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 28), (blockIndex 188), ByShape.mark28, ByShape.mark188, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29359,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35919,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 28), (blockIndex 189), ByShape.mark28, ByShape.mark189, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29358,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35926,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 28), (blockIndex 190), ByShape.mark28, ByShape.mark190, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29348,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35911,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 28), (blockIndex 191), ByShape.mark28, ByShape.mark191, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29361,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35932,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 28), (blockIndex 192), ByShape.mark28, ByShape.mark192, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29363,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35933,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 28), (blockIndex 193), ByShape.mark28, ByShape.mark193, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29362,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35928,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 28), (blockIndex 194), ByShape.mark28, ByShape.mark194, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29366,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35935,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 28), (blockIndex 195), ByShape.mark28, ByShape.mark195, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29365,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35929,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 28), (blockIndex 196), ByShape.mark28, ByShape.mark196, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29367,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35930,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 28), (blockIndex 198), ByShape.mark28, ByShape.mark198, ByShape.template113, [
       (EN.Certificate.SharedKeys.v27778,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove257),
       (EN.Certificate.SharedKeys.v35681,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove487)]⟩,
     ⟨(blockIndex 28), (blockIndex 199), ByShape.mark28, ByShape.mark199, ByShape.template113, [
       (EN.Certificate.SharedKeys.v27775,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove257),
       (EN.Certificate.SharedKeys.v35674,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove485)]⟩,
     ⟨(blockIndex 28), (blockIndex 202), ByShape.mark28, ByShape.mark202, ByShape.template113, [
       (EN.Certificate.SharedKeys.v27770,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v35680,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove488)]⟩,
     ⟨(blockIndex 28), (blockIndex 203), ByShape.mark28, ByShape.mark203, ByShape.template113, [
       (EN.Certificate.SharedKeys.v27779,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v35682,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove487)]⟩,
     ⟨(blockIndex 28), (blockIndex 204), ByShape.mark28, ByShape.mark204, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29111,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35899,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove489)]⟩,
     ⟨(blockIndex 28), (blockIndex 205), ByShape.mark28, ByShape.mark205, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29122,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35903,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove489)]⟩,
     ⟨(blockIndex 28), (blockIndex 206), ByShape.mark28, ByShape.mark206, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29117,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35896,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove489)]⟩,
     ⟨(blockIndex 28), (blockIndex 207), ByShape.mark28, ByShape.mark207, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29096,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35885,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove489)]⟩,
     ⟨(blockIndex 28), (blockIndex 208), ByShape.mark28, ByShape.mark208, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29087,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35891,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove489)]⟩,
     ⟨(blockIndex 28), (blockIndex 209), ByShape.mark28, ByShape.mark209, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29125,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35907,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove489)]⟩,
     ⟨(blockIndex 28), (blockIndex 210), ByShape.mark28, ByShape.mark210, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29124,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35901,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove491)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1760
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1792


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 211), ByShape.mark28, ByShape.mark211, ByShape.template114, [
      (EN.Certificate.SharedKeys.v29126,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
      (EN.Certificate.SharedKeys.v35905,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove489)]⟩,
     ⟨(blockIndex 28), (blockIndex 212), ByShape.mark28, ByShape.mark212, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27953,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v35720,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩,
     ⟨(blockIndex 28), (blockIndex 213), ByShape.mark28, ByShape.mark213, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27956,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v35722,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩,
     ⟨(blockIndex 28), (blockIndex 214), ByShape.mark28, ByShape.mark214, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27947,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v35697,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩,
     ⟨(blockIndex 28), (blockIndex 215), ByShape.mark28, ByShape.mark215, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27941,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove263),
       (EN.Certificate.SharedKeys.v35705,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩,
     ⟨(blockIndex 28), (blockIndex 216), ByShape.mark28, ByShape.mark216, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27939,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v35690,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩,
     ⟨(blockIndex 28), (blockIndex 217), ByShape.mark28, ByShape.mark217, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27959,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v35724,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩,
     ⟨(blockIndex 28), (blockIndex 218), ByShape.mark28, ByShape.mark218, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27958,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v35711,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩,
     ⟨(blockIndex 28), (blockIndex 219), ByShape.mark28, ByShape.mark219, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27960,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v35716,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩,
     ⟨(blockIndex 28), (blockIndex 220), ByShape.mark28, ByShape.mark220, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29387,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35954,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 28), (blockIndex 221), ByShape.mark28, ByShape.mark221, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29398,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35956,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 28), (blockIndex 222), ByShape.mark28, ByShape.mark222, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29393,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35940,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 28), (blockIndex 223), ByShape.mark28, ByShape.mark223, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29372,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35924,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 28), (blockIndex 224), ByShape.mark28, ByShape.mark224, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29363,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35933,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 28), (blockIndex 225), ByShape.mark28, ByShape.mark225, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29353,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35916,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 28), (blockIndex 226), ByShape.mark28, ByShape.mark226, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29401,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35958,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 28), (blockIndex 227), ByShape.mark28, ByShape.mark227, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29400,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35945,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 28), (blockIndex 228), ByShape.mark28, ByShape.mark228, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29402,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35950,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 28), (blockIndex 229), ByShape.mark28, ByShape.mark229, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33306,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36155,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 28), (blockIndex 230), ByShape.mark28, ByShape.mark230, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33315,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36159,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 28), (blockIndex 231), ByShape.mark28, ByShape.mark231, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33309,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v36157,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove514)]⟩,
     ⟨(blockIndex 28), (blockIndex 232), ByShape.mark28, ByShape.mark232, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33317,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36161,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 28), (blockIndex 233), ByShape.mark28, ByShape.mark233, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33322,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36163,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 28), (blockIndex 234), ByShape.mark28, ByShape.mark234, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33319,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36144,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 28), (blockIndex 235), ByShape.mark28, ByShape.mark235, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33320,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36146,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove514)]⟩,
     ⟨(blockIndex 28), (blockIndex 236), ByShape.mark28, ByShape.mark236, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33321,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36151,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 28), (blockIndex 237), ByShape.mark28, ByShape.mark237, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33386,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36199,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 28), (blockIndex 238), ByShape.mark28, ByShape.mark238, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33395,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36203,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 28), (blockIndex 239), ByShape.mark28, ByShape.mark239, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33376,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36170,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 28), (blockIndex 240), ByShape.mark28, ByShape.mark240, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33397,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36205,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 28), (blockIndex 241), ByShape.mark28, ByShape.mark241, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33398,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36206,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 28), (blockIndex 242), ByShape.mark28, ByShape.mark242, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33403,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36208,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1792
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1824


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 243), ByShape.mark28, ByShape.mark243, ByShape.template118, [
      (EN.Certificate.SharedKeys.v33400,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
      (EN.Certificate.SharedKeys.v36178,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 28), (blockIndex 244), ByShape.mark28, ByShape.mark244, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33401,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36185,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 28), (blockIndex 245), ByShape.mark28, ByShape.mark245, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33402,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36192,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 28), (blockIndex 246), ByShape.mark28, ByShape.mark246, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33413,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36210,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 28), (blockIndex 247), ByShape.mark28, ByShape.mark247, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33419,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36212,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 28), (blockIndex 248), ByShape.mark28, ByShape.mark248, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33389,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36201,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 28), (blockIndex 249), ByShape.mark28, ByShape.mark249, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33398,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36206,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 28), (blockIndex 250), ByShape.mark28, ByShape.mark250, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33379,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36172,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 28), (blockIndex 251), ByShape.mark28, ByShape.mark251, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33424,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36214,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 28), (blockIndex 252), ByShape.mark28, ByShape.mark252, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33422,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36187,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 28), (blockIndex 253), ByShape.mark28, ByShape.mark253, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33421,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36180,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 28), (blockIndex 254), ByShape.mark28, ByShape.mark254, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33423,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36195,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 28), (blockIndex 255), ByShape.mark28, ByShape.mark255, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33945,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36241,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 28), (blockIndex 256), ByShape.mark28, ByShape.mark256, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33954,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36245,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 28), (blockIndex 257), ByShape.mark28, ByShape.mark257, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33934,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36222,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 28), (blockIndex 258), ByShape.mark28, ByShape.mark258, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33948,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v36243,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 28), (blockIndex 259), ByShape.mark28, ByShape.mark259, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33956,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36247,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 28), (blockIndex 260), ByShape.mark28, ByShape.mark260, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33938,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v36224,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 28), (blockIndex 261), ByShape.mark28, ByShape.mark261, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33961,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36249,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 28), (blockIndex 262), ByShape.mark28, ByShape.mark262, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33958,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36230,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 28), (blockIndex 263), ByShape.mark28, ByShape.mark263, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33959,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36232,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 28), (blockIndex 264), ByShape.mark28, ByShape.mark264, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33960,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36237,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 29), (blockIndex 29), ByShape.mark29, ByShape.mark29, ByShape.template95, [
       (EN.Certificate.SharedKeys.v17548,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v25429,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove339)]⟩,
     ⟨(blockIndex 29), (blockIndex 32), ByShape.mark29, ByShape.mark32, ByShape.template95, [
       (EN.Certificate.SharedKeys.v17550,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v25434,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove339)]⟩,
     ⟨(blockIndex 29), (blockIndex 33), ByShape.mark29, ByShape.mark33, ByShape.template95, [
       (EN.Certificate.SharedKeys.v17551,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v25436,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove339)]⟩,
     ⟨(blockIndex 29), (blockIndex 47), ByShape.mark29, ByShape.mark47, ByShape.template96, [
       (EN.Certificate.SharedKeys.v19942,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v27935,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove346)]⟩,
     ⟨(blockIndex 29), (blockIndex 49), ByShape.mark29, ByShape.mark49, ByShape.template96, [
       (EN.Certificate.SharedKeys.v19946,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v27942,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove347)]⟩,
     ⟨(blockIndex 29), (blockIndex 51), ByShape.mark29, ByShape.mark51, ByShape.template96, [
       (EN.Certificate.SharedKeys.v19944,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v27939,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove347)]⟩,
     ⟨(blockIndex 29), (blockIndex 52), ByShape.mark29, ByShape.mark52, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20156,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v29083,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 29), (blockIndex 53), ByShape.mark29, ByShape.mark53, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20160,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29084,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 29), (blockIndex 54), ByShape.mark29, ByShape.mark54, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20139,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v29085,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 29), (blockIndex 55), ByShape.mark29, ByShape.mark55, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20152,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29088,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1824
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1856


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 56), ByShape.mark29, ByShape.mark56, ByShape.template97, [
      (EN.Certificate.SharedKeys.v20145,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove125),
      (EN.Certificate.SharedKeys.v29086,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 29), (blockIndex 57), ByShape.mark29, ByShape.mark57, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20161,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v29090,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 29), (blockIndex 58), ByShape.mark29, ByShape.mark58, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20162,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v29089,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 29), (blockIndex 59), ByShape.mark29, ByShape.mark59, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20472,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v29359,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 29), (blockIndex 60), ByShape.mark29, ByShape.mark60, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20479,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29360,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 29), (blockIndex 61), ByShape.mark29, ByShape.mark61, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20465,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v29348,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 29), (blockIndex 62), ByShape.mark29, ByShape.mark62, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20480,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v29361,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 29), (blockIndex 63), ByShape.mark29, ByShape.mark63, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20483,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v29364,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 29), (blockIndex 64), ByShape.mark29, ByShape.mark64, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20481,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v29362,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 29), (blockIndex 65), ByShape.mark29, ByShape.mark65, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20485,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v29366,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 29), (blockIndex 66), ByShape.mark29, ByShape.mark66, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20484,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v29365,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 29), (blockIndex 78), ByShape.mark29, ByShape.mark78, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20137,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29111,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 29), (blockIndex 79), ByShape.mark29, ByShape.mark79, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20149,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29123,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 29), (blockIndex 80), ByShape.mark29, ByShape.mark80, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20143,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29117,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 29), (blockIndex 81), ByShape.mark29, ByShape.mark81, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20150,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29096,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 29), (blockIndex 82), ByShape.mark29, ByShape.mark82, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20152,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29104,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 29), (blockIndex 83), ByShape.mark29, ByShape.mark83, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20153,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29125,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 29), (blockIndex 84), ByShape.mark29, ByShape.mark84, ByShape.template99, [
       (EN.Certificate.SharedKeys.v20154,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29124,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove367)]⟩,
     ⟨(blockIndex 29), (blockIndex 86), ByShape.mark29, ByShape.mark86, ByShape.template100, [
       (EN.Certificate.SharedKeys.v19950,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v27957,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove371)]⟩,
     ⟨(blockIndex 29), (blockIndex 91), ByShape.mark29, ByShape.mark91, ByShape.template100, [
       (EN.Certificate.SharedKeys.v19951,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v27958,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove371)]⟩,
     ⟨(blockIndex 29), (blockIndex 92), ByShape.mark29, ByShape.mark92, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20488,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29387,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 29), (blockIndex 93), ByShape.mark29, ByShape.mark93, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20496,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v29399,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 29), (blockIndex 94), ByShape.mark29, ByShape.mark94, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20492,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29393,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 29), (blockIndex 95), ByShape.mark29, ByShape.mark95, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20475,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29372,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 29), (blockIndex 96), ByShape.mark29, ByShape.mark96, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20483,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v29380,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 29), (blockIndex 97), ByShape.mark29, ByShape.mark97, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20468,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29353,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 29), (blockIndex 98), ByShape.mark29, ByShape.mark98, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20498,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29401,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 29), (blockIndex 99), ByShape.mark29, ByShape.mark99, ByShape.template101, [
       (EN.Certificate.SharedKeys.v20497,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29400,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove373)]⟩,
     ⟨(blockIndex 29), (blockIndex 100), ByShape.mark29, ByShape.mark100, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23649,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v33306,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 29), (blockIndex 101), ByShape.mark29, ByShape.mark101, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23656,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v33316,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 29), (blockIndex 102), ByShape.mark29, ByShape.mark102, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23651,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v33309,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove384)]⟩,
     ⟨(blockIndex 29), (blockIndex 103), ByShape.mark29, ByShape.mark103, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23658,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v33318,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1856
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1888


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 104), ByShape.mark29, ByShape.mark104, ByShape.template102, [
      (EN.Certificate.SharedKeys.v23659,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove161),
      (EN.Certificate.SharedKeys.v33322,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 29), (blockIndex 105), ByShape.mark29, ByShape.mark105, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23660,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v33319,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 29), (blockIndex 106), ByShape.mark29, ByShape.mark106, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23661,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v33320,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 29), (blockIndex 107), ByShape.mark29, ByShape.mark107, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23778,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v33386,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 29), (blockIndex 108), ByShape.mark29, ByShape.mark108, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23785,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33396,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 29), (blockIndex 109), ByShape.mark29, ByShape.mark109, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23778,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v33376,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 29), (blockIndex 110), ByShape.mark29, ByShape.mark110, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23786,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v33397,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 29), (blockIndex 111), ByShape.mark29, ByShape.mark111, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23788,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v33399,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 29), (blockIndex 112), ByShape.mark29, ByShape.mark112, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23789,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v33403,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 29), (blockIndex 113), ByShape.mark29, ByShape.mark113, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23789,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v33400,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 29), (blockIndex 114), ByShape.mark29, ByShape.mark114, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23790,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v33401,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 29), (blockIndex 115), ByShape.mark29, ByShape.mark115, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23792,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33413,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 29), (blockIndex 116), ByShape.mark29, ByShape.mark116, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23796,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33420,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 29), (blockIndex 117), ByShape.mark29, ByShape.mark117, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23780,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33389,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 29), (blockIndex 118), ByShape.mark29, ByShape.mark118, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23788,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33406,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 29), (blockIndex 119), ByShape.mark29, ByShape.mark119, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23780,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33379,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 29), (blockIndex 120), ByShape.mark29, ByShape.mark120, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23797,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33424,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 29), (blockIndex 121), ByShape.mark29, ByShape.mark121, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23798,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33422,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 29), (blockIndex 122), ByShape.mark29, ByShape.mark122, ByShape.template104, [
       (EN.Certificate.SharedKeys.v23797,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33421,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove388)]⟩,
     ⟨(blockIndex 29), (blockIndex 123), ByShape.mark29, ByShape.mark123, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23966,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33945,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 29), (blockIndex 124), ByShape.mark29, ByShape.mark124, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23973,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33955,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 29), (blockIndex 125), ByShape.mark29, ByShape.mark125, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23958,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33934,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 29), (blockIndex 126), ByShape.mark29, ByShape.mark126, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23968,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v33948,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove390)]⟩,
     ⟨(blockIndex 29), (blockIndex 127), ByShape.mark29, ByShape.mark127, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23975,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33957,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 29), (blockIndex 128), ByShape.mark29, ByShape.mark128, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23961,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v33938,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove390)]⟩,
     ⟨(blockIndex 29), (blockIndex 129), ByShape.mark29, ByShape.mark129, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23978,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33961,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 29), (blockIndex 130), ByShape.mark29, ByShape.mark130, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23976,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33958,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 29), (blockIndex 131), ByShape.mark29, ByShape.mark131, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23977,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33959,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 29), (blockIndex 143), ByShape.mark29, ByShape.mark143, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24897,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34935,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 29), (blockIndex 144), ByShape.mark29, ByShape.mark144, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24889,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34941,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 29), (blockIndex 145), ByShape.mark29, ByShape.mark145, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24904,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34929,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 29), (blockIndex 146), ByShape.mark29, ByShape.mark146, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24912,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34942,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove424)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1888
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1920


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 147), ByShape.mark29, ByShape.mark147, ByShape.template106, [
      (EN.Certificate.SharedKeys.v24911,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
      (EN.Certificate.SharedKeys.v34944,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 29), (blockIndex 148), ByShape.mark29, ByShape.mark148, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24915,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34947,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 29), (blockIndex 149), ByShape.mark29, ByShape.mark149, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24914,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34946,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 29), (blockIndex 150), ByShape.mark29, ByShape.mark150, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24922,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34949,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove428)]⟩,
     ⟨(blockIndex 29), (blockIndex 151), ByShape.mark29, ByShape.mark151, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24918,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34953,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 29), (blockIndex 152), ByShape.mark29, ByShape.mark152, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24900,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34937,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove428)]⟩,
     ⟨(blockIndex 29), (blockIndex 153), ByShape.mark29, ByShape.mark153, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24892,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34944,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 29), (blockIndex 154), ByShape.mark29, ByShape.mark154, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24907,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34931,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove428)]⟩,
     ⟨(blockIndex 29), (blockIndex 155), ByShape.mark29, ByShape.mark155, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24927,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34956,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove428)]⟩,
     ⟨(blockIndex 29), (blockIndex 156), ByShape.mark29, ByShape.mark156, ByShape.template107, [
       (EN.Certificate.SharedKeys.v24926,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v34955,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove428)]⟩,
     ⟨(blockIndex 29), (blockIndex 157), ByShape.mark29, ByShape.mark157, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25439,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35203,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove430)]⟩,
     ⟨(blockIndex 29), (blockIndex 158), ByShape.mark29, ByShape.mark158, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25431,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35209,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 29), (blockIndex 159), ByShape.mark29, ByShape.mark159, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25431,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v35196,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove430)]⟩,
     ⟨(blockIndex 29), (blockIndex 160), ByShape.mark29, ByShape.mark160, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25441,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v35205,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 29), (blockIndex 161), ByShape.mark29, ByShape.mark161, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25435,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v35211,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove430)]⟩,
     ⟨(blockIndex 29), (blockIndex 162), ByShape.mark29, ByShape.mark162, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25435,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v35199,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 29), (blockIndex 163), ByShape.mark29, ByShape.mark163, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25446,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35214,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove430)]⟩,
     ⟨(blockIndex 29), (blockIndex 164), ByShape.mark29, ByShape.mark164, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25447,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35213,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove430)]⟩,
     ⟨(blockIndex 29), (blockIndex 165), ByShape.mark29, ByShape.mark165, ByShape.template109, [
       (EN.Certificate.SharedKeys.v27767,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v35672,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove446)]⟩,
     ⟨(blockIndex 29), (blockIndex 170), ByShape.mark29, ByShape.mark170, ByShape.template109, [
       (EN.Certificate.SharedKeys.v27768,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v35678,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove449)]⟩,
     ⟨(blockIndex 29), (blockIndex 171), ByShape.mark29, ByShape.mark171, ByShape.template109, [
       (EN.Certificate.SharedKeys.v27772,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v35680,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove446)]⟩,
     ⟨(blockIndex 29), (blockIndex 172), ByShape.mark29, ByShape.mark172, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27945,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v35693,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove451)]⟩,
     ⟨(blockIndex 29), (blockIndex 173), ByShape.mark29, ByShape.mark173, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27936,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v35700,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 29), (blockIndex 174), ByShape.mark29, ByShape.mark174, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27937,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v35686,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove451)]⟩,
     ⟨(blockIndex 29), (blockIndex 175), ByShape.mark29, ByShape.mark175, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27946,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v35704,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove451)]⟩,
     ⟨(blockIndex 29), (blockIndex 176), ByShape.mark29, ByShape.mark176, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27949,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v35706,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove451)]⟩,
     ⟨(blockIndex 29), (blockIndex 177), ByShape.mark29, ByShape.mark177, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27948,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v35707,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove451)]⟩,
     ⟨(blockIndex 29), (blockIndex 178), ByShape.mark29, ByShape.mark178, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27947,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v35701,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove451)]⟩,
     ⟨(blockIndex 29), (blockIndex 179), ByShape.mark29, ByShape.mark179, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27951,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v35703,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove451)]⟩,
     ⟨(blockIndex 29), (blockIndex 180), ByShape.mark29, ByShape.mark180, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29093,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35882,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove455)]⟩,
     ⟨(blockIndex 29), (blockIndex 181), ByShape.mark29, ByShape.mark181, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29084,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35888,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 29), (blockIndex 182), ByShape.mark29, ByShape.mark182, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29102,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35890,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove455)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1920
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1952


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 183), ByShape.mark29, ByShape.mark183, ByShape.template111, [
      (EN.Certificate.SharedKeys.v29104,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
      (EN.Certificate.SharedKeys.v35892,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove455)]⟩,
     ⟨(blockIndex 29), (blockIndex 184), ByShape.mark29, ByShape.mark184, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29103,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35889,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove455)]⟩,
     ⟨(blockIndex 29), (blockIndex 185), ByShape.mark29, ByShape.mark185, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29107,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35893,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove455)]⟩,
     ⟨(blockIndex 29), (blockIndex 186), ByShape.mark29, ByShape.mark186, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29106,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35890,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove457)]⟩,
     ⟨(blockIndex 29), (blockIndex 187), ByShape.mark29, ByShape.mark187, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29108,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35892,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove457)]⟩,
     ⟨(blockIndex 29), (blockIndex 188), ByShape.mark29, ByShape.mark188, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29369,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35919,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 29), (blockIndex 189), ByShape.mark29, ByShape.mark189, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29360,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35927,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 29), (blockIndex 190), ByShape.mark29, ByShape.mark190, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29350,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35911,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 29), (blockIndex 191), ByShape.mark29, ByShape.mark191, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29378,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35932,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 29), (blockIndex 192), ByShape.mark29, ByShape.mark192, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29380,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35934,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 29), (blockIndex 193), ByShape.mark29, ByShape.mark193, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29379,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35928,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 29), (blockIndex 194), ByShape.mark29, ByShape.mark194, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29383,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35935,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 29), (blockIndex 195), ByShape.mark29, ByShape.mark195, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29382,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35929,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 29), (blockIndex 196), ByShape.mark29, ByShape.mark196, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29384,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35931,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 29), (blockIndex 199), ByShape.mark29, ByShape.mark199, ByShape.template113, [
       (EN.Certificate.SharedKeys.v27776,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove257),
       (EN.Certificate.SharedKeys.v35674,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove486)]⟩,
     ⟨(blockIndex 29), (blockIndex 203), ByShape.mark29, ByShape.mark203, ByShape.template113, [
       (EN.Certificate.SharedKeys.v27781,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove257),
       (EN.Certificate.SharedKeys.v35683,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove488)]⟩,
     ⟨(blockIndex 29), (blockIndex 204), ByShape.mark29, ByShape.mark204, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29112,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35899,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove490)]⟩,
     ⟨(blockIndex 29), (blockIndex 205), ByShape.mark29, ByShape.mark205, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29123,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35904,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove489)]⟩,
     ⟨(blockIndex 29), (blockIndex 206), ByShape.mark29, ByShape.mark206, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29118,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35896,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove490)]⟩,
     ⟨(blockIndex 29), (blockIndex 207), ByShape.mark29, ByShape.mark207, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29097,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35885,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove490)]⟩,
     ⟨(blockIndex 29), (blockIndex 208), ByShape.mark29, ByShape.mark208, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29088,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35892,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove489)]⟩,
     ⟨(blockIndex 29), (blockIndex 209), ByShape.mark29, ByShape.mark209, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29129,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35907,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove490)]⟩,
     ⟨(blockIndex 29), (blockIndex 210), ByShape.mark29, ByShape.mark210, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29128,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35901,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove492)]⟩,
     ⟨(blockIndex 29), (blockIndex 211), ByShape.mark29, ByShape.mark211, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29130,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v35906,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove490)]⟩,
     ⟨(blockIndex 29), (blockIndex 212), ByShape.mark29, ByShape.mark212, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27954,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v35720,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove496)]⟩,
     ⟨(blockIndex 29), (blockIndex 213), ByShape.mark29, ByShape.mark213, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27957,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v35723,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩,
     ⟨(blockIndex 29), (blockIndex 214), ByShape.mark29, ByShape.mark214, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27948,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v35697,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove496)]⟩,
     ⟨(blockIndex 29), (blockIndex 215), ByShape.mark29, ByShape.mark215, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27942,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove263),
       (EN.Certificate.SharedKeys.v35706,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩,
     ⟨(blockIndex 29), (blockIndex 216), ByShape.mark29, ByShape.mark216, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27940,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v35690,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove496)]⟩,
     ⟨(blockIndex 29), (blockIndex 217), ByShape.mark29, ByShape.mark217, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27962,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v35724,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove496)]⟩,
     ⟨(blockIndex 29), (blockIndex 218), ByShape.mark29, ByShape.mark218, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27959,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove263),
       (EN.Certificate.SharedKeys.v35711,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove496)]⟩,
     ⟨(blockIndex 29), (blockIndex 219), ByShape.mark29, ByShape.mark219, ByShape.template115, [
       (EN.Certificate.SharedKeys.v27963,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v35717,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove495)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1952
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1984


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 220), ByShape.mark29, ByShape.mark220, ByShape.template116, [
      (EN.Certificate.SharedKeys.v29388,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
      (EN.Certificate.SharedKeys.v35954,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove498)]⟩,
     ⟨(blockIndex 29), (blockIndex 221), ByShape.mark29, ByShape.mark221, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29399,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35957,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 29), (blockIndex 222), ByShape.mark29, ByShape.mark222, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29394,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35940,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove498)]⟩,
     ⟨(blockIndex 29), (blockIndex 223), ByShape.mark29, ByShape.mark223, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29373,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35924,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove498)]⟩,
     ⟨(blockIndex 29), (blockIndex 224), ByShape.mark29, ByShape.mark224, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29364,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35934,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 29), (blockIndex 225), ByShape.mark29, ByShape.mark225, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29354,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35916,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove498)]⟩,
     ⟨(blockIndex 29), (blockIndex 226), ByShape.mark29, ByShape.mark226, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29405,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35958,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove498)]⟩,
     ⟨(blockIndex 29), (blockIndex 227), ByShape.mark29, ByShape.mark227, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29404,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35945,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove498)]⟩,
     ⟨(blockIndex 29), (blockIndex 228), ByShape.mark29, ByShape.mark228, ByShape.template116, [
       (EN.Certificate.SharedKeys.v29406,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v35951,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove497)]⟩,
     ⟨(blockIndex 29), (blockIndex 229), ByShape.mark29, ByShape.mark229, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33307,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36155,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove513)]⟩,
     ⟨(blockIndex 29), (blockIndex 230), ByShape.mark29, ByShape.mark230, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33316,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36160,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 29), (blockIndex 231), ByShape.mark29, ByShape.mark231, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33310,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v36157,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove515)]⟩,
     ⟨(blockIndex 29), (blockIndex 232), ByShape.mark29, ByShape.mark232, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33318,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v36162,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove513)]⟩,
     ⟨(blockIndex 29), (blockIndex 233), ByShape.mark29, ByShape.mark233, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33328,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36163,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove513)]⟩,
     ⟨(blockIndex 29), (blockIndex 234), ByShape.mark29, ByShape.mark234, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33325,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36144,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove513)]⟩,
     ⟨(blockIndex 29), (blockIndex 235), ByShape.mark29, ByShape.mark235, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33326,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36146,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove515)]⟩,
     ⟨(blockIndex 29), (blockIndex 236), ByShape.mark29, ByShape.mark236, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33327,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36152,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 29), (blockIndex 237), ByShape.mark29, ByShape.mark237, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33387,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36199,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove517)]⟩,
     ⟨(blockIndex 29), (blockIndex 238), ByShape.mark29, ByShape.mark238, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33396,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36204,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 29), (blockIndex 239), ByShape.mark29, ByShape.mark239, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33377,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36170,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove517)]⟩,
     ⟨(blockIndex 29), (blockIndex 240), ByShape.mark29, ByShape.mark240, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33405,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36205,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove517)]⟩,
     ⟨(blockIndex 29), (blockIndex 241), ByShape.mark29, ByShape.mark241, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33406,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36207,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove517)]⟩,
     ⟨(blockIndex 29), (blockIndex 242), ByShape.mark29, ByShape.mark242, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33411,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36208,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove517)]⟩,
     ⟨(blockIndex 29), (blockIndex 243), ByShape.mark29, ByShape.mark243, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33408,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36178,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove517)]⟩,
     ⟨(blockIndex 29), (blockIndex 244), ByShape.mark29, ByShape.mark244, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33409,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36185,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove517)]⟩,
     ⟨(blockIndex 29), (blockIndex 245), ByShape.mark29, ByShape.mark245, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33410,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36193,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 29), (blockIndex 246), ByShape.mark29, ByShape.mark246, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33414,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36210,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove523)]⟩,
     ⟨(blockIndex 29), (blockIndex 247), ByShape.mark29, ByShape.mark247, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33420,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36213,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 29), (blockIndex 248), ByShape.mark29, ByShape.mark248, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33390,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36201,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove523)]⟩,
     ⟨(blockIndex 29), (blockIndex 249), ByShape.mark29, ByShape.mark249, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33399,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36207,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 29), (blockIndex 250), ByShape.mark29, ByShape.mark250, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33380,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36172,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove523)]⟩,
     ⟨(blockIndex 29), (blockIndex 251), ByShape.mark29, ByShape.mark251, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33429,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36214,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove523)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1984
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2016


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 252), ByShape.mark29, ByShape.mark252, ByShape.template119, [
      (EN.Certificate.SharedKeys.v33427,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
      (EN.Certificate.SharedKeys.v36187,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove523)]⟩,
     ⟨(blockIndex 29), (blockIndex 253), ByShape.mark29, ByShape.mark253, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33426,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36180,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove523)]⟩,
     ⟨(blockIndex 29), (blockIndex 254), ByShape.mark29, ByShape.mark254, ByShape.template119, [
       (EN.Certificate.SharedKeys.v33428,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v36196,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 29), (blockIndex 255), ByShape.mark29, ByShape.mark255, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33946,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36241,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 29), (blockIndex 256), ByShape.mark29, ByShape.mark256, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33955,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36246,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 29), (blockIndex 257), ByShape.mark29, ByShape.mark257, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33935,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36222,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 29), (blockIndex 258), ByShape.mark29, ByShape.mark258, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33949,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v36243,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove527)]⟩,
     ⟨(blockIndex 29), (blockIndex 259), ByShape.mark29, ByShape.mark259, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33957,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v36248,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 29), (blockIndex 260), ByShape.mark29, ByShape.mark260, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33939,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v36224,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove527)]⟩,
     ⟨(blockIndex 29), (blockIndex 261), ByShape.mark29, ByShape.mark261, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33967,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36249,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 29), (blockIndex 262), ByShape.mark29, ByShape.mark262, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33964,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36230,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 29), (blockIndex 263), ByShape.mark29, ByShape.mark263, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33965,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36232,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove527)]⟩,
     ⟨(blockIndex 29), (blockIndex 264), ByShape.mark29, ByShape.mark264, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33966,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36238,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 33), (blockIndex 33), ByShape.mark33, ByShape.mark33, ByShape.template95, [
       (EN.Certificate.SharedKeys.v17552,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove104),
       (EN.Certificate.SharedKeys.v25448,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove339)]⟩,
     ⟨(blockIndex 33), (blockIndex 49), ByShape.mark33, ByShape.mark49, ByShape.template96, [
       (EN.Certificate.SharedKeys.v19951,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27962,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove346)]⟩,
     ⟨(blockIndex 33), (blockIndex 52), ByShape.mark33, ByShape.mark52, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20157,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29099,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 33), (blockIndex 53), ByShape.mark33, ByShape.mark53, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20161,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29107,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 33), (blockIndex 54), ByShape.mark33, ByShape.mark54, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20140,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29114,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 33), (blockIndex 55), ByShape.mark33, ByShape.mark55, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20153,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29129,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 33), (blockIndex 56), ByShape.mark33, ByShape.mark56, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20146,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29120,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 33), (blockIndex 57), ByShape.mark33, ByShape.mark57, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20163,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29134,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 33), (blockIndex 58), ByShape.mark33, ByShape.mark58, ByShape.template97, [
       (EN.Certificate.SharedKeys.v20164,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v29132,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove354)]⟩,
     ⟨(blockIndex 33), (blockIndex 59), ByShape.mark33, ByShape.mark59, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20477,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29375,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 33), (blockIndex 60), ByShape.mark33, ByShape.mark60, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20485,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29383,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 33), (blockIndex 61), ByShape.mark33, ByShape.mark61, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20470,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29356,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 33), (blockIndex 62), ByShape.mark33, ByShape.mark62, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20490,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29390,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 33), (blockIndex 63), ByShape.mark33, ByShape.mark63, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20498,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29405,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 33), (blockIndex 64), ByShape.mark33, ByShape.mark64, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20494,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29396,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 33), (blockIndex 65), ByShape.mark33, ByShape.mark65, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20501,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29410,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 33), (blockIndex 66), ByShape.mark33, ByShape.mark66, ByShape.template98, [
       (EN.Certificate.SharedKeys.v20500,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v29408,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove355)]⟩,
     ⟨(blockIndex 33), (blockIndex 100), ByShape.mark33, ByShape.mark100, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23652,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v33314,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 33), (blockIndex 101), ByShape.mark33, ByShape.mark101, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23659,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v33328,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2016
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2048


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 104), ByShape.mark33, ByShape.mark104, ByShape.template102, [
      (EN.Certificate.SharedKeys.v23662,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove160),
      (EN.Certificate.SharedKeys.v33335,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 33), (blockIndex 105), ByShape.mark33, ByShape.mark105, ByShape.template102, [
       (EN.Certificate.SharedKeys.v23663,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v33332,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove383)]⟩,
     ⟨(blockIndex 33), (blockIndex 107), ByShape.mark33, ByShape.mark107, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23781,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33394,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 33), (blockIndex 108), ByShape.mark33, ByShape.mark108, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23789,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33411,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 33), (blockIndex 109), ByShape.mark33, ByShape.mark109, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23782,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v33384,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 33), (blockIndex 110), ByShape.mark33, ByShape.mark110, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23793,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33418,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 33), (blockIndex 111), ByShape.mark33, ByShape.mark111, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23797,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33429,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 33), (blockIndex 112), ByShape.mark33, ByShape.mark112, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23799,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33439,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 33), (blockIndex 113), ByShape.mark33, ByShape.mark113, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23800,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33433,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 33), (blockIndex 114), ByShape.mark33, ByShape.mark114, ByShape.template103, [
       (EN.Certificate.SharedKeys.v23801,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v33436,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove385)]⟩,
     ⟨(blockIndex 33), (blockIndex 123), ByShape.mark33, ByShape.mark123, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23971,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33953,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 33), (blockIndex 124), ByShape.mark33, ByShape.mark124, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23978,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33967,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 33), (blockIndex 125), ByShape.mark33, ByShape.mark125, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23964,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33943,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 33), (blockIndex 129), ByShape.mark33, ByShape.mark129, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23982,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33974,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 33), (blockIndex 130), ByShape.mark33, ByShape.mark130, ByShape.template105, [
       (EN.Certificate.SharedKeys.v23981,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33971,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove389)]⟩,
     ⟨(blockIndex 33), (blockIndex 143), ByShape.mark33, ByShape.mark143, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24902,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34939,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 33), (blockIndex 144), ByShape.mark33, ByShape.mark144, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24894,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34947,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 33), (blockIndex 145), ByShape.mark33, ByShape.mark145, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24909,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34933,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 33), (blockIndex 146), ByShape.mark33, ByShape.mark146, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24924,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34951,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 33), (blockIndex 147), ByShape.mark33, ByShape.mark147, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24920,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34956,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 33), (blockIndex 148), ByShape.mark33, ByShape.mark148, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24930,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34960,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 33), (blockIndex 149), ByShape.mark33, ByShape.mark149, ByShape.template106, [
       (EN.Certificate.SharedKeys.v24929,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v34959,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 33), (blockIndex 157), ByShape.mark33, ByShape.mark157, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25442,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35207,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 33), (blockIndex 158), ByShape.mark33, ByShape.mark158, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25436,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35214,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 33), (blockIndex 159), ByShape.mark33, ByShape.mark159, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25436,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v35201,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 33), (blockIndex 163), ByShape.mark33, ByShape.mark163, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25448,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35218,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 33), (blockIndex 164), ByShape.mark33, ByShape.mark164, ByShape.template108, [
       (EN.Certificate.SharedKeys.v25449,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v35217,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 33), (blockIndex 165), ByShape.mark33, ByShape.mark165, ByShape.template109, [
       (EN.Certificate.SharedKeys.v27774,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v35675,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove447)]⟩,
     ⟨(blockIndex 33), (blockIndex 172), ByShape.mark33, ByShape.mark172, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27950,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v35698,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 33), (blockIndex 173), ByShape.mark33, ByShape.mark173, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27940,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v35707,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 33), (blockIndex 174), ByShape.mark33, ByShape.mark174, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27942,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v35691,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 33), (blockIndex 175), ByShape.mark33, ByShape.mark175, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27954,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v35721,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2048
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2080


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 176), ByShape.mark33, ByShape.mark176, ByShape.template110, [
      (EN.Certificate.SharedKeys.v27959,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove221),
      (EN.Certificate.SharedKeys.v35724,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 33), (blockIndex 177), ByShape.mark33, ByShape.mark177, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27961,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v35725,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 33), (blockIndex 178), ByShape.mark33, ByShape.mark178, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27957,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v35712,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 33), (blockIndex 179), ByShape.mark33, ByShape.mark179, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27963,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v35718,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 33), (blockIndex 180), ByShape.mark33, ByShape.mark180, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29099,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35886,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 33), (blockIndex 181), ByShape.mark33, ByShape.mark181, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29090,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35893,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 33), (blockIndex 182), ByShape.mark33, ByShape.mark182, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29114,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35902,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 33), (blockIndex 183), ByShape.mark33, ByShape.mark183, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29125,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35907,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 33), (blockIndex 184), ByShape.mark33, ByShape.mark184, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29120,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35897,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 33), (blockIndex 185), ByShape.mark33, ByShape.mark185, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29134,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35908,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 33), (blockIndex 186), ByShape.mark33, ByShape.mark186, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29132,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35902,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 33), (blockIndex 187), ByShape.mark33, ByShape.mark187, ByShape.template111, [
       (EN.Certificate.SharedKeys.v29135,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v35907,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 33), (blockIndex 188), ByShape.mark33, ByShape.mark188, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29375,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35925,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 33), (blockIndex 189), ByShape.mark33, ByShape.mark189, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29366,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35935,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 33), (blockIndex 190), ByShape.mark33, ByShape.mark190, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29356,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35917,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 33), (blockIndex 191), ByShape.mark33, ByShape.mark191, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29390,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35955,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 33), (blockIndex 192), ByShape.mark33, ByShape.mark192, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29401,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35958,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 33), (blockIndex 193), ByShape.mark33, ByShape.mark193, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29396,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35941,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 33), (blockIndex 194), ByShape.mark33, ByShape.mark194, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29410,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35959,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 33), (blockIndex 195), ByShape.mark33, ByShape.mark195, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29408,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35946,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 33), (blockIndex 196), ByShape.mark33, ByShape.mark196, ByShape.template112, [
       (EN.Certificate.SharedKeys.v29411,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v35952,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove458)]⟩,
     ⟨(blockIndex 33), (blockIndex 229), ByShape.mark33, ByShape.mark229, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33314,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36158,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 33), (blockIndex 230), ByShape.mark33, ByShape.mark230, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33322,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36163,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 33), (blockIndex 233), ByShape.mark33, ByShape.mark233, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33335,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36164,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 33), (blockIndex 234), ByShape.mark33, ByShape.mark234, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33332,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36147,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 33), (blockIndex 236), ByShape.mark33, ByShape.mark236, ByShape.template117, [
       (EN.Certificate.SharedKeys.v33334,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v36153,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove512)]⟩,
     ⟨(blockIndex 33), (blockIndex 237), ByShape.mark33, ByShape.mark237, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33394,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36202,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 33), (blockIndex 238), ByShape.mark33, ByShape.mark238, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33403,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36208,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 33), (blockIndex 239), ByShape.mark33, ByShape.mark239, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33384,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36173,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 33), (blockIndex 240), ByShape.mark33, ByShape.mark240, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33418,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36211,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 33), (blockIndex 241), ByShape.mark33, ByShape.mark241, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33424,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36214,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 33), (blockIndex 242), ByShape.mark33, ByShape.mark242, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33439,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36215,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2080
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2112


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 243), ByShape.mark33, ByShape.mark243, ByShape.template118, [
      (EN.Certificate.SharedKeys.v33433,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
      (EN.Certificate.SharedKeys.v36181,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 33), (blockIndex 244), ByShape.mark33, ByShape.mark244, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33436,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36188,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 33), (blockIndex 245), ByShape.mark33, ByShape.mark245, ByShape.template118, [
       (EN.Certificate.SharedKeys.v33438,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v36197,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove516)]⟩,
     ⟨(blockIndex 33), (blockIndex 255), ByShape.mark33, ByShape.mark255, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33953,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36244,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 33), (blockIndex 256), ByShape.mark33, ByShape.mark256, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33961,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36249,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 33), (blockIndex 257), ByShape.mark33, ByShape.mark257, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33943,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36225,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 33), (blockIndex 261), ByShape.mark33, ByShape.mark261, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33974,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36250,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 33), (blockIndex 262), ByShape.mark33, ByShape.mark262, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33971,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36233,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 33), (blockIndex 264), ByShape.mark33, ByShape.mark264, ByShape.template120, [
       (EN.Certificate.SharedKeys.v33973,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v36239,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 52), (blockIndex 52), ByShape.mark52, ByShape.mark52, ByShape.template121, [
       (EN.Certificate.SharedKeys.v20133,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v31627,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove356)]⟩,
     ⟨(blockIndex 52), (blockIndex 53), ByShape.mark52, ByShape.mark53, ByShape.template121, [
       (EN.Certificate.SharedKeys.v20134,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v31628,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove356)]⟩,
     ⟨(blockIndex 52), (blockIndex 54), ByShape.mark52, ByShape.mark54, ByShape.template121, [
       (EN.Certificate.SharedKeys.v20120,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v31629,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove356)]⟩,
     ⟨(blockIndex 52), (blockIndex 55), ByShape.mark52, ByShape.mark55, ByShape.template121, [
       (EN.Certificate.SharedKeys.v20125,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v31631,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove356)]⟩,
     ⟨(blockIndex 52), (blockIndex 56), ByShape.mark52, ByShape.mark56, ByShape.template121, [
       (EN.Certificate.SharedKeys.v20131,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v31630,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove357)]⟩,
     ⟨(blockIndex 52), (blockIndex 57), ByShape.mark52, ByShape.mark57, ByShape.template121, [
       (EN.Certificate.SharedKeys.v20126,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v31633,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove356)]⟩,
     ⟨(blockIndex 52), (blockIndex 58), ByShape.mark52, ByShape.mark58, ByShape.template121, [
       (EN.Certificate.SharedKeys.v20132,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v31632,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove357)]⟩,
     ⟨(blockIndex 52), (blockIndex 59), ByShape.mark52, ByShape.mark59, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21129,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31738,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 52), (blockIndex 60), ByShape.mark52, ByShape.mark60, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21130,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31739,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 52), (blockIndex 61), ByShape.mark52, ByShape.mark61, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21128,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31732,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 52), (blockIndex 62), ByShape.mark52, ByShape.mark62, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21105,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31740,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 52), (blockIndex 63), ByShape.mark52, ByShape.mark63, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21120,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31743,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 52), (blockIndex 64), ByShape.mark52, ByShape.mark64, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21113,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31741,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 52), (blockIndex 65), ByShape.mark52, ByShape.mark65, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21121,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v31746,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 52), (blockIndex 66), ByShape.mark52, ByShape.mark66, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21114,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v31744,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 52), (blockIndex 78), ByShape.mark52, ByShape.mark78, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28256,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v37205,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove375)]⟩,
     ⟨(blockIndex 52), (blockIndex 79), ByShape.mark52, ByShape.mark79, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28258,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v37207,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove375)]⟩,
     ⟨(blockIndex 52), (blockIndex 80), ByShape.mark52, ByShape.mark80, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28257,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v37206,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove375)]⟩,
     ⟨(blockIndex 52), (blockIndex 81), ByShape.mark52, ByShape.mark81, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28259,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37209,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove376)]⟩,
     ⟨(blockIndex 52), (blockIndex 82), ByShape.mark52, ByShape.mark82, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28261,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v37210,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove375)]⟩,
     ⟨(blockIndex 52), (blockIndex 83), ByShape.mark52, ByShape.mark83, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28262,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v37213,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove375)]⟩,
     ⟨(blockIndex 52), (blockIndex 84), ByShape.mark52, ByShape.mark84, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28263,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v37214,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove375)]⟩,
     ⟨(blockIndex 52), (blockIndex 92), ByShape.mark52, ByShape.mark92, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28567,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37295,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2112
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2144


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 93), ByShape.mark52, ByShape.mark93, ByShape.template124, [
      (EN.Certificate.SharedKeys.v28569,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
      (EN.Certificate.SharedKeys.v37296,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 52), (blockIndex 94), ByShape.mark52, ByShape.mark94, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28568,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37289,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 52), (blockIndex 95), ByShape.mark52, ByShape.mark95, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28537,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37265,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 52), (blockIndex 96), ByShape.mark52, ByShape.mark96, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28561,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37282,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 52), (blockIndex 97), ByShape.mark52, ByShape.mark97, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28546,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37255,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 52), (blockIndex 98), ByShape.mark52, ByShape.mark98, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28570,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37299,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 52), (blockIndex 99), ByShape.mark52, ByShape.mark99, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28572,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37297,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 52), (blockIndex 100), ByShape.mark52, ByShape.mark100, ByShape.template125, [
       (EN.Certificate.SharedKeys.v27435,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38274,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove392)]⟩,
     ⟨(blockIndex 52), (blockIndex 101), ByShape.mark52, ByShape.mark101, ByShape.template125, [
       (EN.Certificate.SharedKeys.v27439,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38276,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove392)]⟩,
     ⟨(blockIndex 52), (blockIndex 102), ByShape.mark52, ByShape.mark102, ByShape.template125, [
       (EN.Certificate.SharedKeys.v27425,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38259,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove391)]⟩,
     ⟨(blockIndex 52), (blockIndex 103), ByShape.mark52, ByShape.mark103, ByShape.template125, [
       (EN.Certificate.SharedKeys.v27437,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38275,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove391)]⟩,
     ⟨(blockIndex 52), (blockIndex 104), ByShape.mark52, ByShape.mark104, ByShape.template125, [
       (EN.Certificate.SharedKeys.v27423,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38258,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove392)]⟩,
     ⟨(blockIndex 52), (blockIndex 105), ByShape.mark52, ByShape.mark105, ByShape.template125, [
       (EN.Certificate.SharedKeys.v27432,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38278,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove392)]⟩,
     ⟨(blockIndex 52), (blockIndex 106), ByShape.mark52, ByShape.mark106, ByShape.template125, [
       (EN.Certificate.SharedKeys.v27436,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v38267,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove392)]⟩,
     ⟨(blockIndex 52), (blockIndex 107), ByShape.mark52, ByShape.mark107, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31342,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38886,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove393)]⟩,
     ⟨(blockIndex 52), (blockIndex 108), ByShape.mark52, ByShape.mark108, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31344,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38887,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove393)]⟩,
     ⟨(blockIndex 52), (blockIndex 109), ByShape.mark52, ByShape.mark109, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31343,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38876,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove393)]⟩,
     ⟨(blockIndex 52), (blockIndex 110), ByShape.mark52, ByShape.mark110, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31315,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38879,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove394)]⟩,
     ⟨(blockIndex 52), (blockIndex 111), ByShape.mark52, ByShape.mark111, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31322,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38889,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove393)]⟩,
     ⟨(blockIndex 52), (blockIndex 112), ByShape.mark52, ByShape.mark112, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31334,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38892,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove393)]⟩,
     ⟨(blockIndex 52), (blockIndex 113), ByShape.mark52, ByShape.mark113, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31335,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38890,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove393)]⟩,
     ⟨(blockIndex 52), (blockIndex 114), ByShape.mark52, ByShape.mark114, ByShape.template126, [
       (EN.Certificate.SharedKeys.v31345,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v38894,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove393)]⟩,
     ⟨(blockIndex 52), (blockIndex 115), ByShape.mark52, ByShape.mark115, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28527,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38377,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 52), (blockIndex 116), ByShape.mark52, ByShape.mark116, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28528,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38378,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 52), (blockIndex 117), ByShape.mark52, ByShape.mark117, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28485,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38357,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 52), (blockIndex 118), ByShape.mark52, ByShape.mark118, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28502,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38372,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 52), (blockIndex 119), ByShape.mark52, ByShape.mark119, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28494,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38357,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove397)]⟩,
     ⟨(blockIndex 52), (blockIndex 120), ByShape.mark52, ByShape.mark120, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28515,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38380,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 52), (blockIndex 121), ByShape.mark52, ByShape.mark121, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28520,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38379,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove396)]⟩,
     ⟨(blockIndex 52), (blockIndex 122), ByShape.mark52, ByShape.mark122, ByShape.template127, [
       (EN.Certificate.SharedKeys.v28529,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v38380,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove397)]⟩,
     ⟨(blockIndex 52), (blockIndex 123), ByShape.mark52, ByShape.mark123, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31467,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v39004,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 52), (blockIndex 124), ByShape.mark52, ByShape.mark124, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31468,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v39005,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2144
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2176


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 125), ByShape.mark52, ByShape.mark125, ByShape.template128, [
      (EN.Certificate.SharedKeys.v31464,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
      (EN.Certificate.SharedKeys.v38997,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 52), (blockIndex 126), ByShape.mark52, ByShape.mark126, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31415,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38970,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 52), (blockIndex 127), ByShape.mark52, ByShape.mark127, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31434,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38989,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 52), (blockIndex 128), ByShape.mark52, ByShape.mark128, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31425,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v38959,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 52), (blockIndex 129), ByShape.mark52, ByShape.mark129, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31455,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v39009,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 52), (blockIndex 130), ByShape.mark52, ByShape.mark130, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31449,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v39006,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 52), (blockIndex 131), ByShape.mark52, ByShape.mark131, ByShape.template128, [
       (EN.Certificate.SharedKeys.v31469,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v39007,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove400)]⟩,
     ⟨(blockIndex 52), (blockIndex 143), ByShape.mark52, ByShape.mark143, ByShape.template129, [
       (EN.Certificate.SharedKeys.v28272,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v37215,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 52), (blockIndex 144), ByShape.mark52, ByShape.mark144, ByShape.template129, [
       (EN.Certificate.SharedKeys.v28258,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v37207,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 52), (blockIndex 145), ByShape.mark52, ByShape.mark145, ByShape.template129, [
       (EN.Certificate.SharedKeys.v28266,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v37207,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 52), (blockIndex 147), ByShape.mark52, ByShape.mark147, ByShape.template129, [
       (EN.Certificate.SharedKeys.v28274,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v37218,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 52), (blockIndex 148), ByShape.mark52, ByShape.mark148, ByShape.template129, [
       (EN.Certificate.SharedKeys.v28273,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v37216,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 52), (blockIndex 149), ByShape.mark52, ByShape.mark149, ByShape.template129, [
       (EN.Certificate.SharedKeys.v28275,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v37219,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 52), (blockIndex 150), ByShape.mark52, ByShape.mark150, ByShape.template130, [
       (EN.Certificate.SharedKeys.v27443,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v38280,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove436)]⟩,
     ⟨(blockIndex 52), (blockIndex 151), ByShape.mark52, ByShape.mark151, ByShape.template130, [
       (EN.Certificate.SharedKeys.v27439,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v38276,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove437)]⟩,
     ⟨(blockIndex 52), (blockIndex 152), ByShape.mark52, ByShape.mark152, ByShape.template130, [
       (EN.Certificate.SharedKeys.v27427,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v38260,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove436)]⟩,
     ⟨(blockIndex 52), (blockIndex 153), ByShape.mark52, ByShape.mark153, ByShape.template130, [
       (EN.Certificate.SharedKeys.v27427,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v38260,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove437)]⟩,
     ⟨(blockIndex 52), (blockIndex 154), ByShape.mark52, ByShape.mark154, ByShape.template130, [
       (EN.Certificate.SharedKeys.v27434,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v38281,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove436)]⟩,
     ⟨(blockIndex 52), (blockIndex 156), ByShape.mark52, ByShape.mark156, ByShape.template130, [
       (EN.Certificate.SharedKeys.v27442,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v38269,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove437)]⟩,
     ⟨(blockIndex 52), (blockIndex 157), ByShape.mark52, ByShape.mark157, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31346,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38895,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove438)]⟩,
     ⟨(blockIndex 52), (blockIndex 158), ByShape.mark52, ByShape.mark158, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31344,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38887,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove438)]⟩,
     ⟨(blockIndex 52), (blockIndex 159), ByShape.mark52, ByShape.mark159, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31344,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v38877,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove438)]⟩,
     ⟨(blockIndex 52), (blockIndex 160), ByShape.mark52, ByShape.mark160, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31316,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38880,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 52), (blockIndex 161), ByShape.mark52, ByShape.mark161, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31336,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38899,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove438)]⟩,
     ⟨(blockIndex 52), (blockIndex 162), ByShape.mark52, ByShape.mark162, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31336,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v38897,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove438)]⟩,
     ⟨(blockIndex 52), (blockIndex 163), ByShape.mark52, ByShape.mark163, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31323,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38896,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 52), (blockIndex 164), ByShape.mark52, ByShape.mark164, ByShape.template131, [
       (EN.Certificate.SharedKeys.v31347,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v38901,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove438)]⟩,
     ⟨(blockIndex 52), (blockIndex 172), ByShape.mark52, ByShape.mark172, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28578,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37301,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 52), (blockIndex 173), ByShape.mark52, ByShape.mark173, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28569,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37296,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 52), (blockIndex 174), ByShape.mark52, ByShape.mark174, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28574,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37290,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 52), (blockIndex 175), ByShape.mark52, ByShape.mark175, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28539,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37266,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 52), (blockIndex 176), ByShape.mark52, ByShape.mark176, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28579,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37304,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2176
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2208


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 177), ByShape.mark52, ByShape.mark177, ByShape.template132, [
      (EN.Certificate.SharedKeys.v28563,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
      (EN.Certificate.SharedKeys.v37283,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 52), (blockIndex 178), ByShape.mark52, ByShape.mark178, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28548,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37256,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 52), (blockIndex 179), ByShape.mark52, ByShape.mark179, ByShape.template132, [
       (EN.Certificate.SharedKeys.v28581,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v37302,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 52), (blockIndex 180), ByShape.mark52, ByShape.mark180, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28530,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38382,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 52), (blockIndex 181), ByShape.mark52, ByShape.mark181, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28528,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38378,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 52), (blockIndex 182), ByShape.mark52, ByShape.mark182, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28486,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38358,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 52), (blockIndex 183), ByShape.mark52, ByShape.mark183, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28516,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38384,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 52), (blockIndex 184), ByShape.mark52, ByShape.mark184, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28521,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38383,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 52), (blockIndex 185), ByShape.mark52, ByShape.mark185, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28503,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38373,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 52), (blockIndex 186), ByShape.mark52, ByShape.mark186, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28495,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38358,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 52), (blockIndex 187), ByShape.mark52, ByShape.mark187, ByShape.template133, [
       (EN.Certificate.SharedKeys.v28531,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38384,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 52), (blockIndex 188), ByShape.mark52, ByShape.mark188, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31470,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v39011,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 52), (blockIndex 189), ByShape.mark52, ByShape.mark189, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31468,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v39005,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 52), (blockIndex 190), ByShape.mark52, ByShape.mark190, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31465,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38998,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 52), (blockIndex 191), ByShape.mark52, ByShape.mark191, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31416,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38971,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 52), (blockIndex 192), ByShape.mark52, ByShape.mark192, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31456,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v39015,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 52), (blockIndex 193), ByShape.mark52, ByShape.mark193, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31450,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v39012,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 52), (blockIndex 194), ByShape.mark52, ByShape.mark194, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31435,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38990,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 52), (blockIndex 195), ByShape.mark52, ByShape.mark195, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31426,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38960,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 52), (blockIndex 196), ByShape.mark52, ByShape.mark196, ByShape.template134, [
       (EN.Certificate.SharedKeys.v31471,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v39013,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 52), (blockIndex 204), ByShape.mark52, ByShape.mark204, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38252,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40990,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 52), (blockIndex 205), ByShape.mark52, ByShape.mark205, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38253,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40991,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 52), (blockIndex 206), ByShape.mark52, ByShape.mark206, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38251,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40960,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 52), (blockIndex 207), ByShape.mark52, ByShape.mark207, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38237,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40979,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 52), (blockIndex 208), ByShape.mark52, ByShape.mark208, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38243,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40984,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 52), (blockIndex 209), ByShape.mark52, ByShape.mark209, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38244,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v40985,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 52), (blockIndex 210), ByShape.mark52, ByShape.mark210, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38254,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40969,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove499)]⟩,
     ⟨(blockIndex 52), (blockIndex 211), ByShape.mark52, ByShape.mark211, ByShape.template135, [
       (EN.Certificate.SharedKeys.v38255,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v40970,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove500)]⟩,
     ⟨(blockIndex 52), (blockIndex 212), ByShape.mark52, ByShape.mark212, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32606,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39144,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 52), (blockIndex 213), ByShape.mark52, ByShape.mark213, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32609,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39147,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 52), (blockIndex 214), ByShape.mark52, ByShape.mark214, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32610,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39150,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 52), (blockIndex 215), ByShape.mark52, ByShape.mark215, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32607,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39145,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2208
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2240


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 216), ByShape.mark52, ByShape.mark216, ByShape.template136, [
      (EN.Certificate.SharedKeys.v32612,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
      (EN.Certificate.SharedKeys.v39149,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 52), (blockIndex 217), ByShape.mark52, ByShape.mark217, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32589,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39135,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 52), (blockIndex 218), ByShape.mark52, ByShape.mark218, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32598,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39125,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 52), (blockIndex 219), ByShape.mark52, ByShape.mark219, ByShape.template136, [
       (EN.Certificate.SharedKeys.v32608,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v39146,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove505)]⟩,
     ⟨(blockIndex 52), (blockIndex 220), ByShape.mark52, ByShape.mark220, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38350,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41067,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 52), (blockIndex 221), ByShape.mark52, ByShape.mark221, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38351,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41068,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 52), (blockIndex 222), ByShape.mark52, ByShape.mark222, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38341,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41013,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 52), (blockIndex 223), ByShape.mark52, ByShape.mark223, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38296,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41047,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 52), (blockIndex 224), ByShape.mark52, ByShape.mark224, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38315,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41053,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 52), (blockIndex 225), ByShape.mark52, ByShape.mark225, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38306,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41002,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 52), (blockIndex 226), ByShape.mark52, ByShape.mark226, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38330,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41062,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 52), (blockIndex 227), ByShape.mark52, ByShape.mark227, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38345,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41023,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 52), (blockIndex 228), ByShape.mark52, ByShape.mark228, ByShape.template137, [
       (EN.Certificate.SharedKeys.v38348,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v41032,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove508)]⟩,
     ⟨(blockIndex 52), (blockIndex 229), ByShape.mark52, ByShape.mark229, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32627,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39168,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 52), (blockIndex 230), ByShape.mark52, ByShape.mark230, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32609,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39147,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 52), (blockIndex 231), ByShape.mark52, ByShape.mark231, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32628,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39171,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 52), (blockIndex 232), ByShape.mark52, ByShape.mark232, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32592,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39138,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 52), (blockIndex 233), ByShape.mark52, ByShape.mark233, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32616,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39155,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 52), (blockIndex 234), ByShape.mark52, ByShape.mark234, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32630,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39170,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 52), (blockIndex 235), ByShape.mark52, ByShape.mark235, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32622,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39162,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 52), (blockIndex 236), ByShape.mark52, ByShape.mark236, ByShape.template138, [
       (EN.Certificate.SharedKeys.v32601,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v39128,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 52), (blockIndex 237), ByShape.mark52, ByShape.mark237, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38352,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41069,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 52), (blockIndex 238), ByShape.mark52, ByShape.mark238, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38351,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41068,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 52), (blockIndex 239), ByShape.mark52, ByShape.mark239, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38342,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41014,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 52), (blockIndex 240), ByShape.mark52, ByShape.mark240, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38297,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41048,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 52), (blockIndex 241), ByShape.mark52, ByShape.mark241, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38331,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41063,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 52), (blockIndex 242), ByShape.mark52, ByShape.mark242, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38316,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41054,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 52), (blockIndex 243), ByShape.mark52, ByShape.mark243, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38307,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41003,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 52), (blockIndex 244), ByShape.mark52, ByShape.mark244, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38349,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41033,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 52), (blockIndex 245), ByShape.mark52, ByShape.mark245, ByShape.template139, [
       (EN.Certificate.SharedKeys.v38346,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41024,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 52), (blockIndex 246), ByShape.mark52, ByShape.mark246, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37089,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40952,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 52), (blockIndex 247), ByShape.mark52, ByShape.mark247, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37090,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40953,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2240
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives2272


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 248), ByShape.mark52, ByShape.mark248, ByShape.template140, [
      (EN.Certificate.SharedKeys.v37060,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
      (EN.Certificate.SharedKeys.v40941,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 52), (blockIndex 249), ByShape.mark52, ByShape.mark249, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37068,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40946,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 52), (blockIndex 250), ByShape.mark52, ByShape.mark250, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37076,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40921,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 52), (blockIndex 251), ByShape.mark52, ByShape.mark251, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37070,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v40947,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove533)]⟩,
     ⟨(blockIndex 52), (blockIndex 252), ByShape.mark52, ByShape.mark252, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37078,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v40922,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove533)]⟩,
     ⟨(blockIndex 52), (blockIndex 253), ByShape.mark52, ByShape.mark253, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37086,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v40931,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 52), (blockIndex 254), ByShape.mark52, ByShape.mark254, ByShape.template140, [
       (EN.Certificate.SharedKeys.v37088,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v40932,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove533)]⟩,
     ⟨(blockIndex 52), (blockIndex 255), ByShape.mark52, ByShape.mark255, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38873,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41119,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 52), (blockIndex 256), ByShape.mark52, ByShape.mark256, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38874,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41120,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 52), (blockIndex 257), ByShape.mark52, ByShape.mark257, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38868,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41089,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 52), (blockIndex 258), ByShape.mark52, ByShape.mark258, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38838,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41108,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 52), (blockIndex 259), ByShape.mark52, ByShape.mark259, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38857,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41113,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 52), (blockIndex 260), ByShape.mark52, ByShape.mark260, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38848,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41081,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 52), (blockIndex 261), ByShape.mark52, ByShape.mark261, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38858,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v41114,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 52), (blockIndex 262), ByShape.mark52, ByShape.mark262, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38849,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v41082,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 52), (blockIndex 263), ByShape.mark52, ByShape.mark263, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38871,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v41098,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 52), (blockIndex 264), ByShape.mark52, ByShape.mark264, ByShape.template141, [
       (EN.Certificate.SharedKeys.v38872,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v41099,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 54), (blockIndex 54), ByShape.mark54, ByShape.mark54, ByShape.template121, [
       (EN.Certificate.SharedKeys.v20117,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v31635,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove356)]⟩,
     ⟨(blockIndex 54), (blockIndex 55), ByShape.mark54, ByShape.mark55, ByShape.template121, [
       (EN.Certificate.SharedKeys.v20118,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v31637,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove356)]⟩,
     ⟨(blockIndex 54), (blockIndex 56), ByShape.mark54, ByShape.mark56, ByShape.template121, [
       (EN.Certificate.SharedKeys.v20119,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v31636,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove357)]⟩,
     ⟨(blockIndex 54), (blockIndex 59), ByShape.mark54, ByShape.mark59, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21105,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31740,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 54), (blockIndex 61), ByShape.mark54, ByShape.mark61, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21104,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31733,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 54), (blockIndex 62), ByShape.mark54, ByShape.mark62, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21100,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31748,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 54), (blockIndex 63), ByShape.mark54, ByShape.mark63, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21102,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31751,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 54), (blockIndex 64), ByShape.mark54, ByShape.mark64, ByShape.template122, [
       (EN.Certificate.SharedKeys.v21101,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31749,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove359)]⟩,
     ⟨(blockIndex 54), (blockIndex 78), ByShape.mark54, ByShape.mark78, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28259,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37209,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove376)]⟩,
     ⟨(blockIndex 54), (blockIndex 79), ByShape.mark54, ByShape.mark79, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28261,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37210,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove376)]⟩,
     ⟨(blockIndex 54), (blockIndex 80), ByShape.mark54, ByShape.mark80, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28260,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37208,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove376)]⟩,
     ⟨(blockIndex 54), (blockIndex 83), ByShape.mark54, ByShape.mark83, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28262,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37213,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove376)]⟩,
     ⟨(blockIndex 54), (blockIndex 84), ByShape.mark54, ByShape.mark84, ByShape.template123, [
       (EN.Certificate.SharedKeys.v28264,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37211,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove376)]⟩,
     ⟨(blockIndex 54), (blockIndex 92), ByShape.mark54, ByShape.mark92, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28537,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37265,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩,
     ⟨(blockIndex 54), (blockIndex 93), ByShape.mark54, ByShape.mark93, ByShape.template124, [
       (EN.Certificate.SharedKeys.v28539,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37266,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove378)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives2272
end
end
end
