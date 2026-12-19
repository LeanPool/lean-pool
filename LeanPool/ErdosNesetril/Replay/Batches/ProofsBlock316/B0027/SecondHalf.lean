/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock316.B0027.FirstHalf

public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage000325
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block316
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block316.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block316.ActionData
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock316MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P034

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
section
section
section
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7488


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 89), (blockIndex 113), ByShape.mark89, ByShape.mark113, ByShape.template347, [
      (EN.Certificate.SharedKeys.v25721,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
      (EN.Certificate.SharedKeys.v26371,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 89), (blockIndex 114), ByShape.mark89, ByShape.mark114, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25719,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26375,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 89), (blockIndex 115), ByShape.mark89, ByShape.mark115, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26112,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27061,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 89), (blockIndex 116), ByShape.mark89, ByShape.mark116, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26129,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 89), (blockIndex 117), ByShape.mark89, ByShape.mark117, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26121,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27071,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 89), (blockIndex 118), ByShape.mark89, ByShape.mark118, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26136,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27088,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 89), (blockIndex 119), ByShape.mark89, ByShape.mark119, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26151,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27115,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 89), (blockIndex 120), ByShape.mark89, ByShape.mark120, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26142,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27095,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 89), (blockIndex 121), ByShape.mark89, ByShape.mark121, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26153,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27110,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 89), (blockIndex 122), ByShape.mark89, ByShape.mark122, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26152,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27106,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 89), (blockIndex 123), ByShape.mark89, ByShape.mark123, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26223,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27139,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 89), (blockIndex 124), ByShape.mark89, ByShape.mark124, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26250,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27158,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 89), (blockIndex 125), ByShape.mark89, ByShape.mark125, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26242,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27149,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 89), (blockIndex 126), ByShape.mark89, ByShape.mark126, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26257,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 89), (blockIndex 127), ByShape.mark89, ByShape.mark127, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26233,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27128,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 89), (blockIndex 128), ByShape.mark89, ByShape.mark128, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26272,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 89), (blockIndex 129), ByShape.mark89, ByShape.mark129, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26263,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 89), (blockIndex 130), ByShape.mark89, ByShape.mark130, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26274,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27188,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 89), (blockIndex 131), ByShape.mark89, ByShape.mark131, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26273,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27184,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 89), (blockIndex 154), ByShape.mark89, ByShape.mark154, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove360),
       (EN.Certificate.SharedKeys.v27329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 89), (blockIndex 155), ByShape.mark89, ByShape.mark155, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove359),
       (EN.Certificate.SharedKeys.v27325,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 89), (blockIndex 156), ByShape.mark89, ByShape.mark156, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24883,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove360),
       (EN.Certificate.SharedKeys.v27331,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 89), (blockIndex 157), ByShape.mark89, ByShape.mark157, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24938,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27343,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 89), (blockIndex 158), ByShape.mark89, ByShape.mark158, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24968,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 89), (blockIndex 159), ByShape.mark89, ByShape.mark159, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24955,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27351,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 89), (blockIndex 160), ByShape.mark89, ByShape.mark160, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24962,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 89), (blockIndex 161), ByShape.mark89, ByShape.mark161, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24947,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 89), (blockIndex 162), ByShape.mark89, ByShape.mark162, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24980,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27370,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 89), (blockIndex 163), ByShape.mark89, ByShape.mark163, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24973,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 89), (blockIndex 164), ByShape.mark89, ByShape.mark164, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27371,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 89), (blockIndex 169), ByShape.mark89, ByShape.mark169, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27634,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove371),
       (EN.Certificate.SharedKeys.v27964,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 89), (blockIndex 170), ByShape.mark89, ByShape.mark170, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27630,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove370),
       (EN.Certificate.SharedKeys.v27960,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove844)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7488
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7520


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 89), (blockIndex 171), ByShape.mark89, ByShape.mark171, ByShape.template352, [
      (EN.Certificate.SharedKeys.v27633,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove370),
      (EN.Certificate.SharedKeys.v27963,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove844)]⟩,
     ⟨(blockIndex 89), (blockIndex 172), ByShape.mark89, ByShape.mark172, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27985,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 89), (blockIndex 173), ByShape.mark89, ByShape.mark173, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27661,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 89), (blockIndex 174), ByShape.mark89, ByShape.mark174, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27668,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 89), (blockIndex 175), ByShape.mark89, ByShape.mark175, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27674,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28009,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 89), (blockIndex 176), ByShape.mark89, ByShape.mark176, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27975,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 89), (blockIndex 177), ByShape.mark89, ByShape.mark177, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27689,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28030,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 89), (blockIndex 178), ByShape.mark89, ByShape.mark178, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27679,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28020,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 89), (blockIndex 179), ByShape.mark89, ByShape.mark179, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27683,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28024,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 89), (blockIndex 180), ByShape.mark89, ByShape.mark180, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 89), (blockIndex 181), ByShape.mark89, ByShape.mark181, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28672,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 89), (blockIndex 182), ByShape.mark89, ByShape.mark182, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28680,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29376,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 89), (blockIndex 183), ByShape.mark89, ByShape.mark183, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28687,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 89), (blockIndex 184), ByShape.mark89, ByShape.mark184, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29412,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 89), (blockIndex 185), ByShape.mark89, ByShape.mark185, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28693,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 89), (blockIndex 186), ByShape.mark89, ByShape.mark186, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29402,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 89), (blockIndex 187), ByShape.mark89, ByShape.mark187, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29406,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 89), (blockIndex 188), ByShape.mark89, ByShape.mark188, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28729,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29435,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 89), (blockIndex 189), ByShape.mark89, ByShape.mark189, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29445,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 89), (blockIndex 190), ByShape.mark89, ByShape.mark190, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 89), (blockIndex 191), ByShape.mark89, ByShape.mark191, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28753,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29462,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 89), (blockIndex 192), ByShape.mark89, ByShape.mark192, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28719,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29424,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 89), (blockIndex 193), ByShape.mark89, ByShape.mark193, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28774,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29490,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 89), (blockIndex 194), ByShape.mark89, ByShape.mark194, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29475,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 89), (blockIndex 195), ByShape.mark89, ByShape.mark195, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29480,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 89), (blockIndex 196), ByShape.mark89, ByShape.mark196, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28768,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29484,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 89), (blockIndex 197), ByShape.mark89, ByShape.mark197, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27470,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28541,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 89), (blockIndex 198), ByShape.mark89, ByShape.mark198, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27491,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 89), (blockIndex 199), ByShape.mark89, ByShape.mark199, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27478,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28550,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 89), (blockIndex 200), ByShape.mark89, ByShape.mark200, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28565,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 89), (blockIndex 201), ByShape.mark89, ByShape.mark201, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27500,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 89), (blockIndex 202), ByShape.mark89, ByShape.mark202, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27501,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7520
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7552


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 89), (blockIndex 203), ByShape.mark89, ByShape.mark203, ByShape.template356, [
      (EN.Certificate.SharedKeys.v27502,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
      (EN.Certificate.SharedKeys.v28580,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 89), (blockIndex 204), ByShape.mark89, ByShape.mark204, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27561,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 89), (blockIndex 205), ByShape.mark89, ByShape.mark205, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27591,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28624,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 89), (blockIndex 206), ByShape.mark89, ByShape.mark206, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 89), (blockIndex 207), ByShape.mark89, ByShape.mark207, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28631,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 89), (blockIndex 208), ByShape.mark89, ByShape.mark208, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 89), (blockIndex 209), ByShape.mark89, ByShape.mark209, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 89), (blockIndex 210), ByShape.mark89, ByShape.mark210, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 89), (blockIndex 211), ByShape.mark89, ByShape.mark211, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28646,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 89), (blockIndex 212), ByShape.mark89, ByShape.mark212, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29212,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 89), (blockIndex 213), ByShape.mark89, ByShape.mark213, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29231,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 89), (blockIndex 214), ByShape.mark89, ByShape.mark214, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29222,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 89), (blockIndex 215), ByShape.mark89, ByShape.mark215, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27800,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 89), (blockIndex 216), ByShape.mark89, ByShape.mark216, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29266,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 89), (blockIndex 217), ByShape.mark89, ByShape.mark217, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29246,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 89), (blockIndex 218), ByShape.mark89, ByShape.mark218, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27806,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29257,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 89), (blockIndex 219), ByShape.mark89, ByShape.mark219, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27808,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29261,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 89), (blockIndex 220), ByShape.mark89, ByShape.mark220, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29290,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 89), (blockIndex 221), ByShape.mark89, ByShape.mark221, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27909,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29309,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 89), (blockIndex 222), ByShape.mark89, ByShape.mark222, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27894,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29300,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 89), (blockIndex 223), ByShape.mark89, ByShape.mark223, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27902,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 89), (blockIndex 224), ByShape.mark89, ByShape.mark224, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27885,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29279,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 89), (blockIndex 225), ByShape.mark89, ByShape.mark225, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27924,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29344,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 89), (blockIndex 226), ByShape.mark89, ByShape.mark226, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27915,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29324,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 89), (blockIndex 227), ByShape.mark89, ByShape.mark227, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27925,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29335,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 89), (blockIndex 228), ByShape.mark89, ByShape.mark228, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27926,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29339,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 89), (blockIndex 229), ByShape.mark89, ByShape.mark229, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v29998,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 89), (blockIndex 230), ByShape.mark89, ByShape.mark230, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29724,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 89), (blockIndex 231), ByShape.mark89, ByShape.mark231, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29716,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30014,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 89), (blockIndex 232), ByShape.mark89, ByShape.mark232, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29731,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 89), (blockIndex 233), ByShape.mark89, ByShape.mark233, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30022,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 89), (blockIndex 234), ByShape.mark89, ByShape.mark234, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30013,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1004)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7552
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7584


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 89), (blockIndex 235), ByShape.mark89, ByShape.mark235, ByShape.template360, [
      (EN.Certificate.SharedKeys.v29737,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
      (EN.Certificate.SharedKeys.v30006,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 89), (blockIndex 236), ByShape.mark89, ByShape.mark236, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30018,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 89), (blockIndex 237), ByShape.mark89, ByShape.mark237, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29773,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 89), (blockIndex 238), ByShape.mark89, ByShape.mark238, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30050,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 89), (blockIndex 239), ByShape.mark89, ByShape.mark239, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29782,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30057,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 89), (blockIndex 240), ByShape.mark89, ByShape.mark240, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30062,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 89), (blockIndex 241), ByShape.mark89, ByShape.mark241, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30030,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 89), (blockIndex 242), ByShape.mark89, ByShape.mark242, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30065,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 89), (blockIndex 243), ByShape.mark89, ByShape.mark243, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29808,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30056,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 89), (blockIndex 244), ByShape.mark89, ByShape.mark244, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30049,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 89), (blockIndex 245), ByShape.mark89, ByShape.mark245, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30061,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 89), (blockIndex 246), ByShape.mark89, ByShape.mark246, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29913,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30122,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 89), (blockIndex 247), ByShape.mark89, ByShape.mark247, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29929,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30133,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 89), (blockIndex 248), ByShape.mark89, ByShape.mark248, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29922,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30128,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 89), (blockIndex 249), ByShape.mark89, ByShape.mark249, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29934,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 89), (blockIndex 250), ByShape.mark89, ByShape.mark250, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29939,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30142,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 89), (blockIndex 251), ByShape.mark89, ByShape.mark251, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29913,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v30077,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 89), (blockIndex 252), ByShape.mark89, ByShape.mark252, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29929,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v30107,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 89), (blockIndex 253), ByShape.mark89, ByShape.mark253, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29922,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v30098,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 89), (blockIndex 254), ByShape.mark89, ByShape.mark254, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29934,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v30115,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 89), (blockIndex 255), ByShape.mark89, ByShape.mark255, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29959,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30213,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 89), (blockIndex 256), ByShape.mark89, ByShape.mark256, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29975,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30224,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 89), (blockIndex 257), ByShape.mark89, ByShape.mark257, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29968,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30219,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 89), (blockIndex 258), ByShape.mark89, ByShape.mark258, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29980,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30228,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 89), (blockIndex 259), ByShape.mark89, ByShape.mark259, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29948,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30156,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 89), (blockIndex 260), ByShape.mark89, ByShape.mark260, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29985,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30233,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 89), (blockIndex 261), ByShape.mark89, ByShape.mark261, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29959,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v30168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 89), (blockIndex 262), ByShape.mark89, ByShape.mark262, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29975,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v30198,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 89), (blockIndex 263), ByShape.mark89, ByShape.mark263, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29968,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v30189,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 89), (blockIndex 264), ByShape.mark89, ByShape.mark264, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29980,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v30206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 90), (blockIndex 90), ByShape.mark90, ByShape.mark90, ByShape.template344, [
       (EN.Certificate.SharedKeys.v19009,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v22943,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 90), (blockIndex 91), ByShape.mark90, ByShape.mark91, ByShape.template344, [
       (EN.Certificate.SharedKeys.v19012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v22947,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove743)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7584
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7616


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 90), (blockIndex 92), ByShape.mark90, ByShape.mark92, ByShape.template345, [
      (EN.Certificate.SharedKeys.v19149,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
      (EN.Certificate.SharedKeys.v23016,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 90), (blockIndex 93), ByShape.mark90, ByShape.mark93, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23043,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 90), (blockIndex 94), ByShape.mark90, ByShape.mark94, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19158,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 90), (blockIndex 95), ByShape.mark90, ByShape.mark95, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19179,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23050,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 90), (blockIndex 96), ByShape.mark90, ByShape.mark96, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23026,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 90), (blockIndex 97), ByShape.mark90, ByShape.mark97, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19189,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23062,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 90), (blockIndex 98), ByShape.mark90, ByShape.mark98, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19184,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23056,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 90), (blockIndex 99), ByShape.mark90, ByShape.mark99, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19190,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23064,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 90), (blockIndex 105), ByShape.mark90, ByShape.mark105, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25667,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26309,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 90), (blockIndex 106), ByShape.mark90, ByShape.mark106, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25662,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 90), (blockIndex 107), ByShape.mark90, ByShape.mark107, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26334,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 90), (blockIndex 108), ByShape.mark90, ByShape.mark108, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26343,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 90), (blockIndex 109), ByShape.mark90, ByShape.mark109, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26351,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 90), (blockIndex 110), ByShape.mark90, ByShape.mark110, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 90), (blockIndex 111), ByShape.mark90, ByShape.mark111, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26324,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 90), (blockIndex 112), ByShape.mark90, ByShape.mark112, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25718,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26378,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 90), (blockIndex 113), ByShape.mark90, ByShape.mark113, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25724,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26369,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 90), (blockIndex 114), ByShape.mark90, ByShape.mark114, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25720,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 90), (blockIndex 115), ByShape.mark90, ByShape.mark115, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26111,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27060,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 90), (blockIndex 116), ByShape.mark90, ByShape.mark116, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26128,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27079,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 90), (blockIndex 117), ByShape.mark90, ByShape.mark117, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26120,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27070,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 90), (blockIndex 118), ByShape.mark90, ByShape.mark118, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26135,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27087,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 90), (blockIndex 119), ByShape.mark90, ByShape.mark119, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26147,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27113,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 90), (blockIndex 120), ByShape.mark90, ByShape.mark120, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26141,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27094,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 90), (blockIndex 121), ByShape.mark90, ByShape.mark121, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26149,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27109,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 90), (blockIndex 122), ByShape.mark90, ByShape.mark122, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26148,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27105,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 90), (blockIndex 123), ByShape.mark90, ByShape.mark123, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26222,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27138,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 90), (blockIndex 124), ByShape.mark90, ByShape.mark124, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26249,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27157,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 90), (blockIndex 125), ByShape.mark90, ByShape.mark125, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26241,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27148,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 90), (blockIndex 126), ByShape.mark90, ByShape.mark126, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26256,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27165,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 90), (blockIndex 127), ByShape.mark90, ByShape.mark127, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26232,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27127,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 90), (blockIndex 128), ByShape.mark90, ByShape.mark128, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26268,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27191,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7616
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7648


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 90), (blockIndex 129), ByShape.mark90, ByShape.mark129, ByShape.template349, [
      (EN.Certificate.SharedKeys.v26262,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
      (EN.Certificate.SharedKeys.v27172,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 90), (blockIndex 130), ByShape.mark90, ByShape.mark130, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26270,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 90), (blockIndex 131), ByShape.mark90, ByShape.mark131, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26269,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27183,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 90), (blockIndex 155), ByShape.mark90, ByShape.mark155, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24874,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove360),
       (EN.Certificate.SharedKeys.v27324,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 90), (blockIndex 156), ByShape.mark90, ByShape.mark156, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove360),
       (EN.Certificate.SharedKeys.v27328,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 90), (blockIndex 157), ByShape.mark90, ByShape.mark157, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24937,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27342,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 90), (blockIndex 158), ByShape.mark90, ByShape.mark158, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24967,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 90), (blockIndex 159), ByShape.mark90, ByShape.mark159, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24954,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 90), (blockIndex 160), ByShape.mark90, ByShape.mark160, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24961,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27356,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 90), (blockIndex 161), ByShape.mark90, ByShape.mark161, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24946,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27344,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 90), (blockIndex 162), ByShape.mark90, ByShape.mark162, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24977,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 90), (blockIndex 163), ByShape.mark90, ByShape.mark163, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24972,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 90), (blockIndex 164), ByShape.mark90, ByShape.mark164, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24978,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 90), (blockIndex 170), ByShape.mark90, ByShape.mark170, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27628,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove371),
       (EN.Certificate.SharedKeys.v27958,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 90), (blockIndex 171), ByShape.mark90, ByShape.mark171, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27629,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove371),
       (EN.Certificate.SharedKeys.v27959,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 90), (blockIndex 172), ByShape.mark90, ByShape.mark172, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27983,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 90), (blockIndex 173), ByShape.mark90, ByShape.mark173, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27659,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27992,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 90), (blockIndex 174), ByShape.mark90, ByShape.mark174, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27666,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28000,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 90), (blockIndex 175), ByShape.mark90, ByShape.mark175, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27672,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 90), (blockIndex 176), ByShape.mark90, ByShape.mark176, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27973,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 90), (blockIndex 177), ByShape.mark90, ByShape.mark177, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27686,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28027,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 90), (blockIndex 178), ByShape.mark90, ByShape.mark178, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27677,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28018,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 90), (blockIndex 179), ByShape.mark90, ByShape.mark179, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27681,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28022,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 90), (blockIndex 180), ByShape.mark90, ByShape.mark180, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28661,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29355,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 90), (blockIndex 181), ByShape.mark90, ByShape.mark181, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28670,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29365,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 90), (blockIndex 182), ByShape.mark90, ByShape.mark182, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28678,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29374,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 90), (blockIndex 183), ByShape.mark90, ByShape.mark183, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28685,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 90), (blockIndex 184), ByShape.mark90, ByShape.mark184, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28705,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29409,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 90), (blockIndex 185), ByShape.mark90, ByShape.mark185, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28691,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29395,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 90), (blockIndex 186), ByShape.mark90, ByShape.mark186, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28696,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29400,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 90), (blockIndex 187), ByShape.mark90, ByShape.mark187, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29404,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 90), (blockIndex 188), ByShape.mark90, ByShape.mark188, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28727,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29433,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7648
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7680


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 90), (blockIndex 189), ByShape.mark90, ByShape.mark189, ByShape.template355, [
      (EN.Certificate.SharedKeys.v28736,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
      (EN.Certificate.SharedKeys.v29443,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 90), (blockIndex 190), ByShape.mark90, ByShape.mark190, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28744,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29452,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 90), (blockIndex 191), ByShape.mark90, ByShape.mark191, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29460,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 90), (blockIndex 192), ByShape.mark90, ByShape.mark192, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29422,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 90), (blockIndex 193), ByShape.mark90, ByShape.mark193, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28771,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29487,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 90), (blockIndex 194), ByShape.mark90, ByShape.mark194, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29473,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 90), (blockIndex 195), ByShape.mark90, ByShape.mark195, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29478,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 90), (blockIndex 196), ByShape.mark90, ByShape.mark196, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29482,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 90), (blockIndex 197), ByShape.mark90, ByShape.mark197, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27469,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28540,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 90), (blockIndex 198), ByShape.mark90, ByShape.mark198, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27490,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28557,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 90), (blockIndex 199), ByShape.mark90, ByShape.mark199, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27477,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28549,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 90), (blockIndex 200), ByShape.mark90, ByShape.mark200, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27484,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 90), (blockIndex 201), ByShape.mark90, ByShape.mark201, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27496,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 90), (blockIndex 202), ByShape.mark90, ByShape.mark202, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27497,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 90), (blockIndex 203), ByShape.mark90, ByShape.mark203, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 90), (blockIndex 204), ByShape.mark90, ByShape.mark204, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27560,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 90), (blockIndex 205), ByShape.mark90, ByShape.mark205, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27590,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28623,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 90), (blockIndex 206), ByShape.mark90, ByShape.mark206, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 90), (blockIndex 207), ByShape.mark90, ByShape.mark207, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28630,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 90), (blockIndex 208), ByShape.mark90, ByShape.mark208, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28596,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 90), (blockIndex 209), ByShape.mark90, ByShape.mark209, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27596,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28649,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 90), (blockIndex 210), ByShape.mark90, ByShape.mark210, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28641,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 90), (blockIndex 211), ByShape.mark90, ByShape.mark211, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28645,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 90), (blockIndex 212), ByShape.mark90, ByShape.mark212, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27784,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29211,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 90), (blockIndex 213), ByShape.mark90, ByShape.mark213, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27800,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29230,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 90), (blockIndex 214), ByShape.mark90, ByShape.mark214, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27792,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29221,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 90), (blockIndex 215), ByShape.mark90, ByShape.mark215, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27799,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29238,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 90), (blockIndex 216), ByShape.mark90, ByShape.mark216, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29264,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 90), (blockIndex 217), ByShape.mark90, ByShape.mark217, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27789,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29245,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 90), (blockIndex 218), ByShape.mark90, ByShape.mark218, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27801,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29256,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 90), (blockIndex 219), ByShape.mark90, ByShape.mark219, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29260,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 90), (blockIndex 220), ByShape.mark90, ByShape.mark220, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27874,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29289,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7680
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7712


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 90), (blockIndex 221), ByShape.mark90, ByShape.mark221, ByShape.template359, [
      (EN.Certificate.SharedKeys.v27908,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
      (EN.Certificate.SharedKeys.v29308,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 90), (blockIndex 222), ByShape.mark90, ByShape.mark222, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27893,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29299,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 90), (blockIndex 223), ByShape.mark90, ByShape.mark223, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27901,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29316,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 90), (blockIndex 224), ByShape.mark90, ByShape.mark224, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29278,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 90), (blockIndex 225), ByShape.mark90, ByShape.mark225, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27920,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29342,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 90), (blockIndex 226), ByShape.mark90, ByShape.mark226, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27914,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29323,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 90), (blockIndex 227), ByShape.mark90, ByShape.mark227, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27921,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29334,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 90), (blockIndex 228), ByShape.mark90, ByShape.mark228, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27922,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29338,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 90), (blockIndex 229), ByShape.mark90, ByShape.mark229, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29706,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v29996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 90), (blockIndex 230), ByShape.mark90, ByShape.mark230, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29723,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30005,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 90), (blockIndex 231), ByShape.mark90, ByShape.mark231, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 90), (blockIndex 232), ByShape.mark90, ByShape.mark232, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29730,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30017,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 90), (blockIndex 233), ByShape.mark90, ByShape.mark233, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29749,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30021,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 90), (blockIndex 234), ByShape.mark90, ByShape.mark234, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29741,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 90), (blockIndex 235), ByShape.mark90, ByShape.mark235, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29736,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30005,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 90), (blockIndex 236), ByShape.mark90, ByShape.mark236, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29745,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30017,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 90), (blockIndex 237), ByShape.mark90, ByShape.mark237, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29772,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30039,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 90), (blockIndex 238), ByShape.mark90, ByShape.mark238, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29789,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30048,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 90), (blockIndex 239), ByShape.mark90, ByShape.mark239, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29781,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30055,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 90), (blockIndex 240), ByShape.mark90, ByShape.mark240, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30060,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 90), (blockIndex 241), ByShape.mark90, ByShape.mark241, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30029,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 90), (blockIndex 242), ByShape.mark90, ByShape.mark242, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30064,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 90), (blockIndex 243), ByShape.mark90, ByShape.mark243, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29807,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30055,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 90), (blockIndex 244), ByShape.mark90, ByShape.mark244, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29802,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30048,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 90), (blockIndex 245), ByShape.mark90, ByShape.mark245, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29811,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30060,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 90), (blockIndex 246), ByShape.mark90, ByShape.mark246, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29912,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30121,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 90), (blockIndex 247), ByShape.mark90, ByShape.mark247, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29928,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30132,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 90), (blockIndex 248), ByShape.mark90, ByShape.mark248, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29921,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30127,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 90), (blockIndex 249), ByShape.mark90, ByShape.mark249, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29933,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30136,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 90), (blockIndex 250), ByShape.mark90, ByShape.mark250, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29937,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30140,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 90), (blockIndex 251), ByShape.mark90, ByShape.mark251, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29912,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v30076,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 90), (blockIndex 252), ByShape.mark90, ByShape.mark252, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29928,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v30106,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7712
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7744


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 90), (blockIndex 253), ByShape.mark90, ByShape.mark253, ByShape.template362, [
      (EN.Certificate.SharedKeys.v29921,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove512),
      (EN.Certificate.SharedKeys.v30097,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 90), (blockIndex 254), ByShape.mark90, ByShape.mark254, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29933,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v30114,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 90), (blockIndex 255), ByShape.mark90, ByShape.mark255, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29958,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30212,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 90), (blockIndex 256), ByShape.mark90, ByShape.mark256, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29974,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30223,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 90), (blockIndex 257), ByShape.mark90, ByShape.mark257, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29967,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30218,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 90), (blockIndex 258), ByShape.mark90, ByShape.mark258, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29979,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30227,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 90), (blockIndex 259), ByShape.mark90, ByShape.mark259, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29947,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30155,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 90), (blockIndex 260), ByShape.mark90, ByShape.mark260, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29983,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30231,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 90), (blockIndex 261), ByShape.mark90, ByShape.mark261, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29958,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v30167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 90), (blockIndex 262), ByShape.mark90, ByShape.mark262, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29974,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v30197,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 90), (blockIndex 263), ByShape.mark90, ByShape.mark263, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29967,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v30188,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 90), (blockIndex 264), ByShape.mark90, ByShape.mark264, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29979,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v30205,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 91), (blockIndex 91), ByShape.mark91, ByShape.mark91, ByShape.template344, [
       (EN.Certificate.SharedKeys.v19016,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v22954,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 91), (blockIndex 92), ByShape.mark91, ByShape.mark92, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19152,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23020,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 91), (blockIndex 93), ByShape.mark91, ByShape.mark93, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19176,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23047,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 91), (blockIndex 94), ByShape.mark91, ByShape.mark94, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23039,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 91), (blockIndex 95), ByShape.mark91, ByShape.mark95, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 91), (blockIndex 96), ByShape.mark91, ByShape.mark96, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23030,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 91), (blockIndex 97), ByShape.mark91, ByShape.mark97, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19194,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23069,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 91), (blockIndex 98), ByShape.mark91, ByShape.mark98, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23060,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 91), (blockIndex 99), ByShape.mark91, ByShape.mark99, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19196,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23074,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 91), (blockIndex 106), ByShape.mark91, ByShape.mark106, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25660,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26313,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 91), (blockIndex 107), ByShape.mark91, ByShape.mark107, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26335,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 91), (blockIndex 108), ByShape.mark91, ByShape.mark108, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26344,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 91), (blockIndex 109), ByShape.mark91, ByShape.mark109, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 91), (blockIndex 110), ByShape.mark91, ByShape.mark110, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 91), (blockIndex 111), ByShape.mark91, ByShape.mark111, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26325,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 91), (blockIndex 112), ByShape.mark91, ByShape.mark112, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25720,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 91), (blockIndex 113), ByShape.mark91, ByShape.mark113, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25724,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26370,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 91), (blockIndex 114), ByShape.mark91, ByShape.mark114, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25718,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26374,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 91), (blockIndex 115), ByShape.mark91, ByShape.mark115, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26115,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27062,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 91), (blockIndex 116), ByShape.mark91, ByShape.mark116, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26132,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27081,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7744
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7776


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 91), (blockIndex 117), ByShape.mark91, ByShape.mark117, ByShape.template348, [
      (EN.Certificate.SharedKeys.v26124,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
      (EN.Certificate.SharedKeys.v27072,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 91), (blockIndex 118), ByShape.mark91, ByShape.mark118, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26139,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27089,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 91), (blockIndex 119), ByShape.mark91, ByShape.mark119, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26154,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27116,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 91), (blockIndex 120), ByShape.mark91, ByShape.mark120, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26145,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27096,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 91), (blockIndex 121), ByShape.mark91, ByShape.mark121, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26159,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27111,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 91), (blockIndex 122), ByShape.mark91, ByShape.mark122, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26157,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27107,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 91), (blockIndex 123), ByShape.mark91, ByShape.mark123, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26226,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27140,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 91), (blockIndex 124), ByShape.mark91, ByShape.mark124, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26253,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27159,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 91), (blockIndex 125), ByShape.mark91, ByShape.mark125, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26245,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27150,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 91), (blockIndex 126), ByShape.mark91, ByShape.mark126, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26260,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 91), (blockIndex 127), ByShape.mark91, ByShape.mark127, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26236,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27129,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 91), (blockIndex 128), ByShape.mark91, ByShape.mark128, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26275,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27194,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 91), (blockIndex 129), ByShape.mark91, ByShape.mark129, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26266,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 91), (blockIndex 130), ByShape.mark91, ByShape.mark130, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26280,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27189,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 91), (blockIndex 131), ByShape.mark91, ByShape.mark131, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26278,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27185,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 91), (blockIndex 156), ByShape.mark91, ByShape.mark156, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24885,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v27335,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 91), (blockIndex 157), ByShape.mark91, ByShape.mark157, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24940,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 91), (blockIndex 158), ByShape.mark91, ByShape.mark158, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24970,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 91), (blockIndex 159), ByShape.mark91, ByShape.mark159, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24957,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 91), (blockIndex 160), ByShape.mark91, ByShape.mark160, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24964,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 91), (blockIndex 161), ByShape.mark91, ByShape.mark161, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24949,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 91), (blockIndex 162), ByShape.mark91, ByShape.mark162, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24982,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27372,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 91), (blockIndex 163), ByShape.mark91, ByShape.mark163, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24975,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 91), (blockIndex 164), ByShape.mark91, ByShape.mark164, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24984,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27372,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 91), (blockIndex 171), ByShape.mark91, ByShape.mark171, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27632,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove371),
       (EN.Certificate.SharedKeys.v27962,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 91), (blockIndex 172), ByShape.mark91, ByShape.mark172, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27984,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 91), (blockIndex 173), ByShape.mark91, ByShape.mark173, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27660,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27993,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 91), (blockIndex 174), ByShape.mark91, ByShape.mark174, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27667,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 91), (blockIndex 175), ByShape.mark91, ByShape.mark175, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27673,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28008,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 91), (blockIndex 176), ByShape.mark91, ByShape.mark176, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27974,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 91), (blockIndex 177), ByShape.mark91, ByShape.mark177, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27688,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28029,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 91), (blockIndex 178), ByShape.mark91, ByShape.mark178, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27678,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7776
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7808


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 91), (blockIndex 179), ByShape.mark91, ByShape.mark179, ByShape.template353, [
      (EN.Certificate.SharedKeys.v27682,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
      (EN.Certificate.SharedKeys.v28023,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 91), (blockIndex 180), ByShape.mark91, ByShape.mark180, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28662,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29356,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 91), (blockIndex 181), ByShape.mark91, ByShape.mark181, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28671,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 91), (blockIndex 182), ByShape.mark91, ByShape.mark182, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28679,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29375,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 91), (blockIndex 183), ByShape.mark91, ByShape.mark183, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28686,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 91), (blockIndex 184), ByShape.mark91, ByShape.mark184, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29411,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 91), (blockIndex 185), ByShape.mark91, ByShape.mark185, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28692,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29396,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 91), (blockIndex 186), ByShape.mark91, ByShape.mark186, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28697,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29401,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 91), (blockIndex 187), ByShape.mark91, ByShape.mark187, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 91), (blockIndex 188), ByShape.mark91, ByShape.mark188, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28728,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29434,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 91), (blockIndex 189), ByShape.mark91, ByShape.mark189, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28737,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29444,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 91), (blockIndex 190), ByShape.mark91, ByShape.mark190, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28745,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29453,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 91), (blockIndex 191), ByShape.mark91, ByShape.mark191, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29461,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 91), (blockIndex 192), ByShape.mark91, ByShape.mark192, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28718,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29423,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 91), (blockIndex 193), ByShape.mark91, ByShape.mark193, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28773,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29489,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 91), (blockIndex 194), ByShape.mark91, ByShape.mark194, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29474,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 91), (blockIndex 195), ByShape.mark91, ByShape.mark195, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29479,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 91), (blockIndex 196), ByShape.mark91, ByShape.mark196, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28767,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29483,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 91), (blockIndex 197), ByShape.mark91, ByShape.mark197, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27473,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28542,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 91), (blockIndex 198), ByShape.mark91, ByShape.mark198, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27494,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28559,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 91), (blockIndex 199), ByShape.mark91, ByShape.mark199, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27481,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28551,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 91), (blockIndex 200), ByShape.mark91, ByShape.mark200, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27488,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28566,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 91), (blockIndex 201), ByShape.mark91, ByShape.mark201, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27503,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28586,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 91), (blockIndex 202), ByShape.mark91, ByShape.mark202, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27506,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 91), (blockIndex 203), ByShape.mark91, ByShape.mark203, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27508,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 91), (blockIndex 204), ByShape.mark91, ByShape.mark204, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 91), (blockIndex 205), ByShape.mark91, ByShape.mark205, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 91), (blockIndex 206), ByShape.mark91, ByShape.mark206, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 91), (blockIndex 207), ByShape.mark91, ByShape.mark207, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27588,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28632,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 91), (blockIndex 208), ByShape.mark91, ByShape.mark208, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 91), (blockIndex 209), ByShape.mark91, ByShape.mark209, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 91), (blockIndex 210), ByShape.mark91, ByShape.mark210, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7808
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7840


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 91), (blockIndex 211), ByShape.mark91, ByShape.mark211, ByShape.template357, [
      (EN.Certificate.SharedKeys.v27608,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
      (EN.Certificate.SharedKeys.v28647,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 91), (blockIndex 212), ByShape.mark91, ByShape.mark212, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27787,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29213,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 91), (blockIndex 213), ByShape.mark91, ByShape.mark213, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27808,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29232,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 91), (blockIndex 214), ByShape.mark91, ByShape.mark214, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29223,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 91), (blockIndex 215), ByShape.mark91, ByShape.mark215, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29240,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 91), (blockIndex 216), ByShape.mark91, ByShape.mark216, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27807,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29267,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 91), (blockIndex 217), ByShape.mark91, ByShape.mark217, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29247,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 91), (blockIndex 218), ByShape.mark91, ByShape.mark218, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29258,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 91), (blockIndex 219), ByShape.mark91, ByShape.mark219, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29262,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 91), (blockIndex 220), ByShape.mark91, ByShape.mark220, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29291,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 91), (blockIndex 221), ByShape.mark91, ByShape.mark221, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27912,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 91), (blockIndex 222), ByShape.mark91, ByShape.mark222, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27897,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29301,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 91), (blockIndex 223), ByShape.mark91, ByShape.mark223, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27905,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29318,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 91), (blockIndex 224), ByShape.mark91, ByShape.mark224, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27888,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29280,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 91), (blockIndex 225), ByShape.mark91, ByShape.mark225, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27927,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 91), (blockIndex 226), ByShape.mark91, ByShape.mark226, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27918,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29325,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 91), (blockIndex 227), ByShape.mark91, ByShape.mark227, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27930,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29336,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 91), (blockIndex 228), ByShape.mark91, ByShape.mark228, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27932,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29340,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 91), (blockIndex 229), ByShape.mark91, ByShape.mark229, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v29997,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 91), (blockIndex 230), ByShape.mark91, ByShape.mark230, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29725,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30006,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 91), (blockIndex 231), ByShape.mark91, ByShape.mark231, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30013,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 91), (blockIndex 232), ByShape.mark91, ByShape.mark232, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29732,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30018,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 91), (blockIndex 233), ByShape.mark91, ByShape.mark233, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30023,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 91), (blockIndex 234), ByShape.mark91, ByShape.mark234, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30014,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 91), (blockIndex 235), ByShape.mark91, ByShape.mark235, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 91), (blockIndex 236), ByShape.mark91, ByShape.mark236, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29747,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 91), (blockIndex 237), ByShape.mark91, ByShape.mark237, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29774,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30040,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 91), (blockIndex 238), ByShape.mark91, ByShape.mark238, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29791,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30049,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 91), (blockIndex 239), ByShape.mark91, ByShape.mark239, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29783,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30056,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 91), (blockIndex 240), ByShape.mark91, ByShape.mark240, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30061,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 91), (blockIndex 241), ByShape.mark91, ByShape.mark241, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30030,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 91), (blockIndex 242), ByShape.mark91, ByShape.mark242, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30066,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7840
end
end
end

/- ENReplay.Batches.ProofsBlock316.B0033 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7872


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 91), (blockIndex 243), ByShape.mark91, ByShape.mark243, ByShape.template361, [
      (EN.Certificate.SharedKeys.v29809,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
      (EN.Certificate.SharedKeys.v30057,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 91), (blockIndex 244), ByShape.mark91, ByShape.mark244, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30050,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 91), (blockIndex 245), ByShape.mark91, ByShape.mark245, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29813,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30062,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 91), (blockIndex 246), ByShape.mark91, ByShape.mark246, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29914,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30123,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 91), (blockIndex 247), ByShape.mark91, ByShape.mark247, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29930,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30134,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 91), (blockIndex 248), ByShape.mark91, ByShape.mark248, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29923,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30129,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 91), (blockIndex 249), ByShape.mark91, ByShape.mark249, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29935,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30138,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 91), (blockIndex 250), ByShape.mark91, ByShape.mark250, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29940,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 91), (blockIndex 251), ByShape.mark91, ByShape.mark251, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29914,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v30078,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 91), (blockIndex 252), ByShape.mark91, ByShape.mark252, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29930,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v30108,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 91), (blockIndex 253), ByShape.mark91, ByShape.mark253, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29923,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v30099,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 91), (blockIndex 254), ByShape.mark91, ByShape.mark254, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29935,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v30116,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 91), (blockIndex 255), ByShape.mark91, ByShape.mark255, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29960,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30214,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 91), (blockIndex 256), ByShape.mark91, ByShape.mark256, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29976,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30225,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 91), (blockIndex 257), ByShape.mark91, ByShape.mark257, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29969,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 91), (blockIndex 258), ByShape.mark91, ByShape.mark258, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30229,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 91), (blockIndex 259), ByShape.mark91, ByShape.mark259, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29949,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30157,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 91), (blockIndex 260), ByShape.mark91, ByShape.mark260, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29986,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30234,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 91), (blockIndex 261), ByShape.mark91, ByShape.mark261, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29960,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v30169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 91), (blockIndex 262), ByShape.mark91, ByShape.mark262, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29976,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v30199,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 91), (blockIndex 263), ByShape.mark91, ByShape.mark263, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29969,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v30190,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 91), (blockIndex 264), ByShape.mark91, ByShape.mark264, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v30207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 92), (blockIndex 92), ByShape.mark92, ByShape.mark92, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19293,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23118,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 92), (blockIndex 93), ByShape.mark92, ByShape.mark93, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19296,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23121,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 92), (blockIndex 94), ByShape.mark92, ByShape.mark94, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19294,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23120,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 92), (blockIndex 95), ByShape.mark92, ByShape.mark95, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19297,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23122,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 92), (blockIndex 96), ByShape.mark92, ByShape.mark96, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19295,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v23119,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove747)]⟩,
     ⟨(blockIndex 92), (blockIndex 97), ByShape.mark92, ByShape.mark97, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19299,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23124,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 92), (blockIndex 98), ByShape.mark92, ByShape.mark98, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19298,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v23123,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove747)]⟩,
     ⟨(blockIndex 92), (blockIndex 99), ByShape.mark92, ByShape.mark99, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19300,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v23126,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove747)]⟩,
     ⟨(blockIndex 92), (blockIndex 107), ByShape.mark92, ByShape.mark107, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25726,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove263),
       (EN.Certificate.SharedKeys.v26394,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 92), (blockIndex 108), ByShape.mark92, ByShape.mark108, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25728,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v26395,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove756)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7872
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7904


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 92), (blockIndex 109), ByShape.mark92, ByShape.mark109, ByShape.template365, [
      (EN.Certificate.SharedKeys.v25727,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove265),
      (EN.Certificate.SharedKeys.v26396,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 92), (blockIndex 110), ByShape.mark92, ByShape.mark110, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25729,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove263),
       (EN.Certificate.SharedKeys.v26397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 92), (blockIndex 111), ByShape.mark92, ByShape.mark111, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25727,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v26384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 92), (blockIndex 112), ByShape.mark92, ByShape.mark112, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25730,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove263),
       (EN.Certificate.SharedKeys.v26403,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 92), (blockIndex 113), ByShape.mark92, ByShape.mark113, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25732,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v26399,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 92), (blockIndex 114), ByShape.mark92, ByShape.mark114, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25731,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove263),
       (EN.Certificate.SharedKeys.v26400,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 92), (blockIndex 115), ByShape.mark92, ByShape.mark115, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26316,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27196,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 92), (blockIndex 116), ByShape.mark92, ByShape.mark116, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26319,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27199,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 92), (blockIndex 117), ByShape.mark92, ByShape.mark117, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27198,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 92), (blockIndex 118), ByShape.mark92, ByShape.mark118, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26320,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27200,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 92), (blockIndex 119), ByShape.mark92, ByShape.mark119, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26323,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 92), (blockIndex 120), ByShape.mark92, ByShape.mark120, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26321,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27201,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 92), (blockIndex 121), ByShape.mark92, ByShape.mark121, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26325,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 92), (blockIndex 122), ByShape.mark92, ByShape.mark122, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26324,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27203,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 92), (blockIndex 123), ByShape.mark92, ByShape.mark123, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27247,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 92), (blockIndex 124), ByShape.mark92, ByShape.mark124, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27250,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 92), (blockIndex 125), ByShape.mark92, ByShape.mark125, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27249,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 92), (blockIndex 126), ByShape.mark92, ByShape.mark126, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26387,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27251,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 92), (blockIndex 127), ByShape.mark92, ByShape.mark127, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27240,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 92), (blockIndex 128), ByShape.mark92, ByShape.mark128, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26390,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27257,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 92), (blockIndex 129), ByShape.mark92, ByShape.mark129, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26388,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27252,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 92), (blockIndex 130), ByShape.mark92, ByShape.mark130, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26392,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27255,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 92), (blockIndex 131), ByShape.mark92, ByShape.mark131, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26391,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27254,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 92), (blockIndex 157), ByShape.mark92, ByShape.mark157, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25017,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove363),
       (EN.Certificate.SharedKeys.v27374,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove833)]⟩,
     ⟨(blockIndex 92), (blockIndex 158), ByShape.mark92, ByShape.mark158, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25020,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove363),
       (EN.Certificate.SharedKeys.v27377,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove833)]⟩,
     ⟨(blockIndex 92), (blockIndex 159), ByShape.mark92, ByShape.mark159, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove362),
       (EN.Certificate.SharedKeys.v27376,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 92), (blockIndex 160), ByShape.mark92, ByShape.mark160, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove363),
       (EN.Certificate.SharedKeys.v27376,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove833)]⟩,
     ⟨(blockIndex 92), (blockIndex 161), ByShape.mark92, ByShape.mark161, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25018,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove362),
       (EN.Certificate.SharedKeys.v27375,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 92), (blockIndex 162), ByShape.mark92, ByShape.mark162, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25022,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove363),
       (EN.Certificate.SharedKeys.v27379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove833)]⟩,
     ⟨(blockIndex 92), (blockIndex 163), ByShape.mark92, ByShape.mark163, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25021,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove362),
       (EN.Certificate.SharedKeys.v27378,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 92), (blockIndex 164), ByShape.mark92, ByShape.mark164, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25023,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove362),
       (EN.Certificate.SharedKeys.v27381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 92), (blockIndex 172), ByShape.mark92, ByShape.mark172, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove373),
       (EN.Certificate.SharedKeys.v28043,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove847)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7904
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7936


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 92), (blockIndex 173), ByShape.mark92, ByShape.mark173, ByShape.template369, [
      (EN.Certificate.SharedKeys.v27702,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove374),
      (EN.Certificate.SharedKeys.v28044,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 92), (blockIndex 174), ByShape.mark92, ByShape.mark174, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove373),
       (EN.Certificate.SharedKeys.v28045,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 92), (blockIndex 175), ByShape.mark92, ByShape.mark175, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove373),
       (EN.Certificate.SharedKeys.v28046,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 92), (blockIndex 176), ByShape.mark92, ByShape.mark176, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27692,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove373),
       (EN.Certificate.SharedKeys.v28033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 92), (blockIndex 177), ByShape.mark92, ByShape.mark177, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove373),
       (EN.Certificate.SharedKeys.v28052,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 92), (blockIndex 178), ByShape.mark92, ByShape.mark178, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27705,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove373),
       (EN.Certificate.SharedKeys.v28048,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 92), (blockIndex 179), ByShape.mark92, ByShape.mark179, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27706,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove373),
       (EN.Certificate.SharedKeys.v28049,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 92), (blockIndex 180), ByShape.mark92, ByShape.mark180, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28786,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29503,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 92), (blockIndex 181), ByShape.mark92, ByShape.mark181, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28787,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29504,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 92), (blockIndex 182), ByShape.mark92, ByShape.mark182, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28788,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29505,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 92), (blockIndex 183), ByShape.mark92, ByShape.mark183, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28789,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29506,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 92), (blockIndex 184), ByShape.mark92, ByShape.mark184, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29513,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 92), (blockIndex 185), ByShape.mark92, ByShape.mark185, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29508,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 92), (blockIndex 186), ByShape.mark92, ByShape.mark186, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28791,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29509,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 92), (blockIndex 187), ByShape.mark92, ByShape.mark187, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28792,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29510,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 92), (blockIndex 188), ByShape.mark92, ByShape.mark188, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28864,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 92), (blockIndex 189), ByShape.mark92, ByShape.mark189, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 92), (blockIndex 190), ByShape.mark92, ByShape.mark190, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28866,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29596,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 92), (blockIndex 191), ByShape.mark92, ByShape.mark191, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28867,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 92), (blockIndex 192), ByShape.mark92, ByShape.mark192, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29571,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 92), (blockIndex 193), ByShape.mark92, ByShape.mark193, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28873,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 92), (blockIndex 194), ByShape.mark92, ByShape.mark194, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29599,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 92), (blockIndex 195), ByShape.mark92, ByShape.mark195, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 92), (blockIndex 196), ByShape.mark92, ByShape.mark196, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 92), (blockIndex 197), ByShape.mark92, ByShape.mark197, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27635,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28775,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 92), (blockIndex 198), ByShape.mark92, ByShape.mark198, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27639,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28778,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 92), (blockIndex 199), ByShape.mark92, ByShape.mark199, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27636,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 92), (blockIndex 200), ByShape.mark92, ByShape.mark200, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27638,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28779,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 92), (blockIndex 201), ByShape.mark92, ByShape.mark201, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27641,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28784,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 92), (blockIndex 202), ByShape.mark92, ByShape.mark202, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28781,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 92), (blockIndex 203), ByShape.mark92, ByShape.mark203, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28782,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 92), (blockIndex 204), ByShape.mark92, ByShape.mark204, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27690,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28853,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7936
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7968


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 92), (blockIndex 205), ByShape.mark92, ByShape.mark205, ByShape.template373, [
      (EN.Certificate.SharedKeys.v27695,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
      (EN.Certificate.SharedKeys.v28856,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 92), (blockIndex 206), ByShape.mark92, ByShape.mark206, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27692,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28855,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 92), (blockIndex 207), ByShape.mark92, ByShape.mark207, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27694,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 92), (blockIndex 208), ByShape.mark92, ByShape.mark208, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27691,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 92), (blockIndex 209), ByShape.mark92, ByShape.mark209, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27697,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28862,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 92), (blockIndex 210), ByShape.mark92, ByShape.mark210, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28859,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 92), (blockIndex 211), ByShape.mark92, ByShape.mark211, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28860,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 92), (blockIndex 212), ByShape.mark92, ByShape.mark212, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27965,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29491,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 92), (blockIndex 213), ByShape.mark92, ByShape.mark213, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27969,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29494,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 92), (blockIndex 214), ByShape.mark92, ByShape.mark214, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27966,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 92), (blockIndex 215), ByShape.mark92, ByShape.mark215, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27968,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29495,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 92), (blockIndex 216), ByShape.mark92, ByShape.mark216, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27972,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29501,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 92), (blockIndex 217), ByShape.mark92, ByShape.mark217, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27970,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29496,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 92), (blockIndex 218), ByShape.mark92, ByShape.mark218, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27973,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 92), (blockIndex 219), ByShape.mark92, ByShape.mark219, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27974,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29499,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 92), (blockIndex 220), ByShape.mark92, ByShape.mark220, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28031,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 92), (blockIndex 221), ByShape.mark92, ByShape.mark221, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 92), (blockIndex 222), ByShape.mark92, ByShape.mark222, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 92), (blockIndex 223), ByShape.mark92, ByShape.mark223, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29586,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 92), (blockIndex 224), ByShape.mark92, ByShape.mark224, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28032,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 92), (blockIndex 225), ByShape.mark92, ByShape.mark225, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28039,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29592,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 92), (blockIndex 226), ByShape.mark92, ByShape.mark226, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28037,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29587,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 92), (blockIndex 227), ByShape.mark92, ByShape.mark227, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28040,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 92), (blockIndex 228), ByShape.mark92, ByShape.mark228, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29590,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 92), (blockIndex 229), ByShape.mark92, ByShape.mark229, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29820,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30079,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 92), (blockIndex 230), ByShape.mark92, ByShape.mark230, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29823,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 92), (blockIndex 231), ByShape.mark92, ByShape.mark231, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29822,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30081,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 92), (blockIndex 232), ByShape.mark92, ByShape.mark232, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29824,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30082,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 92), (blockIndex 233), ByShape.mark92, ByShape.mark233, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29829,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30089,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 92), (blockIndex 234), ByShape.mark92, ByShape.mark234, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30084,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 92), (blockIndex 235), ByShape.mark92, ByShape.mark235, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29825,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30085,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 92), (blockIndex 236), ByShape.mark92, ByShape.mark236, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29827,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30086,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7968
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8000


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 92), (blockIndex 237), ByShape.mark92, ByShape.mark237, ByShape.template377, [
      (EN.Certificate.SharedKeys.v29866,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
      (EN.Certificate.SharedKeys.v30170,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 92), (blockIndex 238), ByShape.mark92, ByShape.mark238, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30171,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 92), (blockIndex 239), ByShape.mark92, ByShape.mark239, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30172,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 92), (blockIndex 240), ByShape.mark92, ByShape.mark240, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 92), (blockIndex 241), ByShape.mark92, ByShape.mark241, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29859,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30147,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 92), (blockIndex 242), ByShape.mark92, ByShape.mark242, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 92), (blockIndex 243), ByShape.mark92, ByShape.mark243, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29872,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 92), (blockIndex 244), ByShape.mark92, ByShape.mark244, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29871,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30176,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 92), (blockIndex 245), ByShape.mark92, ByShape.mark245, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29873,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30177,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 92), (blockIndex 246), ByShape.mark92, ByShape.mark246, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30067,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30236,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 92), (blockIndex 247), ByShape.mark92, ByShape.mark247, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30070,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 92), (blockIndex 248), ByShape.mark92, ByShape.mark248, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30069,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30238,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 92), (blockIndex 249), ByShape.mark92, ByShape.mark249, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30071,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30240,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 92), (blockIndex 250), ByShape.mark92, ByShape.mark250, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30077,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30247,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 92), (blockIndex 251), ByShape.mark92, ByShape.mark251, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30072,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30241,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 92), (blockIndex 252), ByShape.mark92, ByShape.mark252, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30074,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30244,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 92), (blockIndex 253), ByShape.mark92, ByShape.mark253, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30073,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30243,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 92), (blockIndex 254), ByShape.mark92, ByShape.mark254, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30075,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30245,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 92), (blockIndex 255), ByShape.mark92, ByShape.mark255, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30158,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30272,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 92), (blockIndex 256), ByShape.mark92, ByShape.mark256, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30275,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 92), (blockIndex 257), ByShape.mark92, ByShape.mark257, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30274,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 92), (blockIndex 258), ByShape.mark92, ByShape.mark258, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30162,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30276,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 92), (blockIndex 259), ByShape.mark92, ByShape.mark259, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30146,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30267,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 92), (blockIndex 260), ByShape.mark92, ByShape.mark260, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30283,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 92), (blockIndex 261), ByShape.mark92, ByShape.mark261, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30277,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 92), (blockIndex 262), ByShape.mark92, ByShape.mark262, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30165,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30280,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 92), (blockIndex 263), ByShape.mark92, ByShape.mark263, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30164,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30279,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 92), (blockIndex 264), ByShape.mark92, ByShape.mark264, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30281,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 93), (blockIndex 93), ByShape.mark93, ByShape.mark93, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23145,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 93), (blockIndex 94), ByShape.mark93, ByShape.mark94, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19303,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23139,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 93), (blockIndex 95), ByShape.mark93, ByShape.mark95, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19318,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23146,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 93), (blockIndex 96), ByShape.mark93, ByShape.mark96, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v23130,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove747)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8000
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8032


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 93), (blockIndex 97), ByShape.mark93, ByShape.mark97, ByShape.template364, [
      (EN.Certificate.SharedKeys.v19320,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
      (EN.Certificate.SharedKeys.v23148,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 93), (blockIndex 98), ByShape.mark93, ByShape.mark98, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19319,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v23147,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove747)]⟩,
     ⟨(blockIndex 93), (blockIndex 99), ByShape.mark93, ByShape.mark99, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19321,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v23150,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove747)]⟩,
     ⟨(blockIndex 93), (blockIndex 107), ByShape.mark93, ByShape.mark107, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25728,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v26395,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 93), (blockIndex 109), ByShape.mark93, ByShape.mark109, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25727,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v26396,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 93), (blockIndex 110), ByShape.mark93, ByShape.mark110, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25729,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v26397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 93), (blockIndex 111), ByShape.mark93, ByShape.mark111, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25728,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v26385,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 93), (blockIndex 112), ByShape.mark93, ByShape.mark112, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25730,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v26403,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 93), (blockIndex 113), ByShape.mark93, ByShape.mark113, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25730,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v26401,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 93), (blockIndex 114), ByShape.mark93, ByShape.mark114, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25732,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v26402,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 93), (blockIndex 115), ByShape.mark93, ByShape.mark115, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26319,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27199,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 93), (blockIndex 116), ByShape.mark93, ByShape.mark116, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 93), (blockIndex 117), ByShape.mark93, ByShape.mark117, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27209,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 93), (blockIndex 118), ByShape.mark93, ByShape.mark118, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27210,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 93), (blockIndex 119), ByShape.mark93, ByShape.mark119, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27217,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 93), (blockIndex 120), ByShape.mark93, ByShape.mark120, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27212,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 93), (blockIndex 121), ByShape.mark93, ByShape.mark121, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27213,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 93), (blockIndex 122), ByShape.mark93, ByShape.mark122, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26351,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27214,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 93), (blockIndex 123), ByShape.mark93, ByShape.mark123, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27250,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 93), (blockIndex 124), ByShape.mark93, ByShape.mark124, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26404,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27259,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 93), (blockIndex 125), ByShape.mark93, ByShape.mark125, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26396,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27260,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 93), (blockIndex 126), ByShape.mark93, ByShape.mark126, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27261,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 93), (blockIndex 127), ByShape.mark93, ByShape.mark127, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v27241,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 93), (blockIndex 128), ByShape.mark93, ByShape.mark128, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26408,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27268,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 93), (blockIndex 129), ByShape.mark93, ByShape.mark129, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26406,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27263,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 93), (blockIndex 130), ByShape.mark93, ByShape.mark130, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26408,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v27264,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 93), (blockIndex 131), ByShape.mark93, ByShape.mark131, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26407,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v27265,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 93), (blockIndex 158), ByShape.mark93, ByShape.mark158, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25042,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove363),
       (EN.Certificate.SharedKeys.v27382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 93), (blockIndex 159), ByShape.mark93, ByShape.mark159, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove362),
       (EN.Certificate.SharedKeys.v27383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 93), (blockIndex 160), ByShape.mark93, ByShape.mark160, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove363),
       (EN.Certificate.SharedKeys.v27383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove835)]⟩,
     ⟨(blockIndex 93), (blockIndex 161), ByShape.mark93, ByShape.mark161, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25028,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove362),
       (EN.Certificate.SharedKeys.v27376,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 93), (blockIndex 162), ByShape.mark93, ByShape.mark162, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove363),
       (EN.Certificate.SharedKeys.v27387,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove836)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8032
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8064


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 93), (blockIndex 163), ByShape.mark93, ByShape.mark163, ByShape.template368, [
      (EN.Certificate.SharedKeys.v25043,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove362),
      (EN.Certificate.SharedKeys.v27385,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 93), (blockIndex 164), ByShape.mark93, ByShape.mark164, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25045,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove362),
       (EN.Certificate.SharedKeys.v27386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 93), (blockIndex 172), ByShape.mark93, ByShape.mark172, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove374),
       (EN.Certificate.SharedKeys.v28044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 93), (blockIndex 174), ByShape.mark93, ByShape.mark174, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove374),
       (EN.Certificate.SharedKeys.v28046,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 93), (blockIndex 175), ByShape.mark93, ByShape.mark175, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove374),
       (EN.Certificate.SharedKeys.v28045,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 93), (blockIndex 176), ByShape.mark93, ByShape.mark176, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27693,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove373),
       (EN.Certificate.SharedKeys.v28034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 93), (blockIndex 177), ByShape.mark93, ByShape.mark177, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove374),
       (EN.Certificate.SharedKeys.v28052,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 93), (blockIndex 178), ByShape.mark93, ByShape.mark178, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove374),
       (EN.Certificate.SharedKeys.v28050,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 93), (blockIndex 179), ByShape.mark93, ByShape.mark179, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove374),
       (EN.Certificate.SharedKeys.v28051,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 93), (blockIndex 180), ByShape.mark93, ByShape.mark180, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28787,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29504,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 93), (blockIndex 181), ByShape.mark93, ByShape.mark181, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29514,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 93), (blockIndex 182), ByShape.mark93, ByShape.mark182, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29515,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 93), (blockIndex 183), ByShape.mark93, ByShape.mark183, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29516,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 93), (blockIndex 184), ByShape.mark93, ByShape.mark184, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29523,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 93), (blockIndex 185), ByShape.mark93, ByShape.mark185, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28799,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29518,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 93), (blockIndex 186), ByShape.mark93, ByShape.mark186, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28800,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29519,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 93), (blockIndex 187), ByShape.mark93, ByShape.mark187, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28801,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29520,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 93), (blockIndex 188), ByShape.mark93, ByShape.mark188, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 93), (blockIndex 189), ByShape.mark93, ByShape.mark189, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28874,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 93), (blockIndex 190), ByShape.mark93, ByShape.mark190, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 93), (blockIndex 191), ByShape.mark93, ByShape.mark191, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28876,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 93), (blockIndex 192), ByShape.mark93, ByShape.mark192, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 93), (blockIndex 193), ByShape.mark93, ByShape.mark193, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28882,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 93), (blockIndex 194), ByShape.mark93, ByShape.mark194, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28877,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 93), (blockIndex 195), ByShape.mark93, ByShape.mark195, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 93), (blockIndex 196), ByShape.mark93, ByShape.mark196, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 93), (blockIndex 197), ByShape.mark93, ByShape.mark197, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27639,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28778,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 93), (blockIndex 198), ByShape.mark93, ByShape.mark198, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27669,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 93), (blockIndex 199), ByShape.mark93, ByShape.mark199, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 93), (blockIndex 200), ByShape.mark93, ByShape.mark200, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28806,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 93), (blockIndex 201), ByShape.mark93, ByShape.mark201, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27671,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28811,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 93), (blockIndex 202), ByShape.mark93, ByShape.mark202, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27672,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28808,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8064
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8096


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 93), (blockIndex 203), ByShape.mark93, ByShape.mark203, ByShape.template372, [
      (EN.Certificate.SharedKeys.v27673,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
      (EN.Certificate.SharedKeys.v28809,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 93), (blockIndex 204), ByShape.mark93, ByShape.mark204, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28856,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 93), (blockIndex 205), ByShape.mark93, ByShape.mark205, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v28883,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 93), (blockIndex 206), ByShape.mark93, ByShape.mark206, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 93), (blockIndex 207), ByShape.mark93, ByShape.mark207, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 93), (blockIndex 208), ByShape.mark93, ByShape.mark208, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27694,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v28845,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 93), (blockIndex 209), ByShape.mark93, ByShape.mark209, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v28889,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 93), (blockIndex 210), ByShape.mark93, ByShape.mark210, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v28886,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 93), (blockIndex 211), ByShape.mark93, ByShape.mark211, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v28887,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 93), (blockIndex 212), ByShape.mark93, ByShape.mark212, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27969,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29494,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 93), (blockIndex 213), ByShape.mark93, ByShape.mark213, ByShape.template374, [
       (EN.Certificate.SharedKeys.v28003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29524,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 93), (blockIndex 214), ByShape.mark93, ByShape.mark214, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27979,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29515,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 93), (blockIndex 215), ByShape.mark93, ByShape.mark215, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29525,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 93), (blockIndex 216), ByShape.mark93, ByShape.mark216, ByShape.template374, [
       (EN.Certificate.SharedKeys.v28006,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29531,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 93), (blockIndex 217), ByShape.mark93, ByShape.mark217, ByShape.template374, [
       (EN.Certificate.SharedKeys.v28004,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29526,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 93), (blockIndex 218), ByShape.mark93, ByShape.mark218, ByShape.template374, [
       (EN.Certificate.SharedKeys.v28007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29528,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 93), (blockIndex 219), ByShape.mark93, ByShape.mark219, ByShape.template374, [
       (EN.Certificate.SharedKeys.v28008,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29529,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 93), (blockIndex 220), ByShape.mark93, ByShape.mark220, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 93), (blockIndex 221), ByShape.mark93, ByShape.mark221, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28053,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v29615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 93), (blockIndex 222), ByShape.mark93, ByShape.mark222, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28046,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 93), (blockIndex 223), ByShape.mark93, ByShape.mark223, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 93), (blockIndex 224), ByShape.mark93, ByShape.mark224, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v29573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 93), (blockIndex 225), ByShape.mark93, ByShape.mark225, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28059,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v29622,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 93), (blockIndex 226), ByShape.mark93, ByShape.mark226, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28055,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v29617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 93), (blockIndex 227), ByShape.mark93, ByShape.mark227, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28056,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v29619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 93), (blockIndex 228), ByShape.mark93, ByShape.mark228, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28057,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v29620,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 93), (blockIndex 229), ByShape.mark93, ByShape.mark229, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29823,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 93), (blockIndex 230), ByShape.mark93, ByShape.mark230, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29831,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30090,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 93), (blockIndex 231), ByShape.mark93, ByShape.mark231, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29832,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30091,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 93), (blockIndex 232), ByShape.mark93, ByShape.mark232, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29833,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30092,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 93), (blockIndex 233), ByShape.mark93, ByShape.mark233, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29839,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30099,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 93), (blockIndex 234), ByShape.mark93, ByShape.mark234, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29834,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30094,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8096
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8128


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 93), (blockIndex 235), ByShape.mark93, ByShape.mark235, ByShape.template376, [
      (EN.Certificate.SharedKeys.v29835,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove501),
      (EN.Certificate.SharedKeys.v30095,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 93), (blockIndex 236), ByShape.mark93, ByShape.mark236, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29836,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30096,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 93), (blockIndex 237), ByShape.mark93, ByShape.mark237, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30171,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 93), (blockIndex 238), ByShape.mark93, ByShape.mark238, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29877,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v30181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 93), (blockIndex 239), ByShape.mark93, ByShape.mark239, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 93), (blockIndex 240), ByShape.mark93, ByShape.mark240, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v30183,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 93), (blockIndex 241), ByShape.mark93, ByShape.mark241, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29860,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v30148,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 93), (blockIndex 242), ByShape.mark93, ByShape.mark242, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29885,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v30190,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 93), (blockIndex 243), ByShape.mark93, ByShape.mark243, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29880,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v30185,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 93), (blockIndex 244), ByShape.mark93, ByShape.mark244, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v30186,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 93), (blockIndex 245), ByShape.mark93, ByShape.mark245, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29882,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v30187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 93), (blockIndex 246), ByShape.mark93, ByShape.mark246, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30070,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 93), (blockIndex 247), ByShape.mark93, ByShape.mark247, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30100,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30249,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 93), (blockIndex 248), ByShape.mark93, ByShape.mark248, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30091,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30250,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 93), (blockIndex 249), ByShape.mark93, ByShape.mark249, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30101,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30251,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 93), (blockIndex 250), ByShape.mark93, ByShape.mark250, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30107,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30257,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 93), (blockIndex 251), ByShape.mark93, ByShape.mark251, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30102,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30244,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1028)]⟩,
     ⟨(blockIndex 93), (blockIndex 252), ByShape.mark93, ByShape.mark252, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30252,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 93), (blockIndex 253), ByShape.mark93, ByShape.mark253, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30103,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30253,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 93), (blockIndex 254), ByShape.mark93, ByShape.mark254, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30105,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30254,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 93), (blockIndex 255), ByShape.mark93, ByShape.mark255, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30275,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 93), (blockIndex 256), ByShape.mark93, ByShape.mark256, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30191,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30285,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 93), (blockIndex 257), ByShape.mark93, ByShape.mark257, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30286,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 93), (blockIndex 258), ByShape.mark93, ByShape.mark258, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30287,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 93), (blockIndex 259), ByShape.mark93, ByShape.mark259, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30149,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30268,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 93), (blockIndex 260), ByShape.mark93, ByShape.mark260, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30198,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30293,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 93), (blockIndex 261), ByShape.mark93, ByShape.mark261, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30280,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 93), (blockIndex 262), ByShape.mark93, ByShape.mark262, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30195,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30288,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 93), (blockIndex 263), ByShape.mark93, ByShape.mark263, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30194,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30289,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 93), (blockIndex 264), ByShape.mark93, ByShape.mark264, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30196,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30290,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 94), (blockIndex 94), ByShape.mark94, ByShape.mark94, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19301,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23138,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 94), (blockIndex 95), ByShape.mark94, ByShape.mark95, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19304,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23140,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8128
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8160


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 94), (blockIndex 96), ByShape.mark94, ByShape.mark96, ByShape.template364, [
      (EN.Certificate.SharedKeys.v19302,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove252),
      (EN.Certificate.SharedKeys.v23129,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove747)]⟩,
     ⟨(blockIndex 94), (blockIndex 97), ByShape.mark94, ByShape.mark97, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19306,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23142,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 94), (blockIndex 98), ByShape.mark94, ByShape.mark98, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19305,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v23141,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove747)]⟩,
     ⟨(blockIndex 94), (blockIndex 99), ByShape.mark94, ByShape.mark99, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19307,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v23144,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove747)]⟩,
     ⟨(blockIndex 94), (blockIndex 109), ByShape.mark94, ByShape.mark109, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25726,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v26404,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 94), (blockIndex 110), ByShape.mark94, ByShape.mark110, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25729,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v26405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 94), (blockIndex 111), ByShape.mark94, ByShape.mark111, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25728,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v26386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 94), (blockIndex 112), ByShape.mark94, ByShape.mark112, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25731,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v26409,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 94), (blockIndex 113), ByShape.mark94, ByShape.mark113, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25732,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v26407,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 94), (blockIndex 114), ByShape.mark94, ByShape.mark114, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25730,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v26408,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 94), (blockIndex 115), ByShape.mark94, ByShape.mark115, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27198,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 94), (blockIndex 116), ByShape.mark94, ByShape.mark116, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27209,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 94), (blockIndex 117), ByShape.mark94, ByShape.mark117, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26327,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 94), (blockIndex 118), ByShape.mark94, ByShape.mark118, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26330,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27210,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 94), (blockIndex 119), ByShape.mark94, ByShape.mark119, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26333,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27216,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 94), (blockIndex 120), ByShape.mark94, ByShape.mark120, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26331,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27211,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 94), (blockIndex 121), ByShape.mark94, ByShape.mark121, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26335,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27214,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 94), (blockIndex 122), ByShape.mark94, ByShape.mark122, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26334,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27213,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 94), (blockIndex 123), ByShape.mark94, ByShape.mark123, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27249,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 94), (blockIndex 124), ByShape.mark94, ByShape.mark124, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26396,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27260,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 94), (blockIndex 125), ByShape.mark94, ByShape.mark125, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26394,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27259,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 94), (blockIndex 126), ByShape.mark94, ByShape.mark126, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27261,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 94), (blockIndex 127), ByShape.mark94, ByShape.mark127, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26385,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v27241,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 94), (blockIndex 128), ByShape.mark94, ByShape.mark128, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26400,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27267,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 94), (blockIndex 129), ByShape.mark94, ByShape.mark129, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26398,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27262,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 94), (blockIndex 130), ByShape.mark94, ByShape.mark130, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26402,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27265,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 94), (blockIndex 131), ByShape.mark94, ByShape.mark131, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26401,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27264,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 94), (blockIndex 159), ByShape.mark94, ByShape.mark159, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove362),
       (EN.Certificate.SharedKeys.v27382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 94), (blockIndex 160), ByShape.mark94, ByShape.mark160, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove363),
       (EN.Certificate.SharedKeys.v27383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove833)]⟩,
     ⟨(blockIndex 94), (blockIndex 161), ByShape.mark94, ByShape.mark161, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25026,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove362),
       (EN.Certificate.SharedKeys.v27376,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 94), (blockIndex 162), ByShape.mark94, ByShape.mark162, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25039,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove362),
       (EN.Certificate.SharedKeys.v27386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 94), (blockIndex 163), ByShape.mark94, ByShape.mark163, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25037,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove362),
       (EN.Certificate.SharedKeys.v27384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove832)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8160
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8192


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 94), (blockIndex 164), ByShape.mark94, ByShape.mark164, ByShape.template368, [
      (EN.Certificate.SharedKeys.v25040,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove362),
      (EN.Certificate.SharedKeys.v27386,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 94), (blockIndex 174), ByShape.mark94, ByShape.mark174, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove373),
       (EN.Certificate.SharedKeys.v28053,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 94), (blockIndex 175), ByShape.mark94, ByShape.mark175, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove374),
       (EN.Certificate.SharedKeys.v28054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 94), (blockIndex 176), ByShape.mark94, ByShape.mark176, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27694,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove373),
       (EN.Certificate.SharedKeys.v28035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 94), (blockIndex 177), ByShape.mark94, ByShape.mark177, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27716,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove373),
       (EN.Certificate.SharedKeys.v28060,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 94), (blockIndex 178), ByShape.mark94, ByShape.mark178, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove373),
       (EN.Certificate.SharedKeys.v28056,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 94), (blockIndex 179), ByShape.mark94, ByShape.mark179, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove373),
       (EN.Certificate.SharedKeys.v28057,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 94), (blockIndex 180), ByShape.mark94, ByShape.mark180, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28788,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29505,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 94), (blockIndex 181), ByShape.mark94, ByShape.mark181, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29515,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 94), (blockIndex 182), ByShape.mark94, ByShape.mark182, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29524,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 94), (blockIndex 183), ByShape.mark94, ByShape.mark183, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28806,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29525,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 94), (blockIndex 184), ByShape.mark94, ByShape.mark184, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29532,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 94), (blockIndex 185), ByShape.mark94, ByShape.mark185, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28807,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29527,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 94), (blockIndex 186), ByShape.mark94, ByShape.mark186, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28808,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29528,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 94), (blockIndex 187), ByShape.mark94, ByShape.mark187, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29529,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 94), (blockIndex 188), ByShape.mark94, ByShape.mark188, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28866,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29596,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 94), (blockIndex 189), ByShape.mark94, ByShape.mark189, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 94), (blockIndex 190), ByShape.mark94, ByShape.mark190, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28883,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 94), (blockIndex 191), ByShape.mark94, ByShape.mark191, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 94), (blockIndex 192), ByShape.mark94, ByShape.mark192, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28845,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 94), (blockIndex 193), ByShape.mark94, ByShape.mark193, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28890,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29623,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 94), (blockIndex 194), ByShape.mark94, ByShape.mark194, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28885,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 94), (blockIndex 195), ByShape.mark94, ByShape.mark195, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28886,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 94), (blockIndex 196), ByShape.mark94, ByShape.mark196, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28887,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29620,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 94), (blockIndex 197), ByShape.mark94, ByShape.mark197, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27636,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 94), (blockIndex 198), ByShape.mark94, ByShape.mark198, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 94), (blockIndex 199), ByShape.mark94, ByShape.mark199, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27645,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 94), (blockIndex 200), ByShape.mark94, ByShape.mark200, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27647,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 94), (blockIndex 201), ByShape.mark94, ByShape.mark201, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 94), (blockIndex 202), ByShape.mark94, ByShape.mark202, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28800,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 94), (blockIndex 203), ByShape.mark94, ByShape.mark203, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28801,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 94), (blockIndex 204), ByShape.mark94, ByShape.mark204, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27692,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28855,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8192
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8224


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 94), (blockIndex 205), ByShape.mark94, ByShape.mark205, ByShape.template373, [
      (EN.Certificate.SharedKeys.v27704,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
      (EN.Certificate.SharedKeys.v28875,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 94), (blockIndex 206), ByShape.mark94, ByShape.mark206, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28874,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 94), (blockIndex 207), ByShape.mark94, ByShape.mark207, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28876,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 94), (blockIndex 208), ByShape.mark94, ByShape.mark208, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27693,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v28844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 94), (blockIndex 209), ByShape.mark94, ByShape.mark209, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27706,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 94), (blockIndex 210), ByShape.mark94, ByShape.mark210, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 94), (blockIndex 211), ByShape.mark94, ByShape.mark211, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 94), (blockIndex 212), ByShape.mark94, ByShape.mark212, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27966,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 94), (blockIndex 213), ByShape.mark94, ByShape.mark213, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27979,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29515,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 94), (blockIndex 214), ByShape.mark94, ByShape.mark214, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27976,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29514,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 94), (blockIndex 215), ByShape.mark94, ByShape.mark215, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27978,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29516,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 94), (blockIndex 216), ByShape.mark94, ByShape.mark216, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27982,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29522,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 94), (blockIndex 217), ByShape.mark94, ByShape.mark217, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27980,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29517,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 94), (blockIndex 218), ByShape.mark94, ByShape.mark218, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27983,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29519,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 94), (blockIndex 219), ByShape.mark94, ByShape.mark219, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27984,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29520,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 94), (blockIndex 220), ByShape.mark94, ByShape.mark220, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 94), (blockIndex 221), ByShape.mark94, ByShape.mark221, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28046,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 94), (blockIndex 222), ByShape.mark94, ByShape.mark222, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28043,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 94), (blockIndex 223), ByShape.mark94, ByShape.mark223, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28045,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 94), (blockIndex 224), ByShape.mark94, ByShape.mark224, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v29572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 94), (blockIndex 225), ByShape.mark94, ByShape.mark225, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28049,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 94), (blockIndex 226), ByShape.mark94, ByShape.mark226, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28047,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 94), (blockIndex 227), ByShape.mark94, ByShape.mark227, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28050,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 94), (blockIndex 228), ByShape.mark94, ByShape.mark228, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28051,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 94), (blockIndex 229), ByShape.mark94, ByShape.mark229, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29822,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30081,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 94), (blockIndex 230), ByShape.mark94, ByShape.mark230, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29832,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30091,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 94), (blockIndex 231), ByShape.mark94, ByShape.mark231, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29831,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30100,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 94), (blockIndex 232), ByShape.mark94, ByShape.mark232, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29833,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30101,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 94), (blockIndex 233), ByShape.mark94, ByShape.mark233, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30108,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 94), (blockIndex 234), ByShape.mark94, ByShape.mark234, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29835,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30103,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 94), (blockIndex 235), ByShape.mark94, ByShape.mark235, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29834,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 94), (blockIndex 236), ByShape.mark94, ByShape.mark236, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29836,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30105,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8224
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8256


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 94), (blockIndex 237), ByShape.mark94, ByShape.mark237, ByShape.template377, [
      (EN.Certificate.SharedKeys.v29868,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
      (EN.Certificate.SharedKeys.v30172,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 94), (blockIndex 238), ByShape.mark94, ByShape.mark238, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 94), (blockIndex 239), ByShape.mark94, ByShape.mark239, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29877,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30191,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 94), (blockIndex 240), ByShape.mark94, ByShape.mark240, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 94), (blockIndex 241), ByShape.mark94, ByShape.mark241, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29860,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30149,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 94), (blockIndex 242), ByShape.mark94, ByShape.mark242, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30199,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 94), (blockIndex 243), ByShape.mark94, ByShape.mark243, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30194,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 94), (blockIndex 244), ByShape.mark94, ByShape.mark244, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29880,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30195,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 94), (blockIndex 245), ByShape.mark94, ByShape.mark245, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29882,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30196,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 94), (blockIndex 246), ByShape.mark94, ByShape.mark246, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30069,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30238,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 94), (blockIndex 247), ByShape.mark94, ByShape.mark247, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30091,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30250,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 94), (blockIndex 248), ByShape.mark94, ByShape.mark248, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30090,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30249,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 94), (blockIndex 249), ByShape.mark94, ByShape.mark249, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30092,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30251,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 94), (blockIndex 250), ByShape.mark94, ByShape.mark250, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30098,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30256,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 94), (blockIndex 251), ByShape.mark94, ByShape.mark251, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30093,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30243,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1028)]⟩,
     ⟨(blockIndex 94), (blockIndex 252), ByShape.mark94, ByShape.mark252, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30095,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30253,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 94), (blockIndex 253), ByShape.mark94, ByShape.mark253, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30094,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30252,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 94), (blockIndex 254), ByShape.mark94, ByShape.mark254, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30096,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30254,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 94), (blockIndex 255), ByShape.mark94, ByShape.mark255, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30274,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 94), (blockIndex 256), ByShape.mark94, ByShape.mark256, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30286,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 94), (blockIndex 257), ByShape.mark94, ByShape.mark257, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30285,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 94), (blockIndex 258), ByShape.mark94, ByShape.mark258, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30183,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30287,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 94), (blockIndex 259), ByShape.mark94, ByShape.mark259, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30148,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30268,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 94), (blockIndex 260), ByShape.mark94, ByShape.mark260, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30189,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30292,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 94), (blockIndex 261), ByShape.mark94, ByShape.mark261, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30184,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30279,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 94), (blockIndex 262), ByShape.mark94, ByShape.mark262, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30186,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30289,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 94), (blockIndex 263), ByShape.mark94, ByShape.mark263, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30185,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30288,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 94), (blockIndex 264), ByShape.mark94, ByShape.mark264, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30290,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 95), (blockIndex 95), ByShape.mark95, ByShape.mark95, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19322,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23151,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 95), (blockIndex 96), ByShape.mark95, ByShape.mark96, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19311,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v23131,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove747)]⟩,
     ⟨(blockIndex 95), (blockIndex 97), ByShape.mark95, ByShape.mark97, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19324,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23153,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 95), (blockIndex 98), ByShape.mark95, ByShape.mark98, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19323,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v23152,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove747)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8256
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8288


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 95), (blockIndex 99), ByShape.mark95, ByShape.mark99, ByShape.template364, [
      (EN.Certificate.SharedKeys.v19325,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove252),
      (EN.Certificate.SharedKeys.v23155,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove747)]⟩,
     ⟨(blockIndex 95), (blockIndex 110), ByShape.mark95, ByShape.mark110, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25733,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v26410,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 95), (blockIndex 111), ByShape.mark95, ByShape.mark111, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25729,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v26387,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 95), (blockIndex 112), ByShape.mark95, ByShape.mark112, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25734,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v26414,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 95), (blockIndex 113), ByShape.mark95, ByShape.mark113, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25734,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v26412,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 95), (blockIndex 114), ByShape.mark95, ByShape.mark114, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25734,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v26413,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 95), (blockIndex 115), ByShape.mark95, ByShape.mark115, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26320,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27200,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 95), (blockIndex 116), ByShape.mark95, ByShape.mark116, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27210,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 95), (blockIndex 117), ByShape.mark95, ByShape.mark117, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26330,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27210,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 95), (blockIndex 118), ByShape.mark95, ByShape.mark118, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26354,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27218,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 95), (blockIndex 119), ByShape.mark95, ByShape.mark119, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27222,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 95), (blockIndex 120), ByShape.mark95, ByShape.mark120, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26355,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27219,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 95), (blockIndex 121), ByShape.mark95, ByShape.mark121, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 95), (blockIndex 122), ByShape.mark95, ByShape.mark122, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 95), (blockIndex 123), ByShape.mark95, ByShape.mark123, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26387,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27251,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 95), (blockIndex 124), ByShape.mark95, ByShape.mark124, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27261,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 95), (blockIndex 125), ByShape.mark95, ByShape.mark125, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27261,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 95), (blockIndex 126), ByShape.mark95, ByShape.mark126, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26410,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27269,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 95), (blockIndex 127), ByShape.mark95, ByShape.mark127, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26387,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v27242,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 95), (blockIndex 128), ByShape.mark95, ByShape.mark128, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26413,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27273,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 95), (blockIndex 129), ByShape.mark95, ByShape.mark129, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26411,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27270,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 95), (blockIndex 130), ByShape.mark95, ByShape.mark130, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26413,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v27271,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 95), (blockIndex 131), ByShape.mark95, ByShape.mark131, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26412,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v27271,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 95), (blockIndex 159), ByShape.mark95, ByShape.mark159, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove363),
       (EN.Certificate.SharedKeys.v27383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove833)]⟩,
     ⟨(blockIndex 95), (blockIndex 161), ByShape.mark95, ByShape.mark161, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25027,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove362),
       (EN.Certificate.SharedKeys.v27377,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove834)]⟩,
     ⟨(blockIndex 95), (blockIndex 162), ByShape.mark95, ByShape.mark162, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25039,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove363),
       (EN.Certificate.SharedKeys.v27386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove833)]⟩,
     ⟨(blockIndex 95), (blockIndex 163), ByShape.mark95, ByShape.mark163, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25038,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove363),
       (EN.Certificate.SharedKeys.v27385,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove833)]⟩,
     ⟨(blockIndex 95), (blockIndex 164), ByShape.mark95, ByShape.mark164, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove363),
       (EN.Certificate.SharedKeys.v27387,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove833)]⟩,
     ⟨(blockIndex 95), (blockIndex 174), ByShape.mark95, ByShape.mark174, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove374),
       (EN.Certificate.SharedKeys.v28054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 95), (blockIndex 176), ByShape.mark95, ByShape.mark176, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove373),
       (EN.Certificate.SharedKeys.v28036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 95), (blockIndex 177), ByShape.mark95, ByShape.mark177, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27716,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove374),
       (EN.Certificate.SharedKeys.v28060,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 95), (blockIndex 178), ByShape.mark95, ByShape.mark178, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove374),
       (EN.Certificate.SharedKeys.v28058,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove848)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8288
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8320


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 95), (blockIndex 179), ByShape.mark95, ByShape.mark179, ByShape.template369, [
      (EN.Certificate.SharedKeys.v27715,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove374),
      (EN.Certificate.SharedKeys.v28059,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 95), (blockIndex 180), ByShape.mark95, ByShape.mark180, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28789,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29506,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 95), (blockIndex 181), ByShape.mark95, ByShape.mark181, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29516,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 95), (blockIndex 182), ByShape.mark95, ByShape.mark182, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28806,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29525,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 95), (blockIndex 183), ByShape.mark95, ByShape.mark183, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28813,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29533,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 95), (blockIndex 184), ByShape.mark95, ByShape.mark184, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29540,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 95), (blockIndex 185), ByShape.mark95, ByShape.mark185, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28814,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29535,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 95), (blockIndex 186), ByShape.mark95, ByShape.mark186, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29536,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 95), (blockIndex 187), ByShape.mark95, ByShape.mark187, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28816,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29537,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 95), (blockIndex 188), ByShape.mark95, ByShape.mark188, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28867,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 95), (blockIndex 189), ByShape.mark95, ByShape.mark189, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28876,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 95), (blockIndex 190), ByShape.mark95, ByShape.mark190, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 95), (blockIndex 191), ByShape.mark95, ByShape.mark191, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28891,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29624,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 95), (blockIndex 192), ByShape.mark95, ByShape.mark192, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29574,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 95), (blockIndex 193), ByShape.mark95, ByShape.mark193, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28897,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29631,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 95), (blockIndex 194), ByShape.mark95, ByShape.mark194, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28892,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29626,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 95), (blockIndex 195), ByShape.mark95, ByShape.mark195, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28893,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29627,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 95), (blockIndex 196), ByShape.mark95, ByShape.mark196, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28894,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29628,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 95), (blockIndex 197), ByShape.mark95, ByShape.mark197, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27638,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28779,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 95), (blockIndex 198), ByShape.mark95, ByShape.mark198, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28806,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 95), (blockIndex 199), ByShape.mark95, ByShape.mark199, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27647,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 95), (blockIndex 200), ByShape.mark95, ByShape.mark200, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27662,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28813,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 95), (blockIndex 201), ByShape.mark95, ByShape.mark201, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27665,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 95), (blockIndex 202), ByShape.mark95, ByShape.mark202, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27666,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 95), (blockIndex 203), ByShape.mark95, ByShape.mark203, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27667,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28816,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 95), (blockIndex 204), ByShape.mark95, ByShape.mark204, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27694,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 95), (blockIndex 205), ByShape.mark95, ByShape.mark205, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 95), (blockIndex 206), ByShape.mark95, ByShape.mark206, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28876,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 95), (blockIndex 207), ByShape.mark95, ByShape.mark207, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28891,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 95), (blockIndex 208), ByShape.mark95, ByShape.mark208, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v28846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 95), (blockIndex 209), ByShape.mark95, ByShape.mark209, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28896,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 95), (blockIndex 210), ByShape.mark95, ByShape.mark210, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28893,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8320
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8352


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 95), (blockIndex 211), ByShape.mark95, ByShape.mark211, ByShape.template373, [
      (EN.Certificate.SharedKeys.v27715,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
      (EN.Certificate.SharedKeys.v28894,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 95), (blockIndex 212), ByShape.mark95, ByShape.mark212, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27968,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29495,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 95), (blockIndex 213), ByShape.mark95, ByShape.mark213, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29525,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 95), (blockIndex 214), ByShape.mark95, ByShape.mark214, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27978,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29516,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 95), (blockIndex 215), ByShape.mark95, ByShape.mark215, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27995,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29533,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 95), (blockIndex 216), ByShape.mark95, ByShape.mark216, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27999,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29539,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 95), (blockIndex 217), ByShape.mark95, ByShape.mark217, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27997,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29534,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 95), (blockIndex 218), ByShape.mark95, ByShape.mark218, ByShape.template374, [
       (EN.Certificate.SharedKeys.v28000,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29536,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 95), (blockIndex 219), ByShape.mark95, ByShape.mark219, ByShape.template374, [
       (EN.Certificate.SharedKeys.v28001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29537,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 95), (blockIndex 220), ByShape.mark95, ByShape.mark220, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29586,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 95), (blockIndex 221), ByShape.mark95, ByShape.mark221, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 95), (blockIndex 222), ByShape.mark95, ByShape.mark222, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28045,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 95), (blockIndex 223), ByShape.mark95, ByShape.mark223, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28053,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29624,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 95), (blockIndex 224), ByShape.mark95, ByShape.mark224, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v29574,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 95), (blockIndex 225), ByShape.mark95, ByShape.mark225, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28057,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29630,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 95), (blockIndex 226), ByShape.mark95, ByShape.mark226, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28055,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 95), (blockIndex 227), ByShape.mark95, ByShape.mark227, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28058,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29627,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 95), (blockIndex 228), ByShape.mark95, ByShape.mark228, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28059,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29628,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 95), (blockIndex 229), ByShape.mark95, ByShape.mark229, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29824,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30082,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 95), (blockIndex 230), ByShape.mark95, ByShape.mark230, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29833,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30092,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 95), (blockIndex 231), ByShape.mark95, ByShape.mark231, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29833,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30101,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 95), (blockIndex 232), ByShape.mark95, ByShape.mark232, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29840,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30109,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 95), (blockIndex 233), ByShape.mark95, ByShape.mark233, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30116,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 95), (blockIndex 234), ByShape.mark95, ByShape.mark234, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29841,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30111,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 95), (blockIndex 235), ByShape.mark95, ByShape.mark235, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29841,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30112,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 95), (blockIndex 236), ByShape.mark95, ByShape.mark236, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30113,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 95), (blockIndex 237), ByShape.mark95, ByShape.mark237, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 95), (blockIndex 238), ByShape.mark95, ByShape.mark238, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v30183,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 95), (blockIndex 239), ByShape.mark95, ByShape.mark239, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 95), (blockIndex 240), ByShape.mark95, ByShape.mark240, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29886,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30200,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 95), (blockIndex 241), ByShape.mark95, ByShape.mark241, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29861,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30150,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 95), (blockIndex 242), ByShape.mark95, ByShape.mark242, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29890,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8352
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8384


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 95), (blockIndex 243), ByShape.mark95, ByShape.mark243, ByShape.template377, [
      (EN.Certificate.SharedKeys.v29887,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
      (EN.Certificate.SharedKeys.v30202,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 95), (blockIndex 244), ByShape.mark95, ByShape.mark244, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29887,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30203,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 95), (blockIndex 245), ByShape.mark95, ByShape.mark245, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29888,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 95), (blockIndex 246), ByShape.mark95, ByShape.mark246, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30071,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30240,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 95), (blockIndex 247), ByShape.mark95, ByShape.mark247, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30101,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30251,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 95), (blockIndex 248), ByShape.mark95, ByShape.mark248, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30092,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30251,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 95), (blockIndex 249), ByShape.mark95, ByShape.mark249, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30109,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30258,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 95), (blockIndex 250), ByShape.mark95, ByShape.mark250, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30115,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30261,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 95), (blockIndex 251), ByShape.mark95, ByShape.mark251, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30110,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30245,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1028)]⟩,
     ⟨(blockIndex 95), (blockIndex 252), ByShape.mark95, ByShape.mark252, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30112,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30254,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 95), (blockIndex 253), ByShape.mark95, ByShape.mark253, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30111,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30254,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1028)]⟩,
     ⟨(blockIndex 95), (blockIndex 254), ByShape.mark95, ByShape.mark254, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30113,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30259,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 95), (blockIndex 255), ByShape.mark95, ByShape.mark255, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30162,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30276,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 95), (blockIndex 256), ByShape.mark95, ByShape.mark256, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30287,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 95), (blockIndex 257), ByShape.mark95, ByShape.mark257, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30183,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30287,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 95), (blockIndex 258), ByShape.mark95, ByShape.mark258, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30200,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30294,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 95), (blockIndex 259), ByShape.mark95, ByShape.mark259, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30150,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30269,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 95), (blockIndex 260), ByShape.mark95, ByShape.mark260, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30297,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 95), (blockIndex 261), ByShape.mark95, ByShape.mark261, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30201,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30281,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 95), (blockIndex 262), ByShape.mark95, ByShape.mark262, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30203,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30290,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1034)]⟩,
     ⟨(blockIndex 95), (blockIndex 263), ByShape.mark95, ByShape.mark263, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30202,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30290,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 95), (blockIndex 264), ByShape.mark95, ByShape.mark264, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30295,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 96), (blockIndex 96), ByShape.mark96, ByShape.mark96, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19309,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23128,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 96), (blockIndex 97), ByShape.mark96, ByShape.mark97, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19314,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23134,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 96), (blockIndex 98), ByShape.mark96, ByShape.mark98, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19313,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23133,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 96), (blockIndex 99), ByShape.mark96, ByShape.mark99, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19316,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 96), (blockIndex 111), ByShape.mark96, ByShape.mark111, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25727,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v26383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 96), (blockIndex 112), ByShape.mark96, ByShape.mark112, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25732,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v26393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 96), (blockIndex 113), ByShape.mark96, ByShape.mark113, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25731,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v26391,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 96), (blockIndex 114), ByShape.mark96, ByShape.mark114, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25732,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v26392,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 96), (blockIndex 115), ByShape.mark96, ByShape.mark115, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26318,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27197,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 96), (blockIndex 116), ByShape.mark96, ByShape.mark116, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26338,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27198,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove769)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8384
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8416


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 96), (blockIndex 117), ByShape.mark96, ByShape.mark117, ByShape.template366, [
      (EN.Certificate.SharedKeys.v26328,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
      (EN.Certificate.SharedKeys.v27199,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 96), (blockIndex 118), ByShape.mark96, ByShape.mark118, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26339,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27200,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 96), (blockIndex 119), ByShape.mark96, ByShape.mark119, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26342,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 96), (blockIndex 120), ByShape.mark96, ByShape.mark120, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26340,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27202,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 96), (blockIndex 121), ByShape.mark96, ByShape.mark121, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26344,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27203,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 96), (blockIndex 122), ByShape.mark96, ByShape.mark122, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26343,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 96), (blockIndex 123), ByShape.mark96, ByShape.mark123, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26385,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27248,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 96), (blockIndex 124), ByShape.mark96, ByShape.mark124, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26396,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v27249,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 96), (blockIndex 125), ByShape.mark96, ByShape.mark125, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26395,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27250,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 96), (blockIndex 126), ByShape.mark96, ByShape.mark126, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v27251,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 96), (blockIndex 127), ByShape.mark96, ByShape.mark127, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v27240,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 96), (blockIndex 128), ByShape.mark96, ByShape.mark128, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26402,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v27258,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 96), (blockIndex 129), ByShape.mark96, ByShape.mark129, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26398,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v27253,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 96), (blockIndex 130), ByShape.mark96, ByShape.mark130, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26400,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v27254,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 96), (blockIndex 131), ByShape.mark96, ByShape.mark131, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26399,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v27255,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 96), (blockIndex 161), ByShape.mark96, ByShape.mark161, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25025,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove363),
       (EN.Certificate.SharedKeys.v27375,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 96), (blockIndex 162), ByShape.mark96, ByShape.mark162, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25031,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove363),
       (EN.Certificate.SharedKeys.v27381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove835)]⟩,
     ⟨(blockIndex 96), (blockIndex 163), ByShape.mark96, ByShape.mark163, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25030,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove363),
       (EN.Certificate.SharedKeys.v27380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove835)]⟩,
     ⟨(blockIndex 96), (blockIndex 164), ByShape.mark96, ByShape.mark164, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove363),
       (EN.Certificate.SharedKeys.v27381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove837)]⟩,
     ⟨(blockIndex 96), (blockIndex 176), ByShape.mark96, ByShape.mark176, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27691,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove374),
       (EN.Certificate.SharedKeys.v28032,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 96), (blockIndex 177), ByShape.mark96, ByShape.mark177, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove374),
       (EN.Certificate.SharedKeys.v28042,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 96), (blockIndex 178), ByShape.mark96, ByShape.mark178, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove374),
       (EN.Certificate.SharedKeys.v28040,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 96), (blockIndex 179), ByShape.mark96, ByShape.mark179, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove374),
       (EN.Certificate.SharedKeys.v28041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 96), (blockIndex 180), ByShape.mark96, ByShape.mark180, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 96), (blockIndex 181), ByShape.mark96, ByShape.mark181, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 96), (blockIndex 182), ByShape.mark96, ByShape.mark182, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28778,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29494,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 96), (blockIndex 183), ByShape.mark96, ByShape.mark183, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28779,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29495,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 96), (blockIndex 184), ByShape.mark96, ByShape.mark184, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29502,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 96), (blockIndex 185), ByShape.mark96, ByShape.mark185, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28780,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29497,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 96), (blockIndex 186), ByShape.mark96, ByShape.mark186, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28781,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 96), (blockIndex 187), ByShape.mark96, ByShape.mark187, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28782,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29499,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 96), (blockIndex 188), ByShape.mark96, ByShape.mark188, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28854,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8416
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8448


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 96), (blockIndex 189), ByShape.mark96, ByShape.mark189, ByShape.template371, [
      (EN.Certificate.SharedKeys.v28855,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
      (EN.Certificate.SharedKeys.v29584,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 96), (blockIndex 190), ByShape.mark96, ByShape.mark190, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28856,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 96), (blockIndex 191), ByShape.mark96, ByShape.mark191, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29586,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 96), (blockIndex 192), ByShape.mark96, ByShape.mark192, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 96), (blockIndex 193), ByShape.mark96, ByShape.mark193, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28863,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 96), (blockIndex 194), ByShape.mark96, ByShape.mark194, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28858,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29588,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 96), (blockIndex 195), ByShape.mark96, ByShape.mark195, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28859,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 96), (blockIndex 196), ByShape.mark96, ByShape.mark196, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28860,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29590,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 96), (blockIndex 197), ByShape.mark96, ByShape.mark197, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27637,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 96), (blockIndex 198), ByShape.mark96, ByShape.mark198, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27656,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28788,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 96), (blockIndex 199), ByShape.mark96, ByShape.mark199, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27646,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28787,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 96), (blockIndex 200), ByShape.mark96, ByShape.mark200, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28789,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 96), (blockIndex 201), ByShape.mark96, ByShape.mark201, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28794,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 96), (blockIndex 202), ByShape.mark96, ByShape.mark202, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27659,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28791,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 96), (blockIndex 203), ByShape.mark96, ByShape.mark203, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27660,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28792,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 96), (blockIndex 204), ByShape.mark96, ByShape.mark204, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27693,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28854,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 96), (blockIndex 205), ByShape.mark96, ByShape.mark205, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v28866,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 96), (blockIndex 206), ByShape.mark96, ByShape.mark206, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 96), (blockIndex 207), ByShape.mark96, ByShape.mark207, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v28867,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 96), (blockIndex 208), ByShape.mark96, ByShape.mark208, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27692,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v28843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 96), (blockIndex 209), ByShape.mark96, ByShape.mark209, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v28872,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 96), (blockIndex 210), ByShape.mark96, ByShape.mark210, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27705,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v28869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 96), (blockIndex 211), ByShape.mark96, ByShape.mark211, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27706,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v28870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 96), (blockIndex 212), ByShape.mark96, ByShape.mark212, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27967,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 96), (blockIndex 213), ByShape.mark96, ByShape.mark213, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29505,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 96), (blockIndex 214), ByShape.mark96, ByShape.mark214, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27977,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29504,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 96), (blockIndex 215), ByShape.mark96, ByShape.mark215, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29506,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 96), (blockIndex 216), ByShape.mark96, ByShape.mark216, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29512,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 96), (blockIndex 217), ByShape.mark96, ByShape.mark217, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29507,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 96), (blockIndex 218), ByShape.mark96, ByShape.mark218, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27992,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29509,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 96), (blockIndex 219), ByShape.mark96, ByShape.mark219, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27993,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29510,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 96), (blockIndex 220), ByShape.mark96, ByShape.mark220, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8448
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8480


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 96), (blockIndex 221), ByShape.mark96, ByShape.mark221, ByShape.template375, [
      (EN.Certificate.SharedKeys.v28045,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove480),
      (EN.Certificate.SharedKeys.v29596,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 96), (blockIndex 222), ByShape.mark96, ByShape.mark222, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 96), (blockIndex 223), ByShape.mark96, ByShape.mark223, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28046,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v29597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 96), (blockIndex 224), ByShape.mark96, ByShape.mark224, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v29571,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 96), (blockIndex 225), ByShape.mark96, ByShape.mark225, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28051,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v29603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 96), (blockIndex 226), ByShape.mark96, ByShape.mark226, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28047,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v29598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 96), (blockIndex 227), ByShape.mark96, ByShape.mark227, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28048,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v29600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 96), (blockIndex 228), ByShape.mark96, ByShape.mark228, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28049,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v29601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 96), (blockIndex 229), ByShape.mark96, ByShape.mark229, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29821,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30068,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 96), (blockIndex 230), ByShape.mark96, ByShape.mark230, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29822,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30069,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 96), (blockIndex 231), ByShape.mark96, ByShape.mark231, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29823,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30070,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 96), (blockIndex 232), ByShape.mark96, ByShape.mark232, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29824,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30071,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 96), (blockIndex 233), ByShape.mark96, ByShape.mark233, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29830,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30078,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 96), (blockIndex 234), ByShape.mark96, ByShape.mark234, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29825,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30073,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 96), (blockIndex 235), ByShape.mark96, ByShape.mark235, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30074,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 96), (blockIndex 236), ByShape.mark96, ByShape.mark236, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29827,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30075,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 96), (blockIndex 237), ByShape.mark96, ByShape.mark237, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29867,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30159,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 96), (blockIndex 238), ByShape.mark96, ByShape.mark238, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v30160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 96), (blockIndex 239), ByShape.mark96, ByShape.mark239, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v30161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 96), (blockIndex 240), ByShape.mark96, ByShape.mark240, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v30162,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 96), (blockIndex 241), ByShape.mark96, ByShape.mark241, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29859,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v30146,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 96), (blockIndex 242), ByShape.mark96, ByShape.mark242, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29876,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v30169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 96), (blockIndex 243), ByShape.mark96, ByShape.mark243, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29871,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v30164,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 96), (blockIndex 244), ByShape.mark96, ByShape.mark244, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29872,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v30165,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 96), (blockIndex 245), ByShape.mark96, ByShape.mark245, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29873,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v30166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 96), (blockIndex 246), ByShape.mark96, ByShape.mark246, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30068,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30237,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 96), (blockIndex 247), ByShape.mark96, ByShape.mark247, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30081,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30238,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 96), (blockIndex 248), ByShape.mark96, ByShape.mark248, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 96), (blockIndex 249), ByShape.mark96, ByShape.mark249, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30082,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30240,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 96), (blockIndex 250), ByShape.mark96, ByShape.mark250, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30088,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30248,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 96), (blockIndex 251), ByShape.mark96, ByShape.mark251, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30083,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30242,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 96), (blockIndex 252), ByShape.mark96, ByShape.mark252, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30085,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30243,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1027)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8480
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8512


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 96), (blockIndex 253), ByShape.mark96, ByShape.mark253, ByShape.template378, [
      (EN.Certificate.SharedKeys.v30084,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
      (EN.Certificate.SharedKeys.v30244,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 96), (blockIndex 254), ByShape.mark96, ByShape.mark254, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30086,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30245,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 96), (blockIndex 255), ByShape.mark96, ByShape.mark255, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30159,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30273,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 96), (blockIndex 256), ByShape.mark96, ByShape.mark256, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30172,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30274,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 96), (blockIndex 257), ByShape.mark96, ByShape.mark257, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30171,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30275,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 96), (blockIndex 258), ByShape.mark96, ByShape.mark258, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30276,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 96), (blockIndex 259), ByShape.mark96, ByShape.mark259, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30147,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30267,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 96), (blockIndex 260), ByShape.mark96, ByShape.mark260, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30179,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30284,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 96), (blockIndex 261), ByShape.mark96, ByShape.mark261, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30278,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 96), (blockIndex 262), ByShape.mark96, ByShape.mark262, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30176,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30279,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 96), (blockIndex 263), ByShape.mark96, ByShape.mark263, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30280,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 96), (blockIndex 264), ByShape.mark96, ByShape.mark264, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30177,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30281,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 97), (blockIndex 97), ByShape.mark97, ByShape.mark97, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19331,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23162,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 97), (blockIndex 98), ByShape.mark97, ByShape.mark98, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19328,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v23158,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove747)]⟩,
     ⟨(blockIndex 97), (blockIndex 99), ByShape.mark97, ByShape.mark99, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19332,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v23164,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove747)]⟩,
     ⟨(blockIndex 97), (blockIndex 112), ByShape.mark97, ByShape.mark112, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25735,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v26427,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 97), (blockIndex 113), ByShape.mark97, ByShape.mark113, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25736,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove268),
       (EN.Certificate.SharedKeys.v26423,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 97), (blockIndex 114), ByShape.mark97, ByShape.mark114, ByShape.template365, [
       (EN.Certificate.SharedKeys.v25737,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v26426,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 97), (blockIndex 115), ByShape.mark97, ByShape.mark115, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26323,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 97), (blockIndex 116), ByShape.mark97, ByShape.mark116, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27217,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 97), (blockIndex 117), ByShape.mark97, ByShape.mark117, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26333,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27216,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 97), (blockIndex 118), ByShape.mark97, ByShape.mark118, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27222,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 97), (blockIndex 119), ByShape.mark97, ByShape.mark119, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26372,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27237,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 97), (blockIndex 120), ByShape.mark97, ByShape.mark120, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27228,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 97), (blockIndex 121), ByShape.mark97, ByShape.mark121, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26374,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27234,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 97), (blockIndex 122), ByShape.mark97, ByShape.mark122, ByShape.template366, [
       (EN.Certificate.SharedKeys.v26373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v27233,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 97), (blockIndex 123), ByShape.mark97, ByShape.mark123, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26390,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27257,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 97), (blockIndex 124), ByShape.mark97, ByShape.mark124, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26408,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27268,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 97), (blockIndex 125), ByShape.mark97, ByShape.mark125, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26400,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27267,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 97), (blockIndex 126), ByShape.mark97, ByShape.mark126, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26413,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27273,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 97), (blockIndex 127), ByShape.mark97, ByShape.mark127, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26392,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v27246,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 97), (blockIndex 128), ByShape.mark97, ByShape.mark128, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26424,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27288,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8512
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8544


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 97), (blockIndex 129), ByShape.mark97, ByShape.mark129, ByShape.template367, [
      (EN.Certificate.SharedKeys.v26417,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
      (EN.Certificate.SharedKeys.v27279,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 97), (blockIndex 130), ByShape.mark97, ByShape.mark130, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26425,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v27285,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 97), (blockIndex 131), ByShape.mark97, ByShape.mark131, ByShape.template367, [
       (EN.Certificate.SharedKeys.v26422,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v27284,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 97), (blockIndex 162), ByShape.mark97, ByShape.mark162, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25051,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove363),
       (EN.Certificate.SharedKeys.v27392,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove833)]⟩,
     ⟨(blockIndex 97), (blockIndex 163), ByShape.mark97, ByShape.mark163, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25048,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove362),
       (EN.Certificate.SharedKeys.v27390,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 97), (blockIndex 164), ByShape.mark97, ByShape.mark164, ByShape.template368, [
       (EN.Certificate.SharedKeys.v25052,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove362),
       (EN.Certificate.SharedKeys.v27393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 97), (blockIndex 177), ByShape.mark97, ByShape.mark177, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27725,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove374),
       (EN.Certificate.SharedKeys.v28073,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 97), (blockIndex 178), ByShape.mark97, ByShape.mark178, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27721,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove373),
       (EN.Certificate.SharedKeys.v28069,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 97), (blockIndex 179), ByShape.mark97, ByShape.mark179, ByShape.template369, [
       (EN.Certificate.SharedKeys.v27724,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove373),
       (EN.Certificate.SharedKeys.v28072,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 97), (blockIndex 180), ByShape.mark97, ByShape.mark180, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29513,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 97), (blockIndex 181), ByShape.mark97, ByShape.mark181, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29523,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 97), (blockIndex 182), ByShape.mark97, ByShape.mark182, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29532,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 97), (blockIndex 183), ByShape.mark97, ByShape.mark183, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29540,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 97), (blockIndex 184), ByShape.mark97, ByShape.mark184, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28840,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 97), (blockIndex 185), ByShape.mark97, ByShape.mark185, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28825,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29553,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 97), (blockIndex 186), ByShape.mark97, ByShape.mark186, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28830,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 97), (blockIndex 187), ByShape.mark97, ByShape.mark187, ByShape.template370, [
       (EN.Certificate.SharedKeys.v28834,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29562,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 97), (blockIndex 188), ByShape.mark97, ByShape.mark188, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28873,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 97), (blockIndex 189), ByShape.mark97, ByShape.mark189, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28882,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 97), (blockIndex 190), ByShape.mark97, ByShape.mark190, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28890,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29623,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 97), (blockIndex 191), ByShape.mark97, ByShape.mark191, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28897,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29631,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 97), (blockIndex 192), ByShape.mark97, ByShape.mark192, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28852,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 97), (blockIndex 193), ByShape.mark97, ByShape.mark193, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28918,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29659,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 97), (blockIndex 194), ByShape.mark97, ByShape.mark194, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28903,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 97), (blockIndex 195), ByShape.mark97, ByShape.mark195, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28908,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29649,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 97), (blockIndex 196), ByShape.mark97, ByShape.mark196, ByShape.template371, [
       (EN.Certificate.SharedKeys.v28912,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v29653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 97), (blockIndex 197), ByShape.mark97, ByShape.mark197, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27641,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28784,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 97), (blockIndex 198), ByShape.mark97, ByShape.mark198, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27671,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28811,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 97), (blockIndex 199), ByShape.mark97, ByShape.mark199, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 97), (blockIndex 200), ByShape.mark97, ByShape.mark200, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27665,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 97), (blockIndex 201), ByShape.mark97, ByShape.mark201, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27680,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 97), (blockIndex 202), ByShape.mark97, ByShape.mark202, ByShape.template372, [
       (EN.Certificate.SharedKeys.v27681,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v28829,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8544
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8576


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 97), (blockIndex 203), ByShape.mark97, ByShape.mark203, ByShape.template372, [
      (EN.Certificate.SharedKeys.v27682,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove465),
      (EN.Certificate.SharedKeys.v28833,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 97), (blockIndex 204), ByShape.mark97, ByShape.mark204, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27697,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28862,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 97), (blockIndex 205), ByShape.mark97, ByShape.mark205, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v28889,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 97), (blockIndex 206), ByShape.mark97, ByShape.mark206, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27706,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 97), (blockIndex 207), ByShape.mark97, ByShape.mark207, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28896,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 97), (blockIndex 208), ByShape.mark97, ByShape.mark208, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v28851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 97), (blockIndex 209), ByShape.mark97, ByShape.mark209, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28916,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 97), (blockIndex 210), ByShape.mark97, ByShape.mark210, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27720,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v28907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 97), (blockIndex 211), ByShape.mark97, ByShape.mark211, ByShape.template373, [
       (EN.Certificate.SharedKeys.v27723,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v28911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 97), (blockIndex 212), ByShape.mark97, ByShape.mark212, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27972,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29501,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 97), (blockIndex 213), ByShape.mark97, ByShape.mark213, ByShape.template374, [
       (EN.Certificate.SharedKeys.v28006,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29531,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 97), (blockIndex 214), ByShape.mark97, ByShape.mark214, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27982,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29522,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 97), (blockIndex 215), ByShape.mark97, ByShape.mark215, ByShape.template374, [
       (EN.Certificate.SharedKeys.v27999,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29539,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 97), (blockIndex 216), ByShape.mark97, ByShape.mark216, ByShape.template374, [
       (EN.Certificate.SharedKeys.v28021,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29566,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 97), (blockIndex 217), ByShape.mark97, ByShape.mark217, ByShape.template374, [
       (EN.Certificate.SharedKeys.v28012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29546,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 97), (blockIndex 218), ByShape.mark97, ByShape.mark218, ByShape.template374, [
       (EN.Certificate.SharedKeys.v28022,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29557,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 97), (blockIndex 219), ByShape.mark97, ByShape.mark219, ByShape.template374, [
       (EN.Certificate.SharedKeys.v28023,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v29561,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 97), (blockIndex 220), ByShape.mark97, ByShape.mark220, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28039,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29592,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 97), (blockIndex 221), ByShape.mark97, ByShape.mark221, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28059,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v29622,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 97), (blockIndex 222), ByShape.mark97, ByShape.mark222, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28049,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 97), (blockIndex 223), ByShape.mark97, ByShape.mark223, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28057,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29630,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 97), (blockIndex 224), ByShape.mark97, ByShape.mark224, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v29580,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 97), (blockIndex 225), ByShape.mark97, ByShape.mark225, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28070,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 97), (blockIndex 226), ByShape.mark97, ByShape.mark226, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28063,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29637,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 97), (blockIndex 227), ByShape.mark97, ByShape.mark227, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28068,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove480),
       (EN.Certificate.SharedKeys.v29648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 97), (blockIndex 228), ByShape.mark97, ByShape.mark228, ByShape.template375, [
       (EN.Certificate.SharedKeys.v28071,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v29652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 97), (blockIndex 229), ByShape.mark97, ByShape.mark229, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29829,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30089,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 97), (blockIndex 230), ByShape.mark97, ByShape.mark230, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29839,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30099,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 97), (blockIndex 231), ByShape.mark97, ByShape.mark231, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30108,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 97), (blockIndex 232), ByShape.mark97, ByShape.mark232, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30116,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 97), (blockIndex 233), ByShape.mark97, ByShape.mark233, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29856,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30144,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 97), (blockIndex 234), ByShape.mark97, ByShape.mark234, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29850,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30129,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8576
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives8608


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 97), (blockIndex 235), ByShape.mark97, ByShape.mark235, ByShape.template376, [
      (EN.Certificate.SharedKeys.v29849,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
      (EN.Certificate.SharedKeys.v30134,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 97), (blockIndex 236), ByShape.mark97, ByShape.mark236, ByShape.template376, [
       (EN.Certificate.SharedKeys.v29853,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30138,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 97), (blockIndex 237), ByShape.mark97, ByShape.mark237, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 97), (blockIndex 238), ByShape.mark97, ByShape.mark238, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29885,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v30190,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 97), (blockIndex 239), ByShape.mark97, ByShape.mark239, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30199,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 97), (blockIndex 240), ByShape.mark97, ByShape.mark240, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29890,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 97), (blockIndex 241), ByShape.mark97, ByShape.mark241, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30157,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 97), (blockIndex 242), ByShape.mark97, ByShape.mark242, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29902,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30235,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 97), (blockIndex 243), ByShape.mark97, ByShape.mark243, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29896,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v30220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 97), (blockIndex 244), ByShape.mark97, ByShape.mark244, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29895,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30225,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 97), (blockIndex 245), ByShape.mark97, ByShape.mark245, ByShape.template377, [
       (EN.Certificate.SharedKeys.v29899,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v30229,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 97), (blockIndex 246), ByShape.mark97, ByShape.mark246, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30077,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30247,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 97), (blockIndex 247), ByShape.mark97, ByShape.mark247, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30107,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30257,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 97), (blockIndex 248), ByShape.mark97, ByShape.mark248, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30098,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30256,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 97), (blockIndex 249), ByShape.mark97, ByShape.mark249, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30115,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30261,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 97), (blockIndex 250), ByShape.mark97, ByShape.mark250, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30142,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30264,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 97), (blockIndex 251), ByShape.mark97, ByShape.mark251, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30122,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30247,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1028)]⟩,
     ⟨(blockIndex 97), (blockIndex 252), ByShape.mark97, ByShape.mark252, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30133,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30257,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 97), (blockIndex 253), ByShape.mark97, ByShape.mark253, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30128,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30256,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1028)]⟩,
     ⟨(blockIndex 97), (blockIndex 254), ByShape.mark97, ByShape.mark254, ByShape.template378, [
       (EN.Certificate.SharedKeys.v30137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v30261,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1028)]⟩,
     ⟨(blockIndex 97), (blockIndex 255), ByShape.mark97, ByShape.mark255, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30283,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 97), (blockIndex 256), ByShape.mark97, ByShape.mark256, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30198,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30293,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 97), (blockIndex 257), ByShape.mark97, ByShape.mark257, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30189,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30292,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 97), (blockIndex 258), ByShape.mark97, ByShape.mark258, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30297,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 97), (blockIndex 259), ByShape.mark97, ByShape.mark259, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30156,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30271,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 97), (blockIndex 260), ByShape.mark97, ByShape.mark260, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30233,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30300,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 97), (blockIndex 261), ByShape.mark97, ByShape.mark261, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30213,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30283,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 97), (blockIndex 262), ByShape.mark97, ByShape.mark262, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30224,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30293,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1034)]⟩,
     ⟨(blockIndex 97), (blockIndex 263), ByShape.mark97, ByShape.mark263, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30219,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30292,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 97), (blockIndex 264), ByShape.mark97, ByShape.mark264, ByShape.template379, [
       (EN.Certificate.SharedKeys.v30228,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v30297,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 98), (blockIndex 98), ByShape.mark98, ByShape.mark98, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19327,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23157,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 98), (blockIndex 99), ByShape.mark98, ByShape.mark99, ByShape.template364, [
       (EN.Certificate.SharedKeys.v19330,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v23161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove746)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives8608
end
end
end
