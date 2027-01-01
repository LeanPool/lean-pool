/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block344
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.ActionData
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock344MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock344MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock344.B0009 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives1120


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 204), ByShape.mark6, ByShape.mark204, ByShape.template91, [
      (EN.Certificate.SharedKeys.v11155,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 205), ByShape.mark6, ByShape.mark205, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 206), ByShape.mark6, ByShape.mark206, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 207), ByShape.mark6, ByShape.mark207, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13464,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 6), (blockIndex 208), ByShape.mark6, ByShape.mark208, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13478,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 6), (blockIndex 209), ByShape.mark6, ByShape.mark209, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13471,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 6), (blockIndex 210), ByShape.mark6, ByShape.mark210, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 6), (blockIndex 211), ByShape.mark6, ByShape.mark211, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13511,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 6), (blockIndex 212), ByShape.mark6, ByShape.mark212, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 6), (blockIndex 213), ByShape.mark6, ByShape.mark213, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 6), (blockIndex 214), ByShape.mark6, ByShape.mark214, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13490,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 6), (blockIndex 215), ByShape.mark6, ByShape.mark215, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13518,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 6), (blockIndex 216), ByShape.mark6, ByShape.mark216, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13832,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 217), ByShape.mark6, ByShape.mark217, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13852,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 218), ByShape.mark6, ByShape.mark218, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13845,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 219), ByShape.mark6, ByShape.mark219, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13838,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 220), ByShape.mark6, ByShape.mark220, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13859,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 221), ByShape.mark6, ByShape.mark221, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13887,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 222), ByShape.mark6, ByShape.mark222, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13880,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 223), ByShape.mark6, ByShape.mark223, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13873,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 224), ByShape.mark6, ByShape.mark224, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13866,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 225), ByShape.mark6, ByShape.mark225, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13894,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 226), ByShape.mark6, ByShape.mark226, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10376,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 227), ByShape.mark6, ByShape.mark227, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 228), ByShape.mark6, ByShape.mark228, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 229), ByShape.mark6, ByShape.mark229, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 230), ByShape.mark6, ByShape.mark230, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 231), ByShape.mark6, ByShape.mark231, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 232), ByShape.mark6, ByShape.mark232, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 233), ByShape.mark6, ByShape.mark233, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 234), ByShape.mark6, ByShape.mark234, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13462,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 235), ByShape.mark6, ByShape.mark235, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13482,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives1120
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11200


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 167), ByShape.mark61, ByShape.mark167, ByShape.template105, [
      (EN.Certificate.SharedKeys.v28313,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
      (EN.Certificate.SharedKeys.v37252,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 61), (blockIndex 168), ByShape.mark61, ByShape.mark168, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 61), (blockIndex 169), ByShape.mark61, ByShape.mark169, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 61), (blockIndex 170), ByShape.mark61, ByShape.mark170, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 61), (blockIndex 171), ByShape.mark61, ByShape.mark171, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 61), (blockIndex 172), ByShape.mark61, ByShape.mark172, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 61), (blockIndex 173), ByShape.mark61, ByShape.mark173, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27574,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 61), (blockIndex 174), ByShape.mark61, ByShape.mark174, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 61), (blockIndex 175), ByShape.mark61, ByShape.mark175, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27579,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38797,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 61), (blockIndex 176), ByShape.mark61, ByShape.mark176, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38799,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 61), (blockIndex 177), ByShape.mark61, ByShape.mark177, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 61), (blockIndex 178), ByShape.mark61, ByShape.mark178, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27575,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38802,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 61), (blockIndex 179), ByShape.mark61, ByShape.mark179, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38801,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 61), (blockIndex 180), ByShape.mark61, ByShape.mark180, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27580,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 61), (blockIndex 181), ByShape.mark61, ByShape.mark181, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38954,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 61), (blockIndex 182), ByShape.mark61, ByShape.mark182, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 61), (blockIndex 183), ByShape.mark61, ByShape.mark183, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 61), (blockIndex 184), ByShape.mark61, ByShape.mark184, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v38955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 61), (blockIndex 185), ByShape.mark61, ByShape.mark185, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 61), (blockIndex 186), ByShape.mark61, ByShape.mark186, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 61), (blockIndex 187), ByShape.mark61, ByShape.mark187, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v38961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 61), (blockIndex 188), ByShape.mark61, ByShape.mark188, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 61), (blockIndex 189), ByShape.mark61, ByShape.mark189, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31679,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 61), (blockIndex 190), ByShape.mark61, ByShape.mark190, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 61), (blockIndex 191), ByShape.mark61, ByShape.mark191, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 61), (blockIndex 192), ByShape.mark61, ByShape.mark192, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 61), (blockIndex 193), ByShape.mark61, ByShape.mark193, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 61), (blockIndex 194), ByShape.mark61, ByShape.mark194, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 61), (blockIndex 195), ByShape.mark61, ByShape.mark195, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 61), (blockIndex 196), ByShape.mark61, ByShape.mark196, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 61), (blockIndex 197), ByShape.mark61, ByShape.mark197, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 61), (blockIndex 198), ByShape.mark61, ByShape.mark198, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11200
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11232


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 199), ByShape.mark61, ByShape.mark199, ByShape.template113, [
      (EN.Certificate.SharedKeys.v29244,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
      (EN.Certificate.SharedKeys.v37548,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 61), (blockIndex 200), ByShape.mark61, ByShape.mark200, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37547,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 61), (blockIndex 201), ByShape.mark61, ByShape.mark201, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 61), (blockIndex 202), ByShape.mark61, ByShape.mark202, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 61), (blockIndex 203), ByShape.mark61, ByShape.mark203, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37554,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 61), (blockIndex 204), ByShape.mark61, ByShape.mark204, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 61), (blockIndex 205), ByShape.mark61, ByShape.mark205, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37550,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 61), (blockIndex 206), ByShape.mark61, ByShape.mark206, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 61), (blockIndex 207), ByShape.mark61, ByShape.mark207, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29175,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 61), (blockIndex 208), ByShape.mark61, ByShape.mark208, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 61), (blockIndex 209), ByShape.mark61, ByShape.mark209, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 61), (blockIndex 210), ByShape.mark61, ByShape.mark210, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 61), (blockIndex 211), ByShape.mark61, ByShape.mark211, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 61), (blockIndex 212), ByShape.mark61, ByShape.mark212, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 61), (blockIndex 213), ByShape.mark61, ByShape.mark213, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 61), (blockIndex 214), ByShape.mark61, ByShape.mark214, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 61), (blockIndex 215), ByShape.mark61, ByShape.mark215, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 61), (blockIndex 216), ByShape.mark61, ByShape.mark216, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31811,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 61), (blockIndex 217), ByShape.mark61, ByShape.mark217, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 61), (blockIndex 218), ByShape.mark61, ByShape.mark218, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 61), (blockIndex 219), ByShape.mark61, ByShape.mark219, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39825,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 61), (blockIndex 220), ByShape.mark61, ByShape.mark220, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31773,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39828,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 61), (blockIndex 221), ByShape.mark61, ByShape.mark221, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31813,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 61), (blockIndex 222), ByShape.mark61, ByShape.mark222, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31812,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39832,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 61), (blockIndex 223), ByShape.mark61, ByShape.mark223, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 61), (blockIndex 224), ByShape.mark61, ByShape.mark224, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39829,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 61), (blockIndex 225), ByShape.mark61, ByShape.mark225, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31818,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39836,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 61), (blockIndex 226), ByShape.mark61, ByShape.mark226, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32639,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove994)]⟩,
     ⟨(blockIndex 61), (blockIndex 227), ByShape.mark61, ByShape.mark227, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove996)]⟩,
     ⟨(blockIndex 61), (blockIndex 228), ByShape.mark61, ByShape.mark228, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32625,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove994)]⟩,
     ⟨(blockIndex 61), (blockIndex 229), ByShape.mark61, ByShape.mark229, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove994)]⟩,
     ⟨(blockIndex 61), (blockIndex 230), ByShape.mark61, ByShape.mark230, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove994)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11232
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11264


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 231), ByShape.mark61, ByShape.mark231, ByShape.template116, [
      (EN.Certificate.SharedKeys.v32595,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
      (EN.Certificate.SharedKeys.v41130,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 61), (blockIndex 232), ByShape.mark61, ByShape.mark232, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41123,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove994)]⟩,
     ⟨(blockIndex 61), (blockIndex 233), ByShape.mark61, ByShape.mark233, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove995)]⟩,
     ⟨(blockIndex 61), (blockIndex 234), ByShape.mark61, ByShape.mark234, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 61), (blockIndex 235), ByShape.mark61, ByShape.mark235, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 61), (blockIndex 236), ByShape.mark61, ByShape.mark236, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 61), (blockIndex 237), ByShape.mark61, ByShape.mark237, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41190,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 61), (blockIndex 238), ByShape.mark61, ByShape.mark238, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 61), (blockIndex 239), ByShape.mark61, ByShape.mark239, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 61), (blockIndex 240), ByShape.mark61, ByShape.mark240, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 61), (blockIndex 241), ByShape.mark61, ByShape.mark241, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 61), (blockIndex 242), ByShape.mark61, ByShape.mark242, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 61), (blockIndex 243), ByShape.mark61, ByShape.mark243, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 61), (blockIndex 244), ByShape.mark61, ByShape.mark244, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41170,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 61), (blockIndex 245), ByShape.mark61, ByShape.mark245, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35071,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 61), (blockIndex 246), ByShape.mark61, ByShape.mark246, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 61), (blockIndex 247), ByShape.mark61, ByShape.mark247, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 61), (blockIndex 248), ByShape.mark61, ByShape.mark248, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35067,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 61), (blockIndex 249), ByShape.mark61, ByShape.mark249, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 61), (blockIndex 250), ByShape.mark61, ByShape.mark250, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35070,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 61), (blockIndex 251), ByShape.mark61, ByShape.mark251, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35072,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 61), (blockIndex 252), ByShape.mark61, ByShape.mark252, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38404,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 61), (blockIndex 253), ByShape.mark61, ByShape.mark253, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 61), (blockIndex 254), ByShape.mark61, ByShape.mark254, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38412,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 61), (blockIndex 255), ByShape.mark61, ByShape.mark255, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38410,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 61), (blockIndex 256), ByShape.mark61, ByShape.mark256, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 61), (blockIndex 257), ByShape.mark61, ByShape.mark257, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38406,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 61), (blockIndex 258), ByShape.mark61, ByShape.mark258, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38405,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 61), (blockIndex 259), ByShape.mark61, ByShape.mark259, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 61), (blockIndex 260), ByShape.mark61, ByShape.mark260, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38413,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 61), (blockIndex 261), ByShape.mark61, ByShape.mark261, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 61), (blockIndex 262), ByShape.mark61, ByShape.mark262, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v41236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11264
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11296


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 263), ByShape.mark61, ByShape.mark263, ByShape.template120, [
      (EN.Certificate.SharedKeys.v37238,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove426),
      (EN.Certificate.SharedKeys.v41241,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 61), (blockIndex 264), ByShape.mark61, ByShape.mark264, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v41242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 61), (blockIndex 265), ByShape.mark61, ByShape.mark265, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v41229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 61), (blockIndex 266), ByShape.mark61, ByShape.mark266, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 61), (blockIndex 267), ByShape.mark61, ByShape.mark267, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v41239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 61), (blockIndex 268), ByShape.mark61, ByShape.mark268, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v41191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 61), (blockIndex 269), ByShape.mark61, ByShape.mark269, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v41202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 61), (blockIndex 270), ByShape.mark61, ByShape.mark270, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v41212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 61), (blockIndex 271), ByShape.mark61, ByShape.mark271, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38918,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41384,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 61), (blockIndex 272), ByShape.mark61, ByShape.mark272, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38927,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41388,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 61), (blockIndex 273), ByShape.mark61, ByShape.mark273, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 61), (blockIndex 274), ByShape.mark61, ByShape.mark274, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38924,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 61), (blockIndex 275), ByShape.mark61, ByShape.mark275, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38912,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41385,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 61), (blockIndex 276), ByShape.mark61, ByShape.mark276, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38919,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 61), (blockIndex 277), ByShape.mark61, ByShape.mark277, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 61), (blockIndex 278), ByShape.mark61, ByShape.mark278, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38921,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 61), (blockIndex 279), ByShape.mark61, ByShape.mark279, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38925,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 61), (blockIndex 280), ByShape.mark61, ByShape.mark280, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38926,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 61), (blockIndex 281), ByShape.mark61, ByShape.mark281, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 61), (blockIndex 282), ByShape.mark61, ByShape.mark282, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 61), (blockIndex 283), ByShape.mark61, ByShape.mark283, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 61), (blockIndex 284), ByShape.mark61, ByShape.mark284, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 61), (blockIndex 285), ByShape.mark61, ByShape.mark285, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 61), (blockIndex 286), ByShape.mark61, ByShape.mark286, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 61), (blockIndex 287), ByShape.mark61, ByShape.mark287, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 61), (blockIndex 288), ByShape.mark61, ByShape.mark288, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 61), (blockIndex 289), ByShape.mark61, ByShape.mark289, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 61), (blockIndex 290), ByShape.mark61, ByShape.mark290, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 61), (blockIndex 291), ByShape.mark61, ByShape.mark291, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 61), (blockIndex 292), ByShape.mark61, ByShape.mark292, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 61), (blockIndex 293), ByShape.mark61, ByShape.mark293, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39067,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41446,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 61), (blockIndex 294), ByShape.mark61, ByShape.mark294, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11296
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11328


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 295), ByShape.mark61, ByShape.mark295, ByShape.template123, [
      (EN.Certificate.SharedKeys.v39034,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
      (EN.Certificate.SharedKeys.v41442,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 61), (blockIndex 296), ByShape.mark61, ByShape.mark296, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 61), (blockIndex 297), ByShape.mark61, ByShape.mark297, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 61), (blockIndex 298), ByShape.mark61, ByShape.mark298, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 61), (blockIndex 299), ByShape.mark61, ByShape.mark299, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 61), (blockIndex 300), ByShape.mark61, ByShape.mark300, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 61), (blockIndex 301), ByShape.mark61, ByShape.mark301, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39065,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 62), (blockIndex 62), ByShape.mark62, ByShape.mark62, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 62), (blockIndex 63), ByShape.mark62, ByShape.mark63, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 62), (blockIndex 64), ByShape.mark62, ByShape.mark64, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 62), (blockIndex 65), ByShape.mark62, ByShape.mark65, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 62), (blockIndex 66), ByShape.mark62, ByShape.mark66, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v31662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove717)]⟩,
     ⟨(blockIndex 62), (blockIndex 67), ByShape.mark62, ByShape.mark67, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 62), (blockIndex 68), ByShape.mark62, ByShape.mark68, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v31664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove717)]⟩,
     ⟨(blockIndex 62), (blockIndex 69), ByShape.mark62, ByShape.mark69, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31771,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 62), (blockIndex 70), ByShape.mark62, ByShape.mark70, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21161,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31792,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 62), (blockIndex 71), ByShape.mark62, ByShape.mark71, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31793,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 62), (blockIndex 72), ByShape.mark62, ByShape.mark72, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31782,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 62), (blockIndex 73), ByShape.mark62, ByShape.mark73, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 62), (blockIndex 74), ByShape.mark62, ByShape.mark74, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31797,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 62), (blockIndex 75), ByShape.mark62, ByShape.mark75, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31795,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 62), (blockIndex 76), ByShape.mark62, ByShape.mark76, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 62), (blockIndex 77), ByShape.mark62, ByShape.mark77, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 62), (blockIndex 78), ByShape.mark62, ByShape.mark78, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 62), (blockIndex 79), ByShape.mark62, ByShape.mark79, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 62), (blockIndex 80), ByShape.mark62, ByShape.mark80, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 62), (blockIndex 81), ByShape.mark62, ByShape.mark81, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32587,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 62), (blockIndex 82), ByShape.mark62, ByShape.mark82, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 62), (blockIndex 83), ByShape.mark62, ByShape.mark83, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 62), (blockIndex 84), ByShape.mark62, ByShape.mark84, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 62), (blockIndex 85), ByShape.mark62, ByShape.mark85, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32595,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 62), (blockIndex 86), ByShape.mark62, ByShape.mark86, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11328
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11360


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 87), ByShape.mark62, ByShape.mark87, ByShape.template95, [
      (EN.Certificate.SharedKeys.v24218,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
      (EN.Certificate.SharedKeys.v32594,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 62), (blockIndex 88), ByShape.mark62, ByShape.mark88, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 62), (blockIndex 89), ByShape.mark62, ByShape.mark89, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32588,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 62), (blockIndex 90), ByShape.mark62, ByShape.mark90, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32589,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 62), (blockIndex 91), ByShape.mark62, ByShape.mark91, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 62), (blockIndex 92), ByShape.mark62, ByShape.mark92, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 62), (blockIndex 93), ByShape.mark62, ByShape.mark93, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 62), (blockIndex 94), ByShape.mark62, ByShape.mark94, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 62), (blockIndex 95), ByShape.mark62, ByShape.mark95, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 62), (blockIndex 96), ByShape.mark62, ByShape.mark96, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 62), (blockIndex 97), ByShape.mark62, ByShape.mark97, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 62), (blockIndex 98), ByShape.mark62, ByShape.mark98, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 62), (blockIndex 99), ByShape.mark62, ByShape.mark99, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 62), (blockIndex 100), ByShape.mark62, ByShape.mark100, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35074,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 62), (blockIndex 101), ByShape.mark62, ByShape.mark101, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35077,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 62), (blockIndex 102), ByShape.mark62, ByShape.mark102, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 62), (blockIndex 103), ByShape.mark62, ByShape.mark103, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 62), (blockIndex 104), ByShape.mark62, ByShape.mark104, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 62), (blockIndex 105), ByShape.mark62, ByShape.mark105, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 62), (blockIndex 106), ByShape.mark62, ByShape.mark106, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 62), (blockIndex 107), ByShape.mark62, ByShape.mark107, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 62), (blockIndex 108), ByShape.mark62, ByShape.mark108, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 62), (blockIndex 109), ByShape.mark62, ByShape.mark109, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37374,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 62), (blockIndex 110), ByShape.mark62, ByShape.mark110, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 62), (blockIndex 111), ByShape.mark62, ByShape.mark111, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 62), (blockIndex 112), ByShape.mark62, ByShape.mark112, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 62), (blockIndex 113), ByShape.mark62, ByShape.mark113, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 62), (blockIndex 114), ByShape.mark62, ByShape.mark114, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 62), (blockIndex 115), ByShape.mark62, ByShape.mark115, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28638,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37375,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 62), (blockIndex 116), ByShape.mark62, ByShape.mark116, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 62), (blockIndex 117), ByShape.mark62, ByShape.mark117, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 62), (blockIndex 118), ByShape.mark62, ByShape.mark118, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11360
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11392


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 119), ByShape.mark62, ByShape.mark119, ByShape.template99, [
      (EN.Certificate.SharedKeys.v28285,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
      (EN.Certificate.SharedKeys.v38301,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 62), (blockIndex 120), ByShape.mark62, ByShape.mark120, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 62), (blockIndex 121), ByShape.mark62, ByShape.mark121, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 62), (blockIndex 122), ByShape.mark62, ByShape.mark122, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 62), (blockIndex 123), ByShape.mark62, ByShape.mark123, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 62), (blockIndex 124), ByShape.mark62, ByShape.mark124, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 62), (blockIndex 125), ByShape.mark62, ByShape.mark125, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38929,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 62), (blockIndex 126), ByShape.mark62, ByShape.mark126, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 62), (blockIndex 127), ByShape.mark62, ByShape.mark127, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38919,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 62), (blockIndex 128), ByShape.mark62, ByShape.mark128, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 62), (blockIndex 129), ByShape.mark62, ByShape.mark129, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 62), (blockIndex 130), ByShape.mark62, ByShape.mark130, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 62), (blockIndex 131), ByShape.mark62, ByShape.mark131, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 62), (blockIndex 132), ByShape.mark62, ByShape.mark132, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 62), (blockIndex 133), ByShape.mark62, ByShape.mark133, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 62), (blockIndex 134), ByShape.mark62, ByShape.mark134, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 62), (blockIndex 135), ByShape.mark62, ByShape.mark135, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 62), (blockIndex 136), ByShape.mark62, ByShape.mark136, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 62), (blockIndex 137), ByShape.mark62, ByShape.mark137, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 62), (blockIndex 138), ByShape.mark62, ByShape.mark138, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 62), (blockIndex 139), ByShape.mark62, ByShape.mark139, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 62), (blockIndex 140), ByShape.mark62, ByShape.mark140, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 62), (blockIndex 141), ByShape.mark62, ByShape.mark141, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 62), (blockIndex 142), ByShape.mark62, ByShape.mark142, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31479,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 62), (blockIndex 143), ByShape.mark62, ByShape.mark143, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31507,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 62), (blockIndex 144), ByShape.mark62, ByShape.mark144, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31508,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 62), (blockIndex 145), ByShape.mark62, ByShape.mark145, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 62), (blockIndex 146), ByShape.mark62, ByShape.mark146, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31482,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 62), (blockIndex 147), ByShape.mark62, ByShape.mark147, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 62), (blockIndex 148), ByShape.mark62, ByShape.mark148, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31488,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 62), (blockIndex 149), ByShape.mark62, ByShape.mark149, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 62), (blockIndex 150), ByShape.mark62, ByShape.mark150, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11392
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11424


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 151), ByShape.mark62, ByShape.mark151, ByShape.template102, [
      (EN.Certificate.SharedKeys.v31511,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
      (EN.Certificate.SharedKeys.v39098,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 62), (blockIndex 152), ByShape.mark62, ByShape.mark152, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09639,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 62), (blockIndex 153), ByShape.mark62, ByShape.mark153, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25779,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 62), (blockIndex 154), ByShape.mark62, ByShape.mark154, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 62), (blockIndex 155), ByShape.mark62, ByShape.mark155, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25782,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 62), (blockIndex 156), ByShape.mark62, ByShape.mark156, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 62), (blockIndex 157), ByShape.mark62, ByShape.mark157, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25754,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 62), (blockIndex 158), ByShape.mark62, ByShape.mark158, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 62), (blockIndex 159), ByShape.mark62, ByShape.mark159, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25767,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove861)]⟩,
     ⟨(blockIndex 62), (blockIndex 160), ByShape.mark62, ByShape.mark160, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 62), (blockIndex 161), ByShape.mark62, ByShape.mark161, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25746,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove863)]⟩,
     ⟨(blockIndex 62), (blockIndex 162), ByShape.mark62, ByShape.mark162, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 62), (blockIndex 163), ByShape.mark62, ByShape.mark163, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 62), (blockIndex 164), ByShape.mark62, ByShape.mark164, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25761,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 62), (blockIndex 165), ByShape.mark62, ByShape.mark165, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 62), (blockIndex 166), ByShape.mark62, ByShape.mark166, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 62), (blockIndex 167), ByShape.mark62, ByShape.mark167, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 62), (blockIndex 168), ByShape.mark62, ByShape.mark168, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 62), (blockIndex 169), ByShape.mark62, ByShape.mark169, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 62), (blockIndex 170), ByShape.mark62, ByShape.mark170, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 62), (blockIndex 171), ByShape.mark62, ByShape.mark171, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 62), (blockIndex 172), ByShape.mark62, ByShape.mark172, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 62), (blockIndex 173), ByShape.mark62, ByShape.mark173, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 62), (blockIndex 174), ByShape.mark62, ByShape.mark174, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27609,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 62), (blockIndex 175), ByShape.mark62, ByShape.mark175, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38808,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 62), (blockIndex 176), ByShape.mark62, ByShape.mark176, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38801,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 62), (blockIndex 177), ByShape.mark62, ByShape.mark177, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 62), (blockIndex 178), ByShape.mark62, ByShape.mark178, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27588,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38818,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 62), (blockIndex 179), ByShape.mark62, ByShape.mark179, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 62), (blockIndex 180), ByShape.mark62, ByShape.mark180, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38822,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 62), (blockIndex 181), ByShape.mark62, ByShape.mark181, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 62), (blockIndex 182), ByShape.mark62, ByShape.mark182, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11424
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11456


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 183), ByShape.mark62, ByShape.mark183, ByShape.template111, [
      (EN.Certificate.SharedKeys.v31693,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
      (EN.Certificate.SharedKeys.v38978,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 62), (blockIndex 184), ByShape.mark62, ByShape.mark184, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v38968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 62), (blockIndex 185), ByShape.mark62, ByShape.mark185, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31657,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 62), (blockIndex 186), ByShape.mark62, ByShape.mark186, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 62), (blockIndex 187), ByShape.mark62, ByShape.mark187, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v38991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 62), (blockIndex 188), ByShape.mark62, ByShape.mark188, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 62), (blockIndex 189), ByShape.mark62, ByShape.mark189, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31696,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 62), (blockIndex 190), ByShape.mark62, ByShape.mark190, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 62), (blockIndex 191), ByShape.mark62, ByShape.mark191, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 62), (blockIndex 192), ByShape.mark62, ByShape.mark192, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 62), (blockIndex 193), ByShape.mark62, ByShape.mark193, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 62), (blockIndex 194), ByShape.mark62, ByShape.mark194, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 62), (blockIndex 195), ByShape.mark62, ByShape.mark195, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 62), (blockIndex 196), ByShape.mark62, ByShape.mark196, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 62), (blockIndex 197), ByShape.mark62, ByShape.mark197, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 62), (blockIndex 198), ByShape.mark62, ByShape.mark198, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37548,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 62), (blockIndex 199), ByShape.mark62, ByShape.mark199, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37563,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 62), (blockIndex 200), ByShape.mark62, ByShape.mark200, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29250,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 62), (blockIndex 201), ByShape.mark62, ByShape.mark201, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37548,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove906)]⟩,
     ⟨(blockIndex 62), (blockIndex 202), ByShape.mark62, ByShape.mark202, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 62), (blockIndex 203), ByShape.mark62, ByShape.mark203, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 62), (blockIndex 204), ByShape.mark62, ByShape.mark204, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 62), (blockIndex 205), ByShape.mark62, ByShape.mark205, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove908)]⟩,
     ⟨(blockIndex 62), (blockIndex 206), ByShape.mark62, ByShape.mark206, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove906)]⟩,
     ⟨(blockIndex 62), (blockIndex 207), ByShape.mark62, ByShape.mark207, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 62), (blockIndex 208), ByShape.mark62, ByShape.mark208, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 62), (blockIndex 209), ByShape.mark62, ByShape.mark209, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29198,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 62), (blockIndex 210), ByShape.mark62, ByShape.mark210, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 62), (blockIndex 211), ByShape.mark62, ByShape.mark211, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 62), (blockIndex 212), ByShape.mark62, ByShape.mark212, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 62), (blockIndex 213), ByShape.mark62, ByShape.mark213, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 62), (blockIndex 214), ByShape.mark62, ByShape.mark214, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11456
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11488


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 215), ByShape.mark62, ByShape.mark215, ByShape.template114, [
      (EN.Certificate.SharedKeys.v29201,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
      (EN.Certificate.SharedKeys.v39015,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 62), (blockIndex 216), ByShape.mark62, ByShape.mark216, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 62), (blockIndex 217), ByShape.mark62, ByShape.mark217, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 62), (blockIndex 218), ByShape.mark62, ByShape.mark218, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39838,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 62), (blockIndex 219), ByShape.mark62, ByShape.mark219, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31839,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 62), (blockIndex 220), ByShape.mark62, ByShape.mark220, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31779,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 62), (blockIndex 221), ByShape.mark62, ByShape.mark221, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39848,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 62), (blockIndex 222), ByShape.mark62, ByShape.mark222, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39846,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 62), (blockIndex 223), ByShape.mark62, ByShape.mark223, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39845,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 62), (blockIndex 224), ByShape.mark62, ByShape.mark224, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 62), (blockIndex 225), ByShape.mark62, ByShape.mark225, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31845,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39848,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 62), (blockIndex 226), ByShape.mark62, ByShape.mark226, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove996)]⟩,
     ⟨(blockIndex 62), (blockIndex 227), ByShape.mark62, ByShape.mark227, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32597,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41125,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove996)]⟩,
     ⟨(blockIndex 62), (blockIndex 228), ByShape.mark62, ByShape.mark228, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32600,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove996)]⟩,
     ⟨(blockIndex 62), (blockIndex 229), ByShape.mark62, ByShape.mark229, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41130,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove996)]⟩,
     ⟨(blockIndex 62), (blockIndex 230), ByShape.mark62, ByShape.mark230, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove996)]⟩,
     ⟨(blockIndex 62), (blockIndex 231), ByShape.mark62, ByShape.mark231, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32588,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41126,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove996)]⟩,
     ⟨(blockIndex 62), (blockIndex 232), ByShape.mark62, ByShape.mark232, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32598,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41122,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove996)]⟩,
     ⟨(blockIndex 62), (blockIndex 233), ByShape.mark62, ByShape.mark233, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41133,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove995)]⟩,
     ⟨(blockIndex 62), (blockIndex 234), ByShape.mark62, ByShape.mark234, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 62), (blockIndex 235), ByShape.mark62, ByShape.mark235, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 62), (blockIndex 236), ByShape.mark62, ByShape.mark236, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 62), (blockIndex 237), ByShape.mark62, ByShape.mark237, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 62), (blockIndex 238), ByShape.mark62, ByShape.mark238, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 62), (blockIndex 239), ByShape.mark62, ByShape.mark239, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41250,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 62), (blockIndex 240), ByShape.mark62, ByShape.mark240, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 62), (blockIndex 241), ByShape.mark62, ByShape.mark241, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 62), (blockIndex 242), ByShape.mark62, ByShape.mark242, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 62), (blockIndex 243), ByShape.mark62, ByShape.mark243, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41170,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 62), (blockIndex 244), ByShape.mark62, ByShape.mark244, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35078,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 62), (blockIndex 245), ByShape.mark62, ByShape.mark245, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 62), (blockIndex 246), ByShape.mark62, ByShape.mark246, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11488
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives1152


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 236), ByShape.mark6, ByShape.mark236, ByShape.template109, [
      (EN.Certificate.SharedKeys.v13509,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 237), ByShape.mark6, ByShape.mark237, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 238), ByShape.mark6, ByShape.mark238, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13476,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 239), ByShape.mark6, ByShape.mark239, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 240), ByShape.mark6, ByShape.mark240, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 241), ByShape.mark6, ByShape.mark241, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13488,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 242), ByShape.mark6, ByShape.mark242, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13516,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 243), ByShape.mark6, ByShape.mark243, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11118,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 244), ByShape.mark6, ByShape.mark244, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 245), ByShape.mark6, ByShape.mark245, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 246), ByShape.mark6, ByShape.mark246, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 247), ByShape.mark6, ByShape.mark247, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 248), ByShape.mark6, ByShape.mark248, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11124,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 6), (blockIndex 249), ByShape.mark6, ByShape.mark249, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 250), ByShape.mark6, ByShape.mark250, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 251), ByShape.mark6, ByShape.mark251, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 252), ByShape.mark6, ByShape.mark252, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 253), ByShape.mark6, ByShape.mark253, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13857,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 254), ByShape.mark6, ByShape.mark254, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13885,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 255), ByShape.mark6, ByShape.mark255, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13878,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 256), ByShape.mark6, ByShape.mark256, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13850,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 257), ByShape.mark6, ByShape.mark257, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 258), ByShape.mark6, ByShape.mark258, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13836,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 6), (blockIndex 259), ByShape.mark6, ByShape.mark259, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13871,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 260), ByShape.mark6, ByShape.mark260, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13864,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 261), ByShape.mark6, ByShape.mark261, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13892,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 262), ByShape.mark6, ByShape.mark262, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 263), ByShape.mark6, ByShape.mark263, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 264), ByShape.mark6, ByShape.mark264, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 6), (blockIndex 265), ByShape.mark6, ByShape.mark265, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 266), ByShape.mark6, ByShape.mark266, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 6), (blockIndex 267), ByShape.mark6, ByShape.mark267, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove65)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives1152
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11520


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 247), ByShape.mark62, ByShape.mark247, ByShape.template118, [
      (EN.Certificate.SharedKeys.v35050,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
      (EN.Certificate.SharedKeys.v41178,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 62), (blockIndex 248), ByShape.mark62, ByShape.mark248, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35070,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v41148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 62), (blockIndex 249), ByShape.mark62, ByShape.mark249, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 62), (blockIndex 250), ByShape.mark62, ByShape.mark250, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 62), (blockIndex 251), ByShape.mark62, ByShape.mark251, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 62), (blockIndex 252), ByShape.mark62, ByShape.mark252, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 62), (blockIndex 253), ByShape.mark62, ByShape.mark253, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38440,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 62), (blockIndex 254), ByShape.mark62, ByShape.mark254, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 62), (blockIndex 255), ByShape.mark62, ByShape.mark255, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38438,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 62), (blockIndex 256), ByShape.mark62, ByShape.mark256, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38402,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 62), (blockIndex 257), ByShape.mark62, ByShape.mark257, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 62), (blockIndex 258), ByShape.mark62, ByShape.mark258, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38413,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v41273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 62), (blockIndex 259), ByShape.mark62, ByShape.mark259, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 62), (blockIndex 260), ByShape.mark62, ByShape.mark260, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38442,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 62), (blockIndex 261), ByShape.mark62, ByShape.mark261, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 62), (blockIndex 262), ByShape.mark62, ByShape.mark262, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v41241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 62), (blockIndex 263), ByShape.mark62, ByShape.mark263, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37248,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 62), (blockIndex 264), ByShape.mark62, ByShape.mark264, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove425),
       (EN.Certificate.SharedKeys.v41262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 62), (blockIndex 265), ByShape.mark62, ByShape.mark265, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 62), (blockIndex 266), ByShape.mark62, ByShape.mark266, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 62), (blockIndex 267), ByShape.mark62, ByShape.mark267, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 62), (blockIndex 268), ByShape.mark62, ByShape.mark268, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove425),
       (EN.Certificate.SharedKeys.v41196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 62), (blockIndex 269), ByShape.mark62, ByShape.mark269, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 62), (blockIndex 270), ByShape.mark62, ByShape.mark270, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 62), (blockIndex 271), ByShape.mark62, ByShape.mark271, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38927,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41388,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 62), (blockIndex 272), ByShape.mark62, ByShape.mark272, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41398,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 62), (blockIndex 273), ByShape.mark62, ByShape.mark273, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 62), (blockIndex 274), ByShape.mark62, ByShape.mark274, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 62), (blockIndex 275), ByShape.mark62, ByShape.mark275, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38917,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 62), (blockIndex 276), ByShape.mark62, ByShape.mark276, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 62), (blockIndex 277), ByShape.mark62, ByShape.mark277, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41400,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 62), (blockIndex 278), ByShape.mark62, ByShape.mark278, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38926,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11520
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11552


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 279), ByShape.mark62, ByShape.mark279, ByShape.template121, [
      (EN.Certificate.SharedKeys.v38950,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
      (EN.Certificate.SharedKeys.v41372,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 62), (blockIndex 280), ByShape.mark62, ByShape.mark280, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 62), (blockIndex 281), ByShape.mark62, ByShape.mark281, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 62), (blockIndex 282), ByShape.mark62, ByShape.mark282, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37391,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 62), (blockIndex 283), ByShape.mark62, ByShape.mark283, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 62), (blockIndex 284), ByShape.mark62, ByShape.mark284, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 62), (blockIndex 285), ByShape.mark62, ByShape.mark285, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 62), (blockIndex 286), ByShape.mark62, ByShape.mark286, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 62), (blockIndex 287), ByShape.mark62, ByShape.mark287, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 62), (blockIndex 288), ByShape.mark62, ByShape.mark288, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 62), (blockIndex 289), ByShape.mark62, ByShape.mark289, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 62), (blockIndex 290), ByShape.mark62, ByShape.mark290, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 62), (blockIndex 291), ByShape.mark62, ByShape.mark291, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 62), (blockIndex 292), ByShape.mark62, ByShape.mark292, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39120,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41455,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 62), (blockIndex 293), ByShape.mark62, ByShape.mark293, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 62), (blockIndex 294), ByShape.mark62, ByShape.mark294, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 62), (blockIndex 295), ByShape.mark62, ByShape.mark295, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 62), (blockIndex 296), ByShape.mark62, ByShape.mark296, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 62), (blockIndex 297), ByShape.mark62, ByShape.mark297, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41410,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 62), (blockIndex 298), ByShape.mark62, ByShape.mark298, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41457,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 62), (blockIndex 299), ByShape.mark62, ByShape.mark299, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 62), (blockIndex 300), ByShape.mark62, ByShape.mark300, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 62), (blockIndex 301), ByShape.mark62, ByShape.mark301, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39118,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41439,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 63), (blockIndex 63), ByShape.mark63, ByShape.mark63, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 63), (blockIndex 64), ByShape.mark63, ByShape.mark64, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 63), (blockIndex 65), ByShape.mark63, ByShape.mark65, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 63), (blockIndex 66), ByShape.mark63, ByShape.mark66, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20193,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v31669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove717)]⟩,
     ⟨(blockIndex 63), (blockIndex 67), ByShape.mark63, ByShape.mark67, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20197,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 63), (blockIndex 68), ByShape.mark63, ByShape.mark68, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v31671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove717)]⟩,
     ⟨(blockIndex 63), (blockIndex 69), ByShape.mark63, ByShape.mark69, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 63), (blockIndex 70), ByShape.mark63, ByShape.mark70, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31793,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 63), (blockIndex 71), ByShape.mark63, ByShape.mark71, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31802,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11552
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11584


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 72), ByShape.mark63, ByShape.mark72, ByShape.template93, [
      (EN.Certificate.SharedKeys.v21157,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
      (EN.Certificate.SharedKeys.v31783,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 63), (blockIndex 73), ByShape.mark63, ByShape.mark73, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 63), (blockIndex 74), ByShape.mark63, ByShape.mark74, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 63), (blockIndex 75), ByShape.mark63, ByShape.mark75, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 63), (blockIndex 76), ByShape.mark63, ByShape.mark76, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31809,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 63), (blockIndex 77), ByShape.mark63, ByShape.mark77, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31807,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 63), (blockIndex 78), ByShape.mark63, ByShape.mark78, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 63), (blockIndex 79), ByShape.mark63, ByShape.mark79, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 63), (blockIndex 80), ByShape.mark63, ByShape.mark80, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 63), (blockIndex 81), ByShape.mark63, ByShape.mark81, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 63), (blockIndex 82), ByShape.mark63, ByShape.mark82, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09735,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 63), (blockIndex 83), ByShape.mark63, ByShape.mark83, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 63), (blockIndex 84), ByShape.mark63, ByShape.mark84, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 63), (blockIndex 85), ByShape.mark63, ByShape.mark85, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 63), (blockIndex 86), ByShape.mark63, ByShape.mark86, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 63), (blockIndex 87), ByShape.mark63, ByShape.mark87, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32638,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 63), (blockIndex 88), ByShape.mark63, ByShape.mark88, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 63), (blockIndex 89), ByShape.mark63, ByShape.mark89, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 63), (blockIndex 90), ByShape.mark63, ByShape.mark90, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32613,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 63), (blockIndex 91), ByShape.mark63, ByShape.mark91, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 63), (blockIndex 92), ByShape.mark63, ByShape.mark92, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 63), (blockIndex 93), ByShape.mark63, ByShape.mark93, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 63), (blockIndex 94), ByShape.mark63, ByShape.mark94, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28297,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 63), (blockIndex 95), ByShape.mark63, ByShape.mark95, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 63), (blockIndex 96), ByShape.mark63, ByShape.mark96, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 63), (blockIndex 97), ByShape.mark63, ByShape.mark97, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 63), (blockIndex 98), ByShape.mark63, ByShape.mark98, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 63), (blockIndex 99), ByShape.mark63, ByShape.mark99, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 63), (blockIndex 100), ByShape.mark63, ByShape.mark100, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35077,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 63), (blockIndex 101), ByShape.mark63, ByShape.mark101, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 63), (blockIndex 102), ByShape.mark63, ByShape.mark102, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35073,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 63), (blockIndex 103), ByShape.mark63, ByShape.mark103, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35065,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11584
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11616


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 104), ByShape.mark63, ByShape.mark104, ByShape.template97, [
      (EN.Certificate.SharedKeys.v25007,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
      (EN.Certificate.SharedKeys.v35073,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 63), (blockIndex 105), ByShape.mark63, ByShape.mark105, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 63), (blockIndex 106), ByShape.mark63, ByShape.mark106, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 63), (blockIndex 107), ByShape.mark63, ByShape.mark107, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28595,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 63), (blockIndex 108), ByShape.mark63, ByShape.mark108, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37374,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 63), (blockIndex 109), ByShape.mark63, ByShape.mark109, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37379,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 63), (blockIndex 110), ByShape.mark63, ByShape.mark110, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 63), (blockIndex 111), ByShape.mark63, ByShape.mark111, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 63), (blockIndex 112), ByShape.mark63, ByShape.mark112, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28629,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 63), (blockIndex 113), ByShape.mark63, ByShape.mark113, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 63), (blockIndex 114), ByShape.mark63, ByShape.mark114, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 63), (blockIndex 115), ByShape.mark63, ByShape.mark115, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 63), (blockIndex 116), ByShape.mark63, ByShape.mark116, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 63), (blockIndex 117), ByShape.mark63, ByShape.mark117, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 63), (blockIndex 118), ByShape.mark63, ByShape.mark118, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 63), (blockIndex 119), ByShape.mark63, ByShape.mark119, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 63), (blockIndex 120), ByShape.mark63, ByShape.mark120, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 63), (blockIndex 121), ByShape.mark63, ByShape.mark121, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28295,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 63), (blockIndex 122), ByShape.mark63, ByShape.mark122, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 63), (blockIndex 123), ByShape.mark63, ByShape.mark123, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 63), (blockIndex 124), ByShape.mark63, ByShape.mark124, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 63), (blockIndex 125), ByShape.mark63, ByShape.mark125, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 63), (blockIndex 126), ByShape.mark63, ByShape.mark126, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 63), (blockIndex 127), ByShape.mark63, ByShape.mark127, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v38920,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 63), (blockIndex 128), ByShape.mark63, ByShape.mark128, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38923,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 63), (blockIndex 129), ByShape.mark63, ByShape.mark129, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 63), (blockIndex 130), ByShape.mark63, ByShape.mark130, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 63), (blockIndex 131), ByShape.mark63, ByShape.mark131, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v38940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 63), (blockIndex 132), ByShape.mark63, ByShape.mark132, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31374,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38944,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 63), (blockIndex 133), ByShape.mark63, ByShape.mark133, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38400,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 63), (blockIndex 134), ByShape.mark63, ByShape.mark134, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 63), (blockIndex 135), ByShape.mark63, ByShape.mark135, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11616
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11648


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 136), ByShape.mark63, ByShape.mark136, ByShape.template101, [
      (EN.Certificate.SharedKeys.v28597,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
      (EN.Certificate.SharedKeys.v38409,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 63), (blockIndex 137), ByShape.mark63, ByShape.mark137, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28624,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 63), (blockIndex 138), ByShape.mark63, ByShape.mark138, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 63), (blockIndex 139), ByShape.mark63, ByShape.mark139, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 63), (blockIndex 140), ByShape.mark63, ByShape.mark140, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 63), (blockIndex 141), ByShape.mark63, ByShape.mark141, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 63), (blockIndex 142), ByShape.mark63, ByShape.mark142, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31480,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 63), (blockIndex 143), ByShape.mark63, ByShape.mark143, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31508,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 63), (blockIndex 144), ByShape.mark63, ByShape.mark144, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31512,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 63), (blockIndex 145), ByShape.mark63, ByShape.mark145, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 63), (blockIndex 146), ByShape.mark63, ByShape.mark146, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 63), (blockIndex 147), ByShape.mark63, ByShape.mark147, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 63), (blockIndex 148), ByShape.mark63, ByShape.mark148, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31489,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 63), (blockIndex 149), ByShape.mark63, ByShape.mark149, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 63), (blockIndex 150), ByShape.mark63, ByShape.mark150, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31505,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39103,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 63), (blockIndex 151), ByShape.mark63, ByShape.mark151, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31514,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39104,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 63), (blockIndex 152), ByShape.mark63, ByShape.mark152, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 63), (blockIndex 153), ByShape.mark63, ByShape.mark153, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25752,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 63), (blockIndex 154), ByShape.mark63, ByShape.mark154, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 63), (blockIndex 155), ByShape.mark63, ByShape.mark155, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25754,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 63), (blockIndex 156), ByShape.mark63, ByShape.mark156, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 63), (blockIndex 157), ByShape.mark63, ByShape.mark157, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25747,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 63), (blockIndex 158), ByShape.mark63, ByShape.mark158, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 63), (blockIndex 159), ByShape.mark63, ByShape.mark159, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25749,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 63), (blockIndex 160), ByShape.mark63, ByShape.mark160, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 63), (blockIndex 161), ByShape.mark63, ByShape.mark161, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove863)]⟩,
     ⟨(blockIndex 63), (blockIndex 162), ByShape.mark63, ByShape.mark162, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 63), (blockIndex 163), ByShape.mark63, ByShape.mark163, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25750,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37042,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 63), (blockIndex 164), ByShape.mark63, ByShape.mark164, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25748,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove863)]⟩,
     ⟨(blockIndex 63), (blockIndex 165), ByShape.mark63, ByShape.mark165, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 63), (blockIndex 166), ByShape.mark63, ByShape.mark166, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 63), (blockIndex 167), ByShape.mark63, ByShape.mark167, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11648
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11680


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 168), ByShape.mark63, ByShape.mark168, ByShape.template105, [
      (EN.Certificate.SharedKeys.v28314,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
      (EN.Certificate.SharedKeys.v37262,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 63), (blockIndex 169), ByShape.mark63, ByShape.mark169, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 63), (blockIndex 170), ByShape.mark63, ByShape.mark170, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37277,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 63), (blockIndex 171), ByShape.mark63, ByShape.mark171, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 63), (blockIndex 172), ByShape.mark63, ByShape.mark172, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37279,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 63), (blockIndex 173), ByShape.mark63, ByShape.mark173, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27579,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38797,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 63), (blockIndex 174), ByShape.mark63, ByShape.mark174, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38808,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 63), (blockIndex 175), ByShape.mark63, ByShape.mark175, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38807,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 63), (blockIndex 176), ByShape.mark63, ByShape.mark176, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 63), (blockIndex 177), ByShape.mark63, ByShape.mark177, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38813,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 63), (blockIndex 178), ByShape.mark63, ByShape.mark178, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27586,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38811,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 63), (blockIndex 179), ByShape.mark63, ByShape.mark179, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27597,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38810,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 63), (blockIndex 180), ByShape.mark63, ByShape.mark180, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 63), (blockIndex 181), ByShape.mark63, ByShape.mark181, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 63), (blockIndex 182), ByShape.mark63, ByShape.mark182, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 63), (blockIndex 183), ByShape.mark63, ByShape.mark183, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31691,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 63), (blockIndex 184), ByShape.mark63, ByShape.mark184, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 63), (blockIndex 185), ByShape.mark63, ByShape.mark185, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 63), (blockIndex 186), ByShape.mark63, ByShape.mark186, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31683,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 63), (blockIndex 187), ByShape.mark63, ByShape.mark187, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v38982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 63), (blockIndex 188), ByShape.mark63, ByShape.mark188, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 63), (blockIndex 189), ByShape.mark63, ByShape.mark189, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 63), (blockIndex 190), ByShape.mark63, ByShape.mark190, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 63), (blockIndex 191), ByShape.mark63, ByShape.mark191, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 63), (blockIndex 192), ByShape.mark63, ByShape.mark192, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37295,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 63), (blockIndex 193), ByShape.mark63, ByShape.mark193, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 63), (blockIndex 194), ByShape.mark63, ByShape.mark194, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37297,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 63), (blockIndex 195), ByShape.mark63, ByShape.mark195, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 63), (blockIndex 196), ByShape.mark63, ByShape.mark196, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 63), (blockIndex 197), ByShape.mark63, ByShape.mark197, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 63), (blockIndex 198), ByShape.mark63, ByShape.mark198, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37547,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 63), (blockIndex 199), ByShape.mark63, ByShape.mark199, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29250,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11680
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11712


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 200), ByShape.mark63, ByShape.mark200, ByShape.template113, [
      (EN.Certificate.SharedKeys.v29248,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
      (EN.Certificate.SharedKeys.v37557,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 63), (blockIndex 201), ByShape.mark63, ByShape.mark201, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37547,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove906)]⟩,
     ⟨(blockIndex 63), (blockIndex 202), ByShape.mark63, ByShape.mark202, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 63), (blockIndex 203), ByShape.mark63, ByShape.mark203, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 63), (blockIndex 204), ByShape.mark63, ByShape.mark204, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 63), (blockIndex 205), ByShape.mark63, ByShape.mark205, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove908)]⟩,
     ⟨(blockIndex 63), (blockIndex 206), ByShape.mark63, ByShape.mark206, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove906)]⟩,
     ⟨(blockIndex 63), (blockIndex 207), ByShape.mark63, ByShape.mark207, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 63), (blockIndex 208), ByShape.mark63, ByShape.mark208, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29198,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 63), (blockIndex 209), ByShape.mark63, ByShape.mark209, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29197,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 63), (blockIndex 210), ByShape.mark63, ByShape.mark210, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 63), (blockIndex 211), ByShape.mark63, ByShape.mark211, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 63), (blockIndex 212), ByShape.mark63, ByShape.mark212, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29190,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 63), (blockIndex 213), ByShape.mark63, ByShape.mark213, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 63), (blockIndex 214), ByShape.mark63, ByShape.mark214, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29155,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 63), (blockIndex 215), ByShape.mark63, ByShape.mark215, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29199,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 63), (blockIndex 216), ByShape.mark63, ByShape.mark216, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 63), (blockIndex 217), ByShape.mark63, ByShape.mark217, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39838,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 63), (blockIndex 218), ByShape.mark63, ByShape.mark218, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39837,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 63), (blockIndex 219), ByShape.mark63, ByShape.mark219, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31838,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 63), (blockIndex 220), ByShape.mark63, ByShape.mark220, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31778,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 63), (blockIndex 221), ByShape.mark63, ByShape.mark221, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31829,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 63), (blockIndex 222), ByShape.mark63, ByShape.mark222, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 63), (blockIndex 223), ByShape.mark63, ByShape.mark223, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31799,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39840,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 63), (blockIndex 224), ByShape.mark63, ByShape.mark224, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 63), (blockIndex 225), ByShape.mark63, ByShape.mark225, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 63), (blockIndex 226), ByShape.mark63, ByShape.mark226, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32625,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove994)]⟩,
     ⟨(blockIndex 63), (blockIndex 227), ByShape.mark63, ByShape.mark227, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32600,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove996)]⟩,
     ⟨(blockIndex 63), (blockIndex 228), ByShape.mark63, ByShape.mark228, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32621,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove994)]⟩,
     ⟨(blockIndex 63), (blockIndex 229), ByShape.mark63, ByShape.mark229, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove995)]⟩,
     ⟨(blockIndex 63), (blockIndex 230), ByShape.mark63, ByShape.mark230, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 63), (blockIndex 231), ByShape.mark63, ByShape.mark231, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove997)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11712
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11744


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 232), ByShape.mark63, ByShape.mark232, ByShape.template116, [
      (EN.Certificate.SharedKeys.v32608,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
      (EN.Certificate.SharedKeys.v41124,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove994)]⟩,
     ⟨(blockIndex 63), (blockIndex 233), ByShape.mark63, ByShape.mark233, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32622,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove995)]⟩,
     ⟨(blockIndex 63), (blockIndex 234), ByShape.mark63, ByShape.mark234, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 63), (blockIndex 235), ByShape.mark63, ByShape.mark235, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 63), (blockIndex 236), ByShape.mark63, ByShape.mark236, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 63), (blockIndex 237), ByShape.mark63, ByShape.mark237, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 63), (blockIndex 238), ByShape.mark63, ByShape.mark238, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38295,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 63), (blockIndex 239), ByShape.mark63, ByShape.mark239, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 63), (blockIndex 240), ByShape.mark63, ByShape.mark240, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 63), (blockIndex 241), ByShape.mark63, ByShape.mark241, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 63), (blockIndex 242), ByShape.mark63, ByShape.mark242, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 63), (blockIndex 243), ByShape.mark63, ByShape.mark243, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35071,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 63), (blockIndex 244), ByShape.mark63, ByShape.mark244, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 63), (blockIndex 245), ByShape.mark63, ByShape.mark245, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 63), (blockIndex 246), ByShape.mark63, ByShape.mark246, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 63), (blockIndex 247), ByShape.mark63, ByShape.mark247, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 63), (blockIndex 248), ByShape.mark63, ByShape.mark248, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35072,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v41149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 63), (blockIndex 249), ByShape.mark63, ByShape.mark249, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 63), (blockIndex 250), ByShape.mark63, ByShape.mark250, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v41155,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 63), (blockIndex 251), ByShape.mark63, ByShape.mark251, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35084,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 63), (blockIndex 252), ByShape.mark63, ByShape.mark252, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38412,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 63), (blockIndex 253), ByShape.mark63, ByShape.mark253, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 63), (blockIndex 254), ByShape.mark63, ByShape.mark254, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 63), (blockIndex 255), ByShape.mark63, ByShape.mark255, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38439,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 63), (blockIndex 256), ByShape.mark63, ByShape.mark256, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38403,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 63), (blockIndex 257), ByShape.mark63, ByShape.mark257, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 63), (blockIndex 258), ByShape.mark63, ByShape.mark258, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v41274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 63), (blockIndex 259), ByShape.mark63, ByShape.mark259, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 63), (blockIndex 260), ByShape.mark63, ByShape.mark260, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v41297,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 63), (blockIndex 261), ByShape.mark63, ByShape.mark261, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 63), (blockIndex 262), ByShape.mark63, ByShape.mark262, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v41242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 63), (blockIndex 263), ByShape.mark63, ByShape.mark263, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove425),
       (EN.Certificate.SharedKeys.v41262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11744
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11776


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 264), ByShape.mark63, ByShape.mark264, ByShape.template120, [
      (EN.Certificate.SharedKeys.v37245,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
      (EN.Certificate.SharedKeys.v41263,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 63), (blockIndex 265), ByShape.mark63, ByShape.mark265, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 63), (blockIndex 266), ByShape.mark63, ByShape.mark266, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41248,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 63), (blockIndex 267), ByShape.mark63, ByShape.mark267, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 63), (blockIndex 268), ByShape.mark63, ByShape.mark268, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove425),
       (EN.Certificate.SharedKeys.v41197,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 63), (blockIndex 269), ByShape.mark63, ByShape.mark269, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 63), (blockIndex 270), ByShape.mark63, ByShape.mark270, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 63), (blockIndex 271), ByShape.mark63, ByShape.mark271, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 63), (blockIndex 272), ByShape.mark63, ByShape.mark272, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 63), (blockIndex 273), ByShape.mark63, ByShape.mark273, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41402,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 63), (blockIndex 274), ByShape.mark63, ByShape.mark274, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 63), (blockIndex 275), ByShape.mark63, ByShape.mark275, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38916,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41391,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 63), (blockIndex 276), ByShape.mark63, ByShape.mark276, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 63), (blockIndex 277), ByShape.mark63, ByShape.mark277, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41401,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 63), (blockIndex 278), ByShape.mark63, ByShape.mark278, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38925,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 63), (blockIndex 279), ByShape.mark63, ByShape.mark279, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38951,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 63), (blockIndex 280), ByShape.mark63, ByShape.mark280, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 63), (blockIndex 281), ByShape.mark63, ByShape.mark281, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 63), (blockIndex 282), ByShape.mark63, ByShape.mark282, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 63), (blockIndex 283), ByShape.mark63, ByShape.mark283, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37393,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 63), (blockIndex 284), ByShape.mark63, ByShape.mark284, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 63), (blockIndex 285), ByShape.mark63, ByShape.mark285, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 63), (blockIndex 286), ByShape.mark63, ByShape.mark286, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 63), (blockIndex 287), ByShape.mark63, ByShape.mark287, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 63), (blockIndex 288), ByShape.mark63, ByShape.mark288, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 63), (blockIndex 289), ByShape.mark63, ByShape.mark289, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 63), (blockIndex 290), ByShape.mark63, ByShape.mark290, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 63), (blockIndex 291), ByShape.mark63, ByShape.mark291, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39067,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41446,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 63), (blockIndex 292), ByShape.mark63, ByShape.mark292, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 63), (blockIndex 293), ByShape.mark63, ByShape.mark293, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39122,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41459,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 63), (blockIndex 294), ByShape.mark63, ByShape.mark294, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41422,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 63), (blockIndex 295), ByShape.mark63, ByShape.mark295, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41448,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11776
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11808


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 296), ByShape.mark63, ByShape.mark296, ByShape.template123, [
      (EN.Certificate.SharedKeys.v39077,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
      (EN.Certificate.SharedKeys.v41454,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 63), (blockIndex 297), ByShape.mark63, ByShape.mark297, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 63), (blockIndex 298), ByShape.mark63, ByShape.mark298, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 63), (blockIndex 299), ByShape.mark63, ByShape.mark299, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39094,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 63), (blockIndex 300), ByShape.mark63, ByShape.mark300, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 63), (blockIndex 301), ByShape.mark63, ByShape.mark301, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39119,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41440,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 64), (blockIndex 64), ByShape.mark64, ByShape.mark64, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 64), (blockIndex 65), ByShape.mark64, ByShape.mark65, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 64), (blockIndex 66), ByShape.mark64, ByShape.mark66, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v31675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove717)]⟩,
     ⟨(blockIndex 64), (blockIndex 67), ByShape.mark64, ByShape.mark67, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20170,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 64), (blockIndex 68), ByShape.mark64, ByShape.mark68, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v31677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove717)]⟩,
     ⟨(blockIndex 64), (blockIndex 69), ByShape.mark64, ByShape.mark69, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31773,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 64), (blockIndex 70), ByShape.mark64, ByShape.mark70, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 64), (blockIndex 71), ByShape.mark64, ByShape.mark71, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 64), (blockIndex 72), ByShape.mark64, ByShape.mark72, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 64), (blockIndex 73), ByShape.mark64, ByShape.mark73, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31811,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 64), (blockIndex 74), ByShape.mark64, ByShape.mark74, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 64), (blockIndex 75), ByShape.mark64, ByShape.mark75, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21133,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31812,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 64), (blockIndex 76), ByShape.mark64, ByShape.mark76, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 64), (blockIndex 77), ByShape.mark64, ByShape.mark77, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 64), (blockIndex 78), ByShape.mark64, ByShape.mark78, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09621,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 64), (blockIndex 79), ByShape.mark64, ByShape.mark79, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 64), (blockIndex 80), ByShape.mark64, ByShape.mark80, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 64), (blockIndex 81), ByShape.mark64, ByShape.mark81, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32595,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 64), (blockIndex 82), ByShape.mark64, ByShape.mark82, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 64), (blockIndex 83), ByShape.mark64, ByShape.mark83, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 64), (blockIndex 84), ByShape.mark64, ByShape.mark84, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 64), (blockIndex 85), ByShape.mark64, ByShape.mark85, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32639,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 64), (blockIndex 86), ByShape.mark64, ByShape.mark86, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 64), (blockIndex 87), ByShape.mark64, ByShape.mark87, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 64), (blockIndex 88), ByShape.mark64, ByShape.mark88, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 64), (blockIndex 89), ByShape.mark64, ByShape.mark89, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11808
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives1184


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 268), ByShape.mark6, ByShape.mark268, ByShape.template126, [
      (EN.Certificate.SharedKeys.v14669,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 6), (blockIndex 269), ByShape.mark6, ByShape.mark269, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 270), ByShape.mark6, ByShape.mark270, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 271), ByShape.mark6, ByShape.mark271, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14726,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 272), ByShape.mark6, ByShape.mark272, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14740,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 273), ByShape.mark6, ByShape.mark273, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 274), ByShape.mark6, ByShape.mark274, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 275), ByShape.mark6, ByShape.mark275, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14765,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 276), ByShape.mark6, ByShape.mark276, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14779,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 277), ByShape.mark6, ByShape.mark277, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 278), ByShape.mark6, ByShape.mark278, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 6), (blockIndex 279), ByShape.mark6, ByShape.mark279, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14758,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 280), ByShape.mark6, ByShape.mark280, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14751,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 281), ByShape.mark6, ByShape.mark281, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 6), (blockIndex 282), ByShape.mark6, ByShape.mark282, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 6), (blockIndex 283), ByShape.mark6, ByShape.mark283, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14776,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 6), (blockIndex 284), ByShape.mark6, ByShape.mark284, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 6), (blockIndex 285), ByShape.mark6, ByShape.mark285, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14730,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 6), (blockIndex 286), ByShape.mark6, ByShape.mark286, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14691,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 6), (blockIndex 287), ByShape.mark6, ByShape.mark287, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 6), (blockIndex 288), ByShape.mark6, ByShape.mark288, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14755,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 6), (blockIndex 289), ByShape.mark6, ByShape.mark289, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 6), (blockIndex 290), ByShape.mark6, ByShape.mark290, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14748,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 6), (blockIndex 291), ByShape.mark6, ByShape.mark291, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 6), (blockIndex 292), ByShape.mark6, ByShape.mark292, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 293), ByShape.mark6, ByShape.mark293, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 294), ByShape.mark6, ByShape.mark294, ByShape.template129, [
       (EN.Certificate.SharedKeys.v14918,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 295), ByShape.mark6, ByShape.mark295, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 6), (blockIndex 296), ByShape.mark6, ByShape.mark296, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 6), (blockIndex 297), ByShape.mark6, ByShape.mark297, ByShape.template129, [
       (EN.Certificate.SharedKeys.v14917,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 6), (blockIndex 298), ByShape.mark6, ByShape.mark298, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15067,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 6), (blockIndex 299), ByShape.mark6, ByShape.mark299, ByShape.template129, [
       (EN.Certificate.SharedKeys.v14979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives1184
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11840


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 90), ByShape.mark64, ByShape.mark90, ByShape.template95, [
      (EN.Certificate.SharedKeys.v24222,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
      (EN.Certificate.SharedKeys.v32612,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 64), (blockIndex 91), ByShape.mark64, ByShape.mark91, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 64), (blockIndex 92), ByShape.mark64, ByShape.mark92, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 64), (blockIndex 93), ByShape.mark64, ByShape.mark93, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 64), (blockIndex 94), ByShape.mark64, ByShape.mark94, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 64), (blockIndex 95), ByShape.mark64, ByShape.mark95, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 64), (blockIndex 96), ByShape.mark64, ByShape.mark96, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 64), (blockIndex 97), ByShape.mark64, ByShape.mark97, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 64), (blockIndex 98), ByShape.mark64, ByShape.mark98, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28295,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 64), (blockIndex 99), ByShape.mark64, ByShape.mark99, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 64), (blockIndex 100), ByShape.mark64, ByShape.mark100, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 64), (blockIndex 101), ByShape.mark64, ByShape.mark101, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35073,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 64), (blockIndex 102), ByShape.mark64, ByShape.mark102, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 64), (blockIndex 103), ByShape.mark64, ByShape.mark103, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 64), (blockIndex 104), ByShape.mark64, ByShape.mark104, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35067,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 64), (blockIndex 105), ByShape.mark64, ByShape.mark105, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 64), (blockIndex 106), ByShape.mark64, ByShape.mark106, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35070,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 64), (blockIndex 107), ByShape.mark64, ByShape.mark107, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28589,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 64), (blockIndex 108), ByShape.mark64, ByShape.mark108, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 64), (blockIndex 109), ByShape.mark64, ByShape.mark109, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 64), (blockIndex 110), ByShape.mark64, ByShape.mark110, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 64), (blockIndex 111), ByShape.mark64, ByShape.mark111, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 64), (blockIndex 112), ByShape.mark64, ByShape.mark112, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 64), (blockIndex 113), ByShape.mark64, ByShape.mark113, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28600,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 64), (blockIndex 114), ByShape.mark64, ByShape.mark114, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 64), (blockIndex 115), ByShape.mark64, ByShape.mark115, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 64), (blockIndex 116), ByShape.mark64, ByShape.mark116, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 64), (blockIndex 117), ByShape.mark64, ByShape.mark117, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 64), (blockIndex 118), ByShape.mark64, ByShape.mark118, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 64), (blockIndex 119), ByShape.mark64, ByShape.mark119, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 64), (blockIndex 120), ByShape.mark64, ByShape.mark120, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 64), (blockIndex 121), ByShape.mark64, ByShape.mark121, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11840
end
end
end

/- ENReplay.Batches.ProofsBlock344.B0012 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11872


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 122), ByShape.mark64, ByShape.mark122, ByShape.template99, [
      (EN.Certificate.SharedKeys.v28283,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
      (EN.Certificate.SharedKeys.v38303,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 64), (blockIndex 123), ByShape.mark64, ByShape.mark123, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 64), (blockIndex 124), ByShape.mark64, ByShape.mark124, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38912,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 64), (blockIndex 125), ByShape.mark64, ByShape.mark125, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 64), (blockIndex 126), ByShape.mark64, ByShape.mark126, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38923,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 64), (blockIndex 127), ByShape.mark64, ByShape.mark127, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v38921,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 64), (blockIndex 128), ByShape.mark64, ByShape.mark128, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38918,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 64), (blockIndex 129), ByShape.mark64, ByShape.mark129, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38920,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 64), (blockIndex 130), ByShape.mark64, ByShape.mark130, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38927,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 64), (blockIndex 131), ByShape.mark64, ByShape.mark131, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v38924,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 64), (blockIndex 132), ByShape.mark64, ByShape.mark132, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38925,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 64), (blockIndex 133), ByShape.mark64, ByShape.mark133, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28589,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 64), (blockIndex 134), ByShape.mark64, ByShape.mark134, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 64), (blockIndex 135), ByShape.mark64, ByShape.mark135, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28597,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 64), (blockIndex 136), ByShape.mark64, ByShape.mark136, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28588,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38404,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 64), (blockIndex 137), ByShape.mark64, ByShape.mark137, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38407,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 64), (blockIndex 138), ByShape.mark64, ByShape.mark138, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28590,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38405,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 64), (blockIndex 139), ByShape.mark64, ByShape.mark139, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 64), (blockIndex 140), ByShape.mark64, ByShape.mark140, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28594,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38410,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 64), (blockIndex 141), ByShape.mark64, ByShape.mark141, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28598,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38413,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 64), (blockIndex 142), ByShape.mark64, ByShape.mark142, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31474,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 64), (blockIndex 143), ByShape.mark64, ByShape.mark143, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31482,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 64), (blockIndex 144), ByShape.mark64, ByShape.mark144, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 64), (blockIndex 145), ByShape.mark64, ByShape.mark145, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31481,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 64), (blockIndex 146), ByShape.mark64, ByShape.mark146, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31473,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 64), (blockIndex 147), ByShape.mark64, ByShape.mark147, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31476,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 64), (blockIndex 148), ByShape.mark64, ByShape.mark148, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31475,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 64), (blockIndex 149), ByShape.mark64, ByShape.mark149, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31479,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 64), (blockIndex 150), ByShape.mark64, ByShape.mark150, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31478,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 64), (blockIndex 151), ByShape.mark64, ByShape.mark151, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 64), (blockIndex 152), ByShape.mark64, ByShape.mark152, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09620,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 64), (blockIndex 153), ByShape.mark64, ByShape.mark153, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25765,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11872
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11904


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 154), ByShape.mark64, ByShape.mark154, ByShape.template103, [
      (EN.Certificate.SharedKeys.v09654,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 64), (blockIndex 155), ByShape.mark64, ByShape.mark155, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25767,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove861)]⟩,
     ⟨(blockIndex 64), (blockIndex 156), ByShape.mark64, ByShape.mark156, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 64), (blockIndex 157), ByShape.mark64, ByShape.mark157, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25749,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 64), (blockIndex 158), ByShape.mark64, ByShape.mark158, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 64), (blockIndex 159), ByShape.mark64, ByShape.mark159, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove861)]⟩,
     ⟨(blockIndex 64), (blockIndex 160), ByShape.mark64, ByShape.mark160, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09626,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 64), (blockIndex 161), ByShape.mark64, ByShape.mark161, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove861)]⟩,
     ⟨(blockIndex 64), (blockIndex 162), ByShape.mark64, ByShape.mark162, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 64), (blockIndex 163), ByShape.mark64, ByShape.mark163, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove861)]⟩,
     ⟨(blockIndex 64), (blockIndex 164), ByShape.mark64, ByShape.mark164, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25756,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove861)]⟩,
     ⟨(blockIndex 64), (blockIndex 165), ByShape.mark64, ByShape.mark165, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 64), (blockIndex 166), ByShape.mark64, ByShape.mark166, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 64), (blockIndex 167), ByShape.mark64, ByShape.mark167, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 64), (blockIndex 168), ByShape.mark64, ByShape.mark168, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 64), (blockIndex 169), ByShape.mark64, ByShape.mark169, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 64), (blockIndex 170), ByShape.mark64, ByShape.mark170, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 64), (blockIndex 171), ByShape.mark64, ByShape.mark171, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 64), (blockIndex 172), ByShape.mark64, ByShape.mark172, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 64), (blockIndex 173), ByShape.mark64, ByShape.mark173, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38799,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 64), (blockIndex 174), ByShape.mark64, ByShape.mark174, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38801,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 64), (blockIndex 175), ByShape.mark64, ByShape.mark175, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 64), (blockIndex 176), ByShape.mark64, ByShape.mark176, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 64), (blockIndex 177), ByShape.mark64, ByShape.mark177, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 64), (blockIndex 178), ByShape.mark64, ByShape.mark178, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38802,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 64), (blockIndex 179), ByShape.mark64, ByShape.mark179, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 64), (blockIndex 180), ByShape.mark64, ByShape.mark180, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27563,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 64), (blockIndex 181), ByShape.mark64, ByShape.mark181, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 64), (blockIndex 182), ByShape.mark64, ByShape.mark182, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31657,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 64), (blockIndex 183), ByShape.mark64, ByShape.mark183, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 64), (blockIndex 184), ByShape.mark64, ByShape.mark184, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v38969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 64), (blockIndex 185), ByShape.mark64, ByShape.mark185, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11904
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11936


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 186), ByShape.mark64, ByShape.mark186, ByShape.template111, [
      (EN.Certificate.SharedKeys.v31654,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
      (EN.Certificate.SharedKeys.v39001,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 64), (blockIndex 187), ByShape.mark64, ByShape.mark187, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v38999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 64), (blockIndex 188), ByShape.mark64, ByShape.mark188, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 64), (blockIndex 189), ByShape.mark64, ByShape.mark189, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v39003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 64), (blockIndex 190), ByShape.mark64, ByShape.mark190, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 64), (blockIndex 191), ByShape.mark64, ByShape.mark191, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 64), (blockIndex 192), ByShape.mark64, ByShape.mark192, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 64), (blockIndex 193), ByShape.mark64, ByShape.mark193, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37250,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 64), (blockIndex 194), ByShape.mark64, ByShape.mark194, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 64), (blockIndex 195), ByShape.mark64, ByShape.mark195, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 64), (blockIndex 196), ByShape.mark64, ByShape.mark196, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 64), (blockIndex 197), ByShape.mark64, ByShape.mark197, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 64), (blockIndex 198), ByShape.mark64, ByShape.mark198, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 64), (blockIndex 199), ByShape.mark64, ByShape.mark199, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 64), (blockIndex 200), ByShape.mark64, ByShape.mark200, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 64), (blockIndex 201), ByShape.mark64, ByShape.mark201, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37550,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove906)]⟩,
     ⟨(blockIndex 64), (blockIndex 202), ByShape.mark64, ByShape.mark202, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 64), (blockIndex 203), ByShape.mark64, ByShape.mark203, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 64), (blockIndex 204), ByShape.mark64, ByShape.mark204, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37548,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 64), (blockIndex 205), ByShape.mark64, ByShape.mark205, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 64), (blockIndex 206), ByShape.mark64, ByShape.mark206, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 64), (blockIndex 207), ByShape.mark64, ByShape.mark207, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 64), (blockIndex 208), ByShape.mark64, ByShape.mark208, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 64), (blockIndex 209), ByShape.mark64, ByShape.mark209, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 64), (blockIndex 210), ByShape.mark64, ByShape.mark210, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38954,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 64), (blockIndex 211), ByShape.mark64, ByShape.mark211, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 64), (blockIndex 212), ByShape.mark64, ByShape.mark212, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 64), (blockIndex 213), ByShape.mark64, ByShape.mark213, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 64), (blockIndex 214), ByShape.mark64, ByShape.mark214, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 64), (blockIndex 215), ByShape.mark64, ByShape.mark215, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 64), (blockIndex 216), ByShape.mark64, ByShape.mark216, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31773,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39828,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 64), (blockIndex 217), ByShape.mark64, ByShape.mark217, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31779,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11936
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11968


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 218), ByShape.mark64, ByShape.mark218, ByShape.template115, [
      (EN.Certificate.SharedKeys.v31778,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
      (EN.Certificate.SharedKeys.v39830,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 64), (blockIndex 219), ByShape.mark64, ByShape.mark219, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31777,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39829,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 64), (blockIndex 220), ByShape.mark64, ByShape.mark220, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 64), (blockIndex 221), ByShape.mark64, ByShape.mark221, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31775,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39833,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 64), (blockIndex 222), ByShape.mark64, ByShape.mark222, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31774,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39832,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 64), (blockIndex 223), ByShape.mark64, ByShape.mark223, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31771,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 64), (blockIndex 224), ByShape.mark64, ByShape.mark224, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39825,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 64), (blockIndex 225), ByShape.mark64, ByShape.mark225, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31780,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 64), (blockIndex 226), ByShape.mark64, ByShape.mark226, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove994)]⟩,
     ⟨(blockIndex 64), (blockIndex 227), ByShape.mark64, ByShape.mark227, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41130,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove996)]⟩,
     ⟨(blockIndex 64), (blockIndex 228), ByShape.mark64, ByShape.mark228, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove995)]⟩,
     ⟨(blockIndex 64), (blockIndex 229), ByShape.mark64, ByShape.mark229, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32632,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove995)]⟩,
     ⟨(blockIndex 64), (blockIndex 230), ByShape.mark64, ByShape.mark230, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32617,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove995)]⟩,
     ⟨(blockIndex 64), (blockIndex 231), ByShape.mark64, ByShape.mark231, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 64), (blockIndex 232), ByShape.mark64, ByShape.mark232, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32610,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41123,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove995)]⟩,
     ⟨(blockIndex 64), (blockIndex 233), ByShape.mark64, ByShape.mark233, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove995)]⟩,
     ⟨(blockIndex 64), (blockIndex 234), ByShape.mark64, ByShape.mark234, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 64), (blockIndex 235), ByShape.mark64, ByShape.mark235, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 64), (blockIndex 236), ByShape.mark64, ByShape.mark236, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38295,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 64), (blockIndex 237), ByShape.mark64, ByShape.mark237, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 64), (blockIndex 238), ByShape.mark64, ByShape.mark238, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 64), (blockIndex 239), ByShape.mark64, ByShape.mark239, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 64), (blockIndex 240), ByShape.mark64, ByShape.mark240, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 64), (blockIndex 241), ByShape.mark64, ByShape.mark241, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 64), (blockIndex 242), ByShape.mark64, ByShape.mark242, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38297,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 64), (blockIndex 243), ByShape.mark64, ByShape.mark243, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 64), (blockIndex 244), ByShape.mark64, ByShape.mark244, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 64), (blockIndex 245), ByShape.mark64, ByShape.mark245, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 64), (blockIndex 246), ByShape.mark64, ByShape.mark246, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 64), (blockIndex 247), ByShape.mark64, ByShape.mark247, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 64), (blockIndex 248), ByShape.mark64, ByShape.mark248, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v41146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 64), (blockIndex 249), ByShape.mark64, ByShape.mark249, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41170,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11968
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12000


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 250), ByShape.mark64, ByShape.mark250, ByShape.template118, [
      (EN.Certificate.SharedKeys.v35057,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove402),
      (EN.Certificate.SharedKeys.v41152,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 64), (blockIndex 251), ByShape.mark64, ByShape.mark251, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v41158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 64), (blockIndex 252), ByShape.mark64, ByShape.mark252, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 64), (blockIndex 253), ByShape.mark64, ByShape.mark253, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38402,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 64), (blockIndex 254), ByShape.mark64, ByShape.mark254, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38403,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 64), (blockIndex 255), ByShape.mark64, ByShape.mark255, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38401,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 64), (blockIndex 256), ByShape.mark64, ByShape.mark256, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 64), (blockIndex 257), ByShape.mark64, ByShape.mark257, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 64), (blockIndex 258), ByShape.mark64, ByShape.mark258, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v41270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 64), (blockIndex 259), ByShape.mark64, ByShape.mark259, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 64), (blockIndex 260), ByShape.mark64, ByShape.mark260, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38402,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v41293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 64), (blockIndex 261), ByShape.mark64, ByShape.mark261, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38403,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v41312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 64), (blockIndex 262), ByShape.mark64, ByShape.mark262, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v41229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 64), (blockIndex 263), ByShape.mark64, ByShape.mark263, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 64), (blockIndex 264), ByShape.mark64, ByShape.mark264, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 64), (blockIndex 265), ByShape.mark64, ByShape.mark265, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 64), (blockIndex 266), ByShape.mark64, ByShape.mark266, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 64), (blockIndex 267), ByShape.mark64, ByShape.mark267, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 64), (blockIndex 268), ByShape.mark64, ByShape.mark268, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove425),
       (EN.Certificate.SharedKeys.v41190,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 64), (blockIndex 269), ByShape.mark64, ByShape.mark269, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 64), (blockIndex 270), ByShape.mark64, ByShape.mark270, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v41211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 64), (blockIndex 271), ByShape.mark64, ByShape.mark271, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38912,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41385,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 64), (blockIndex 272), ByShape.mark64, ByShape.mark272, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38917,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 64), (blockIndex 273), ByShape.mark64, ByShape.mark273, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38916,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41391,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 64), (blockIndex 274), ByShape.mark64, ByShape.mark274, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38915,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 64), (blockIndex 275), ByShape.mark64, ByShape.mark275, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38911,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41384,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 64), (blockIndex 276), ByShape.mark64, ByShape.mark276, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 64), (blockIndex 277), ByShape.mark64, ByShape.mark277, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41388,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 64), (blockIndex 278), ByShape.mark64, ByShape.mark278, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38912,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 64), (blockIndex 279), ByShape.mark64, ByShape.mark279, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38916,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 64), (blockIndex 280), ByShape.mark64, ByShape.mark280, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38917,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41376,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 64), (blockIndex 281), ByShape.mark64, ByShape.mark281, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12000
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12032


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 282), ByShape.mark64, ByShape.mark282, ByShape.template122, [
      (EN.Certificate.SharedKeys.v37326,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
      (EN.Certificate.SharedKeys.v41325,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 64), (blockIndex 283), ByShape.mark64, ByShape.mark283, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 64), (blockIndex 284), ByShape.mark64, ByShape.mark284, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 64), (blockIndex 285), ByShape.mark64, ByShape.mark285, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 64), (blockIndex 286), ByShape.mark64, ByShape.mark286, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 64), (blockIndex 287), ByShape.mark64, ByShape.mark287, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 64), (blockIndex 288), ByShape.mark64, ByShape.mark288, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 64), (blockIndex 289), ByShape.mark64, ByShape.mark289, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 64), (blockIndex 290), ByShape.mark64, ByShape.mark290, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 64), (blockIndex 291), ByShape.mark64, ByShape.mark291, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41442,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 64), (blockIndex 292), ByShape.mark64, ByShape.mark292, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 64), (blockIndex 293), ByShape.mark64, ByShape.mark293, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41448,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 64), (blockIndex 294), ByShape.mark64, ByShape.mark294, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 64), (blockIndex 295), ByShape.mark64, ByShape.mark295, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39032,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 64), (blockIndex 296), ByShape.mark64, ByShape.mark296, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39035,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 64), (blockIndex 297), ByShape.mark64, ByShape.mark297, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39033,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 64), (blockIndex 298), ByShape.mark64, ByShape.mark298, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 64), (blockIndex 299), ByShape.mark64, ByShape.mark299, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 64), (blockIndex 300), ByShape.mark64, ByShape.mark300, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 64), (blockIndex 301), ByShape.mark64, ByShape.mark301, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39042,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 65), (blockIndex 65), ByShape.mark65, ByShape.mark65, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31687,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 65), (blockIndex 66), ByShape.mark65, ByShape.mark66, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v31682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove717)]⟩,
     ⟨(blockIndex 65), (blockIndex 67), ByShape.mark65, ByShape.mark67, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31689,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 65), (blockIndex 68), ByShape.mark65, ByShape.mark68, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v31688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove717)]⟩,
     ⟨(blockIndex 65), (blockIndex 69), ByShape.mark65, ByShape.mark69, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31776,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 65), (blockIndex 70), ByShape.mark65, ByShape.mark70, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31797,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 65), (blockIndex 71), ByShape.mark65, ByShape.mark71, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 65), (blockIndex 72), ByShape.mark65, ByShape.mark72, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31787,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 65), (blockIndex 73), ByShape.mark65, ByShape.mark73, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 65), (blockIndex 74), ByShape.mark65, ByShape.mark74, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31832,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 65), (blockIndex 75), ByShape.mark65, ByShape.mark75, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31821,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 65), (blockIndex 76), ByShape.mark65, ByShape.mark76, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12032
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12064


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 77), ByShape.mark65, ByShape.mark77, ByShape.template93, [
      (EN.Certificate.SharedKeys.v21149,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
      (EN.Certificate.SharedKeys.v31833,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 65), (blockIndex 78), ByShape.mark65, ByShape.mark78, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 65), (blockIndex 79), ByShape.mark65, ByShape.mark79, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 65), (blockIndex 80), ByShape.mark65, ByShape.mark80, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 65), (blockIndex 81), ByShape.mark65, ByShape.mark81, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32594,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 65), (blockIndex 82), ByShape.mark65, ByShape.mark82, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 65), (blockIndex 83), ByShape.mark65, ByShape.mark83, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32638,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 65), (blockIndex 84), ByShape.mark65, ByShape.mark84, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 65), (blockIndex 85), ByShape.mark65, ByShape.mark85, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 65), (blockIndex 86), ByShape.mark65, ByShape.mark86, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 65), (blockIndex 87), ByShape.mark65, ByShape.mark87, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 65), (blockIndex 88), ByShape.mark65, ByShape.mark88, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 65), (blockIndex 89), ByShape.mark65, ByShape.mark89, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 65), (blockIndex 90), ByShape.mark65, ByShape.mark90, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 65), (blockIndex 91), ByShape.mark65, ByShape.mark91, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 65), (blockIndex 92), ByShape.mark65, ByShape.mark92, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 65), (blockIndex 93), ByShape.mark65, ByShape.mark93, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 65), (blockIndex 94), ByShape.mark65, ByShape.mark94, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 65), (blockIndex 95), ByShape.mark65, ByShape.mark95, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 65), (blockIndex 96), ByShape.mark65, ByShape.mark96, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 65), (blockIndex 97), ByShape.mark65, ByShape.mark97, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 65), (blockIndex 98), ByShape.mark65, ByShape.mark98, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 65), (blockIndex 99), ByShape.mark65, ByShape.mark99, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 65), (blockIndex 100), ByShape.mark65, ByShape.mark100, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 65), (blockIndex 101), ByShape.mark65, ByShape.mark101, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35065,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 65), (blockIndex 102), ByShape.mark65, ByShape.mark102, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 65), (blockIndex 103), ByShape.mark65, ByShape.mark103, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 65), (blockIndex 104), ByShape.mark65, ByShape.mark104, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 65), (blockIndex 105), ByShape.mark65, ByShape.mark105, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 65), (blockIndex 106), ByShape.mark65, ByShape.mark106, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 65), (blockIndex 107), ByShape.mark65, ByShape.mark107, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28592,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 65), (blockIndex 108), ByShape.mark65, ByShape.mark108, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12064
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12096


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 109), ByShape.mark65, ByShape.mark109, ByShape.template98, [
      (EN.Certificate.SharedKeys.v28629,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
      (EN.Certificate.SharedKeys.v37361,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 65), (blockIndex 110), ByShape.mark65, ByShape.mark110, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 65), (blockIndex 111), ByShape.mark65, ByShape.mark111, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 65), (blockIndex 112), ByShape.mark65, ByShape.mark112, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28626,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 65), (blockIndex 113), ByShape.mark65, ByShape.mark113, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 65), (blockIndex 114), ByShape.mark65, ByShape.mark114, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 65), (blockIndex 115), ByShape.mark65, ByShape.mark115, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28632,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 65), (blockIndex 116), ByShape.mark65, ByShape.mark116, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 65), (blockIndex 117), ByShape.mark65, ByShape.mark117, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 65), (blockIndex 118), ByShape.mark65, ByShape.mark118, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 65), (blockIndex 119), ByShape.mark65, ByShape.mark119, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 65), (blockIndex 120), ByShape.mark65, ByShape.mark120, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 65), (blockIndex 121), ByShape.mark65, ByShape.mark121, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 65), (blockIndex 122), ByShape.mark65, ByShape.mark122, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 65), (blockIndex 123), ByShape.mark65, ByShape.mark123, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 65), (blockIndex 124), ByShape.mark65, ByShape.mark124, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 65), (blockIndex 125), ByShape.mark65, ByShape.mark125, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 65), (blockIndex 126), ByShape.mark65, ByShape.mark126, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 65), (blockIndex 127), ByShape.mark65, ByShape.mark127, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v38923,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 65), (blockIndex 128), ByShape.mark65, ByShape.mark128, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38920,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 65), (blockIndex 129), ByShape.mark65, ByShape.mark129, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 65), (blockIndex 130), ByShape.mark65, ByShape.mark130, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 65), (blockIndex 131), ByShape.mark65, ByShape.mark131, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v38940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 65), (blockIndex 132), ByShape.mark65, ByShape.mark132, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 65), (blockIndex 133), ByShape.mark65, ByShape.mark133, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38398,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 65), (blockIndex 134), ByShape.mark65, ByShape.mark134, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 65), (blockIndex 135), ByShape.mark65, ByShape.mark135, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28624,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 65), (blockIndex 136), ByShape.mark65, ByShape.mark136, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38407,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 65), (blockIndex 137), ByShape.mark65, ByShape.mark137, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28618,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38422,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 65), (blockIndex 138), ByShape.mark65, ByShape.mark138, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28610,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38407,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 65), (blockIndex 139), ByShape.mark65, ByShape.mark139, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28620,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 65), (blockIndex 140), ByShape.mark65, ByShape.mark140, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28621,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12096
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12128


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 141), ByShape.mark65, ByShape.mark141, ByShape.template101, [
      (EN.Certificate.SharedKeys.v28625,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
      (EN.Certificate.SharedKeys.v38426,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 65), (blockIndex 142), ByShape.mark65, ByShape.mark142, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31477,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39036,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 65), (blockIndex 143), ByShape.mark65, ByShape.mark143, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 65), (blockIndex 144), ByShape.mark65, ByShape.mark144, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 65), (blockIndex 145), ByShape.mark65, ByShape.mark145, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 65), (blockIndex 146), ByShape.mark65, ByShape.mark146, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31476,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 65), (blockIndex 147), ByShape.mark65, ByShape.mark147, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39078,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 65), (blockIndex 148), ByShape.mark65, ByShape.mark148, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 65), (blockIndex 149), ByShape.mark65, ByShape.mark149, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 65), (blockIndex 150), ByShape.mark65, ByShape.mark150, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 65), (blockIndex 151), ByShape.mark65, ByShape.mark151, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 65), (blockIndex 152), ByShape.mark65, ByShape.mark152, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09632,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 65), (blockIndex 153), ByShape.mark65, ByShape.mark153, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 65), (blockIndex 154), ByShape.mark65, ByShape.mark154, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 65), (blockIndex 155), ByShape.mark65, ByShape.mark155, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25746,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove863)]⟩,
     ⟨(blockIndex 65), (blockIndex 156), ByShape.mark65, ByShape.mark156, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 65), (blockIndex 157), ByShape.mark65, ByShape.mark157, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove863)]⟩,
     ⟨(blockIndex 65), (blockIndex 158), ByShape.mark65, ByShape.mark158, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09626,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 65), (blockIndex 159), ByShape.mark65, ByShape.mark159, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove861)]⟩,
     ⟨(blockIndex 65), (blockIndex 160), ByShape.mark65, ByShape.mark160, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 65), (blockIndex 161), ByShape.mark65, ByShape.mark161, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove863)]⟩,
     ⟨(blockIndex 65), (blockIndex 162), ByShape.mark65, ByShape.mark162, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09680,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 65), (blockIndex 163), ByShape.mark65, ByShape.mark163, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove863)]⟩,
     ⟨(blockIndex 65), (blockIndex 164), ByShape.mark65, ByShape.mark164, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25740,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove863)]⟩,
     ⟨(blockIndex 65), (blockIndex 165), ByShape.mark65, ByShape.mark165, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 65), (blockIndex 166), ByShape.mark65, ByShape.mark166, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 65), (blockIndex 167), ByShape.mark65, ByShape.mark167, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37277,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 65), (blockIndex 168), ByShape.mark65, ByShape.mark168, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 65), (blockIndex 169), ByShape.mark65, ByShape.mark169, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 65), (blockIndex 170), ByShape.mark65, ByShape.mark170, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 65), (blockIndex 171), ByShape.mark65, ByShape.mark171, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 65), (blockIndex 172), ByShape.mark65, ByShape.mark172, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12128
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives1216


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 300), ByShape.mark6, ByShape.mark300, ByShape.template129, [
      (EN.Certificate.SharedKeys.v14978,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 6), (blockIndex 301), ByShape.mark6, ByShape.mark301, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15024,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 7), (blockIndex 7), ByShape.mark7, ByShape.mark7, ByShape.template130, [
       (EN.Certificate.SharedKeys.v16347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove72),
       (EN.Certificate.SharedKeys.v24562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove681)]⟩,
     ⟨(blockIndex 7), (blockIndex 8), ByShape.mark7, ByShape.mark8, ByShape.template131, [
       (EN.Certificate.SharedKeys.v05503,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 9), ByShape.mark7, ByShape.mark9, ByShape.template130, [
       (EN.Certificate.SharedKeys.v16348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove72),
       (EN.Certificate.SharedKeys.v24564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove681)]⟩,
     ⟨(blockIndex 7), (blockIndex 10), ByShape.mark7, ByShape.mark10, ByShape.template131, [
       (EN.Certificate.SharedKeys.v05510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 11), ByShape.mark7, ByShape.mark11, ByShape.template130, [
       (EN.Certificate.SharedKeys.v16349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove72),
       (EN.Certificate.SharedKeys.v24565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove681)]⟩,
     ⟨(blockIndex 7), (blockIndex 12), ByShape.mark7, ByShape.mark12, ByShape.template130, [
       (EN.Certificate.SharedKeys.v16350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove73),
       (EN.Certificate.SharedKeys.v24563,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 7), (blockIndex 13), ByShape.mark7, ByShape.mark13, ByShape.template131, [
       (EN.Certificate.SharedKeys.v05524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 14), ByShape.mark7, ByShape.mark14, ByShape.template130, [
       (EN.Certificate.SharedKeys.v16351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove72),
       (EN.Certificate.SharedKeys.v24566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove681)]⟩,
     ⟨(blockIndex 7), (blockIndex 15), ByShape.mark7, ByShape.mark15, ByShape.template131, [
       (EN.Certificate.SharedKeys.v05531,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 16), ByShape.mark7, ByShape.mark16, ByShape.template130, [
       (EN.Certificate.SharedKeys.v16352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove72),
       (EN.Certificate.SharedKeys.v24567,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove681)]⟩,
     ⟨(blockIndex 7), (blockIndex 17), ByShape.mark7, ByShape.mark17, ByShape.template131, [
       (EN.Certificate.SharedKeys.v05538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 18), ByShape.mark7, ByShape.mark18, ByShape.template130, [
       (EN.Certificate.SharedKeys.v16353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove72),
       (EN.Certificate.SharedKeys.v24568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove681)]⟩,
     ⟨(blockIndex 7), (blockIndex 19), ByShape.mark7, ByShape.mark19, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 20), ByShape.mark7, ByShape.mark20, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16912,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24869,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove683)]⟩,
     ⟨(blockIndex 7), (blockIndex 21), ByShape.mark7, ByShape.mark21, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 22), ByShape.mark7, ByShape.mark22, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24870,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 7), (blockIndex 23), ByShape.mark7, ByShape.mark23, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 24), ByShape.mark7, ByShape.mark24, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24871,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove683)]⟩,
     ⟨(blockIndex 7), (blockIndex 25), ByShape.mark7, ByShape.mark25, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 26), ByShape.mark7, ByShape.mark26, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24870,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove685)]⟩,
     ⟨(blockIndex 7), (blockIndex 27), ByShape.mark7, ByShape.mark27, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05530,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 28), ByShape.mark7, ByShape.mark28, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24871,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove685)]⟩,
     ⟨(blockIndex 7), (blockIndex 29), ByShape.mark7, ByShape.mark29, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16915,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24870,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 7), (blockIndex 30), ByShape.mark7, ByShape.mark30, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05537,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 31), ByShape.mark7, ByShape.mark31, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16916,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24872,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove683)]⟩,
     ⟨(blockIndex 7), (blockIndex 32), ByShape.mark7, ByShape.mark32, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24931,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 7), (blockIndex 33), ByShape.mark7, ByShape.mark33, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 7), (blockIndex 34), ByShape.mark7, ByShape.mark34, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 7), (blockIndex 35), ByShape.mark7, ByShape.mark35, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v24932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 7), (blockIndex 36), ByShape.mark7, ByShape.mark36, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives1216
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12160


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 173), ByShape.mark65, ByShape.mark173, ByShape.template110, [
      (EN.Certificate.SharedKeys.v27566,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
      (EN.Certificate.SharedKeys.v38804,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 65), (blockIndex 174), ByShape.mark65, ByShape.mark174, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 65), (blockIndex 175), ByShape.mark65, ByShape.mark175, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38813,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 65), (blockIndex 176), ByShape.mark65, ByShape.mark176, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 65), (blockIndex 177), ByShape.mark65, ByShape.mark177, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 65), (blockIndex 178), ByShape.mark65, ByShape.mark178, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27567,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 65), (blockIndex 179), ByShape.mark65, ByShape.mark179, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27569,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 65), (blockIndex 180), ByShape.mark65, ByShape.mark180, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38828,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 65), (blockIndex 181), ByShape.mark65, ByShape.mark181, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 65), (blockIndex 182), ByShape.mark65, ByShape.mark182, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 65), (blockIndex 183), ByShape.mark65, ByShape.mark183, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31683,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 65), (blockIndex 184), ByShape.mark65, ByShape.mark184, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 65), (blockIndex 185), ByShape.mark65, ByShape.mark185, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v39001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 65), (blockIndex 186), ByShape.mark65, ByShape.mark186, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31680,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v39026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 65), (blockIndex 187), ByShape.mark65, ByShape.mark187, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v39019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 65), (blockIndex 188), ByShape.mark65, ByShape.mark188, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v39014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 65), (blockIndex 189), ByShape.mark65, ByShape.mark189, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v39028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 65), (blockIndex 190), ByShape.mark65, ByShape.mark190, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 65), (blockIndex 191), ByShape.mark65, ByShape.mark191, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 65), (blockIndex 192), ByShape.mark65, ByShape.mark192, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37297,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 65), (blockIndex 193), ByShape.mark65, ByShape.mark193, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 65), (blockIndex 194), ByShape.mark65, ByShape.mark194, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 65), (blockIndex 195), ByShape.mark65, ByShape.mark195, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 65), (blockIndex 196), ByShape.mark65, ByShape.mark196, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 65), (blockIndex 197), ByShape.mark65, ByShape.mark197, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 65), (blockIndex 198), ByShape.mark65, ByShape.mark198, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37554,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 65), (blockIndex 199), ByShape.mark65, ByShape.mark199, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 65), (blockIndex 200), ByShape.mark65, ByShape.mark200, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 65), (blockIndex 201), ByShape.mark65, ByShape.mark201, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove906)]⟩,
     ⟨(blockIndex 65), (blockIndex 202), ByShape.mark65, ByShape.mark202, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 65), (blockIndex 203), ByShape.mark65, ByShape.mark203, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37567,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 65), (blockIndex 204), ByShape.mark65, ByShape.mark204, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12160
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12192


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 205), ByShape.mark65, ByShape.mark205, ByShape.template113, [
      (EN.Certificate.SharedKeys.v29221,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
      (EN.Certificate.SharedKeys.v37555,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove908)]⟩,
     ⟨(blockIndex 65), (blockIndex 206), ByShape.mark65, ByShape.mark206, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37569,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 65), (blockIndex 207), ByShape.mark65, ByShape.mark207, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 65), (blockIndex 208), ByShape.mark65, ByShape.mark208, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 65), (blockIndex 209), ByShape.mark65, ByShape.mark209, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 65), (blockIndex 210), ByShape.mark65, ByShape.mark210, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 65), (blockIndex 211), ByShape.mark65, ByShape.mark211, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 65), (blockIndex 212), ByShape.mark65, ByShape.mark212, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 65), (blockIndex 213), ByShape.mark65, ByShape.mark213, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29161,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 65), (blockIndex 214), ByShape.mark65, ByShape.mark214, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 65), (blockIndex 215), ByShape.mark65, ByShape.mark215, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39024,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 65), (blockIndex 216), ByShape.mark65, ByShape.mark216, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31813,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 65), (blockIndex 217), ByShape.mark65, ByShape.mark217, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39848,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 65), (blockIndex 218), ByShape.mark65, ByShape.mark218, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31829,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 65), (blockIndex 219), ByShape.mark65, ByShape.mark219, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31828,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39836,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 65), (blockIndex 220), ByShape.mark65, ByShape.mark220, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31775,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39833,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 65), (blockIndex 221), ByShape.mark65, ByShape.mark221, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39851,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 65), (blockIndex 222), ByShape.mark65, ByShape.mark222, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39850,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 65), (blockIndex 223), ByShape.mark65, ByShape.mark223, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 65), (blockIndex 224), ByShape.mark65, ByShape.mark224, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31786,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 65), (blockIndex 225), ByShape.mark65, ByShape.mark225, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39853,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 65), (blockIndex 226), ByShape.mark65, ByShape.mark226, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove994)]⟩,
     ⟨(blockIndex 65), (blockIndex 227), ByShape.mark65, ByShape.mark227, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove996)]⟩,
     ⟨(blockIndex 65), (blockIndex 228), ByShape.mark65, ByShape.mark228, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 65), (blockIndex 229), ByShape.mark65, ByShape.mark229, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32617,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove995)]⟩,
     ⟨(blockIndex 65), (blockIndex 230), ByShape.mark65, ByShape.mark230, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 65), (blockIndex 231), ByShape.mark65, ByShape.mark231, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32590,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 65), (blockIndex 232), ByShape.mark65, ByShape.mark232, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41123,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 65), (blockIndex 233), ByShape.mark65, ByShape.mark233, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove995)]⟩,
     ⟨(blockIndex 65), (blockIndex 234), ByShape.mark65, ByShape.mark234, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 65), (blockIndex 235), ByShape.mark65, ByShape.mark235, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41250,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 65), (blockIndex 236), ByShape.mark65, ByShape.mark236, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12192
end
end
end
