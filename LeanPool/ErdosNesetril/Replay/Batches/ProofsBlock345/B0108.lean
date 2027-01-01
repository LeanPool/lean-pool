/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block345
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.ActionData
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock345MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock345MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P015

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock345.B0108 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4384


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 131), ByShape.mark24, ByShape.mark131, ByShape.template458, [
      (EN.Certificate.SharedKeys.v11393,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 24), (blockIndex 132), ByShape.mark24, ByShape.mark132, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 24), (blockIndex 133), ByShape.mark24, ByShape.mark133, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 24), (blockIndex 134), ByShape.mark24, ByShape.mark134, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 24), (blockIndex 135), ByShape.mark24, ByShape.mark135, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12662,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 24), (blockIndex 136), ByShape.mark24, ByShape.mark136, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 24), (blockIndex 137), ByShape.mark24, ByShape.mark137, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 24), (blockIndex 138), ByShape.mark24, ByShape.mark138, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 24), (blockIndex 139), ByShape.mark24, ByShape.mark139, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12660,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 24), (blockIndex 140), ByShape.mark24, ByShape.mark140, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 24), (blockIndex 141), ByShape.mark24, ByShape.mark141, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 24), (blockIndex 142), ByShape.mark24, ByShape.mark142, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 24), (blockIndex 143), ByShape.mark24, ByShape.mark143, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 24), (blockIndex 144), ByShape.mark24, ByShape.mark144, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13206,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 24), (blockIndex 145), ByShape.mark24, ByShape.mark145, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 24), (blockIndex 146), ByShape.mark24, ByShape.mark146, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13212,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 24), (blockIndex 147), ByShape.mark24, ByShape.mark147, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 24), (blockIndex 148), ByShape.mark24, ByShape.mark148, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 24), (blockIndex 149), ByShape.mark24, ByShape.mark149, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 24), (blockIndex 150), ByShape.mark24, ByShape.mark150, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 24), (blockIndex 151), ByShape.mark24, ByShape.mark151, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 24), (blockIndex 152), ByShape.mark24, ByShape.mark152, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13666,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 24), (blockIndex 153), ByShape.mark24, ByShape.mark153, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 24), (blockIndex 154), ByShape.mark24, ByShape.mark154, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 24), (blockIndex 155), ByShape.mark24, ByShape.mark155, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 24), (blockIndex 156), ByShape.mark24, ByShape.mark156, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13699,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 24), (blockIndex 157), ByShape.mark24, ByShape.mark157, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 24), (blockIndex 158), ByShape.mark24, ByShape.mark158, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 24), (blockIndex 159), ByShape.mark24, ByShape.mark159, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 24), (blockIndex 160), ByShape.mark24, ByShape.mark160, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 24), (blockIndex 161), ByShape.mark24, ByShape.mark161, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 162), ByShape.mark24, ByShape.mark162, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14107,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4384
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4416


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 163), ByShape.mark24, ByShape.mark163, ByShape.template462, [
      (EN.Certificate.SharedKeys.v14120,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 164), ByShape.mark24, ByShape.mark164, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14127,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 165), ByShape.mark24, ByShape.mark165, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 166), ByShape.mark24, ByShape.mark166, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14134,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 167), ByShape.mark24, ByShape.mark167, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 168), ByShape.mark24, ByShape.mark168, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14141,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 169), ByShape.mark24, ByShape.mark169, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 170), ByShape.mark24, ByShape.mark170, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 171), ByShape.mark24, ByShape.mark171, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 172), ByShape.mark24, ByShape.mark172, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 173), ByShape.mark24, ByShape.mark173, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 24), (blockIndex 174), ByShape.mark24, ByShape.mark174, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 175), ByShape.mark24, ByShape.mark175, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 24), (blockIndex 176), ByShape.mark24, ByShape.mark176, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 177), ByShape.mark24, ByShape.mark177, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 24), (blockIndex 178), ByShape.mark24, ByShape.mark178, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 179), ByShape.mark24, ByShape.mark179, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 24), (blockIndex 180), ByShape.mark24, ByShape.mark180, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 181), ByShape.mark24, ByShape.mark181, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 24), (blockIndex 182), ByShape.mark24, ByShape.mark182, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02911,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 183), ByShape.mark24, ByShape.mark183, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 24), (blockIndex 184), ByShape.mark24, ByShape.mark184, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 185), ByShape.mark24, ByShape.mark185, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 24), (blockIndex 186), ByShape.mark24, ByShape.mark186, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 24), (blockIndex 187), ByShape.mark24, ByShape.mark187, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 24), (blockIndex 188), ByShape.mark24, ByShape.mark188, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 24), (blockIndex 189), ByShape.mark24, ByShape.mark189, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 24), (blockIndex 190), ByShape.mark24, ByShape.mark190, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 24), (blockIndex 191), ByShape.mark24, ByShape.mark191, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 24), (blockIndex 192), ByShape.mark24, ByShape.mark192, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 24), (blockIndex 193), ByShape.mark24, ByShape.mark193, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 24), (blockIndex 194), ByShape.mark24, ByShape.mark194, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10094,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4416
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4448


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 195), ByShape.mark24, ByShape.mark195, ByShape.template465, [
      (EN.Certificate.SharedKeys.v10108,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 24), (blockIndex 196), ByShape.mark24, ByShape.mark196, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 24), (blockIndex 197), ByShape.mark24, ByShape.mark197, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 24), (blockIndex 198), ByShape.mark24, ByShape.mark198, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 24), (blockIndex 199), ByShape.mark24, ByShape.mark199, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 24), (blockIndex 200), ByShape.mark24, ByShape.mark200, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 24), (blockIndex 201), ByShape.mark24, ByShape.mark201, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 24), (blockIndex 202), ByShape.mark24, ByShape.mark202, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 24), (blockIndex 203), ByShape.mark24, ByShape.mark203, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 24), (blockIndex 204), ByShape.mark24, ByShape.mark204, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 24), (blockIndex 205), ByShape.mark24, ByShape.mark205, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 24), (blockIndex 206), ByShape.mark24, ByShape.mark206, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 24), (blockIndex 207), ByShape.mark24, ByShape.mark207, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 24), (blockIndex 208), ByShape.mark24, ByShape.mark208, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 24), (blockIndex 209), ByShape.mark24, ByShape.mark209, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 24), (blockIndex 210), ByShape.mark24, ByShape.mark210, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 24), (blockIndex 211), ByShape.mark24, ByShape.mark211, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 24), (blockIndex 212), ByShape.mark24, ByShape.mark212, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 24), (blockIndex 213), ByShape.mark24, ByShape.mark213, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 24), (blockIndex 214), ByShape.mark24, ByShape.mark214, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 24), (blockIndex 215), ByShape.mark24, ByShape.mark215, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 24), (blockIndex 216), ByShape.mark24, ByShape.mark216, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 24), (blockIndex 217), ByShape.mark24, ByShape.mark217, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 24), (blockIndex 218), ByShape.mark24, ByShape.mark218, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 24), (blockIndex 219), ByShape.mark24, ByShape.mark219, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 24), (blockIndex 220), ByShape.mark24, ByShape.mark220, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10463,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 24), (blockIndex 221), ByShape.mark24, ByShape.mark221, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 24), (blockIndex 222), ByShape.mark24, ByShape.mark222, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10428,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 24), (blockIndex 223), ByShape.mark24, ByShape.mark223, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10470,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 24), (blockIndex 224), ByShape.mark24, ByShape.mark224, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 24), (blockIndex 225), ByShape.mark24, ByShape.mark225, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 24), (blockIndex 226), ByShape.mark24, ByShape.mark226, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4448
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4480


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 227), ByShape.mark24, ByShape.mark227, ByShape.template469, [
      (EN.Certificate.SharedKeys.v11264,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 24), (blockIndex 228), ByShape.mark24, ByShape.mark228, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 24), (blockIndex 229), ByShape.mark24, ByShape.mark229, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 24), (blockIndex 230), ByShape.mark24, ByShape.mark230, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 24), (blockIndex 231), ByShape.mark24, ByShape.mark231, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 24), (blockIndex 232), ByShape.mark24, ByShape.mark232, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 24), (blockIndex 233), ByShape.mark24, ByShape.mark233, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 24), (blockIndex 234), ByShape.mark24, ByShape.mark234, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 24), (blockIndex 235), ByShape.mark24, ByShape.mark235, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 24), (blockIndex 236), ByShape.mark24, ByShape.mark236, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 24), (blockIndex 237), ByShape.mark24, ByShape.mark237, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 24), (blockIndex 238), ByShape.mark24, ByShape.mark238, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 24), (blockIndex 239), ByShape.mark24, ByShape.mark239, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 24), (blockIndex 240), ByShape.mark24, ByShape.mark240, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 24), (blockIndex 241), ByShape.mark24, ByShape.mark241, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 24), (blockIndex 242), ByShape.mark24, ByShape.mark242, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 24), (blockIndex 243), ByShape.mark24, ByShape.mark243, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13659,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 24), (blockIndex 244), ByShape.mark24, ByShape.mark244, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 24), (blockIndex 245), ByShape.mark24, ByShape.mark245, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 24), (blockIndex 246), ByShape.mark24, ByShape.mark246, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 24), (blockIndex 247), ByShape.mark24, ByShape.mark247, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 24), (blockIndex 248), ByShape.mark24, ByShape.mark248, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 24), (blockIndex 249), ByShape.mark24, ByShape.mark249, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 24), (blockIndex 250), ByShape.mark24, ByShape.mark250, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 24), (blockIndex 251), ByShape.mark24, ByShape.mark251, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 24), (blockIndex 252), ByShape.mark24, ByShape.mark252, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 24), (blockIndex 253), ByShape.mark24, ByShape.mark253, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 24), (blockIndex 254), ByShape.mark24, ByShape.mark254, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 24), (blockIndex 255), ByShape.mark24, ByShape.mark255, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 24), (blockIndex 256), ByShape.mark24, ByShape.mark256, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 24), (blockIndex 257), ByShape.mark24, ByShape.mark257, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13508,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 24), (blockIndex 258), ByShape.mark24, ByShape.mark258, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13500,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4480
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4512


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 259), ByShape.mark24, ByShape.mark259, ByShape.template472, [
      (EN.Certificate.SharedKeys.v13613,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 24), (blockIndex 260), ByShape.mark24, ByShape.mark260, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13547,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 24), (blockIndex 261), ByShape.mark24, ByShape.mark261, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 24), (blockIndex 262), ByShape.mark24, ByShape.mark262, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 24), (blockIndex 263), ByShape.mark24, ByShape.mark263, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13580,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 24), (blockIndex 264), ByShape.mark24, ByShape.mark264, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 24), (blockIndex 265), ByShape.mark24, ByShape.mark265, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 24), (blockIndex 266), ByShape.mark24, ByShape.mark266, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 24), (blockIndex 267), ByShape.mark24, ByShape.mark267, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 24), (blockIndex 268), ByShape.mark24, ByShape.mark268, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 24), (blockIndex 269), ByShape.mark24, ByShape.mark269, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 24), (blockIndex 270), ByShape.mark24, ByShape.mark270, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 24), (blockIndex 271), ByShape.mark24, ByShape.mark271, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 24), (blockIndex 272), ByShape.mark24, ByShape.mark272, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 24), (blockIndex 273), ByShape.mark24, ByShape.mark273, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 24), (blockIndex 274), ByShape.mark24, ByShape.mark274, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 24), (blockIndex 275), ByShape.mark24, ByShape.mark275, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 24), (blockIndex 276), ByShape.mark24, ByShape.mark276, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 24), (blockIndex 277), ByShape.mark24, ByShape.mark277, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 24), (blockIndex 278), ByShape.mark24, ByShape.mark278, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 24), (blockIndex 279), ByShape.mark24, ByShape.mark279, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 24), (blockIndex 280), ByShape.mark24, ByShape.mark280, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 24), (blockIndex 281), ByShape.mark24, ByShape.mark281, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 24), (blockIndex 282), ByShape.mark24, ByShape.mark282, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14810,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 24), (blockIndex 283), ByShape.mark24, ByShape.mark283, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 24), (blockIndex 284), ByShape.mark24, ByShape.mark284, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 24), (blockIndex 285), ByShape.mark24, ByShape.mark285, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 24), (blockIndex 286), ByShape.mark24, ByShape.mark286, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14965,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 24), (blockIndex 287), ByShape.mark24, ByShape.mark287, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 24), (blockIndex 288), ByShape.mark24, ByShape.mark288, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 24), (blockIndex 289), ByShape.mark24, ByShape.mark289, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 24), (blockIndex 290), ByShape.mark24, ByShape.mark290, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4512
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4544


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 291), ByShape.mark24, ByShape.mark291, ByShape.template475, [
      (EN.Certificate.SharedKeys.v14978,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 24), (blockIndex 292), ByShape.mark24, ByShape.mark292, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 24), (blockIndex 293), ByShape.mark24, ByShape.mark293, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 24), (blockIndex 294), ByShape.mark24, ByShape.mark294, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 24), (blockIndex 295), ByShape.mark24, ByShape.mark295, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 24), (blockIndex 296), ByShape.mark24, ByShape.mark296, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 24), (blockIndex 297), ByShape.mark24, ByShape.mark297, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 24), (blockIndex 298), ByShape.mark24, ByShape.mark298, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14690,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 24), (blockIndex 299), ByShape.mark24, ByShape.mark299, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 24), (blockIndex 300), ByShape.mark24, ByShape.mark300, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14714,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 24), (blockIndex 301), ByShape.mark24, ByShape.mark301, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 24), (blockIndex 302), ByShape.mark24, ByShape.mark302, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14689,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 24), (blockIndex 303), ByShape.mark24, ByShape.mark303, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 24), (blockIndex 304), ByShape.mark24, ByShape.mark304, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14710,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 24), (blockIndex 305), ByShape.mark24, ByShape.mark305, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 24), (blockIndex 306), ByShape.mark24, ByShape.mark306, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 24), (blockIndex 307), ByShape.mark24, ByShape.mark307, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 24), (blockIndex 308), ByShape.mark24, ByShape.mark308, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 24), (blockIndex 309), ByShape.mark24, ByShape.mark309, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 24), (blockIndex 310), ByShape.mark24, ByShape.mark310, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 24), (blockIndex 311), ByShape.mark24, ByShape.mark311, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 24), (blockIndex 312), ByShape.mark24, ByShape.mark312, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 24), (blockIndex 313), ByShape.mark24, ByShape.mark313, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 24), (blockIndex 314), ByShape.mark24, ByShape.mark314, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14943,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 24), (blockIndex 315), ByShape.mark24, ByShape.mark315, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14936,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 24), (blockIndex 316), ByShape.mark24, ByShape.mark316, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15135,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 24), (blockIndex 317), ByShape.mark24, ByShape.mark317, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15129,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 24), (blockIndex 318), ByShape.mark24, ByShape.mark318, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 24), (blockIndex 319), ByShape.mark24, ByShape.mark319, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15141,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 24), (blockIndex 320), ByShape.mark24, ByShape.mark320, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 24), (blockIndex 321), ByShape.mark24, ByShape.mark321, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 24), (blockIndex 322), ByShape.mark24, ByShape.mark322, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4544
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4576


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 323), ByShape.mark24, ByShape.mark323, ByShape.template478, [
      (EN.Certificate.SharedKeys.v15186,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 24), (blockIndex 324), ByShape.mark24, ByShape.mark324, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 24), (blockIndex 325), ByShape.mark24, ByShape.mark325, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 24), (blockIndex 326), ByShape.mark24, ByShape.mark326, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 24), (blockIndex 327), ByShape.mark24, ByShape.mark327, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 24), (blockIndex 328), ByShape.mark24, ByShape.mark328, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 24), (blockIndex 329), ByShape.mark24, ByShape.mark329, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 24), (blockIndex 330), ByShape.mark24, ByShape.mark330, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 24), (blockIndex 331), ByShape.mark24, ByShape.mark331, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 24), (blockIndex 332), ByShape.mark24, ByShape.mark332, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 24), (blockIndex 333), ByShape.mark24, ByShape.mark333, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 24), (blockIndex 334), ByShape.mark24, ByShape.mark334, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 24), (blockIndex 335), ByShape.mark24, ByShape.mark335, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 24), (blockIndex 336), ByShape.mark24, ByShape.mark336, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 24), (blockIndex 337), ByShape.mark24, ByShape.mark337, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 24), (blockIndex 338), ByShape.mark24, ByShape.mark338, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 25), (blockIndex 25), ByShape.mark25, ByShape.mark25, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 25), (blockIndex 26), ByShape.mark25, ByShape.mark26, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 27), ByShape.mark25, ByShape.mark27, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 25), (blockIndex 28), ByShape.mark25, ByShape.mark28, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 29), ByShape.mark25, ByShape.mark29, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 25), (blockIndex 30), ByShape.mark25, ByShape.mark30, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06486,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 31), ByShape.mark25, ByShape.mark31, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25212,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 25), (blockIndex 32), ByShape.mark25, ByShape.mark32, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06528,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 33), ByShape.mark25, ByShape.mark33, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 25), (blockIndex 34), ByShape.mark25, ByShape.mark34, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove80),
       (EN.Certificate.SharedKeys.v25205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 25), (blockIndex 35), ByShape.mark25, ByShape.mark35, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 36), ByShape.mark25, ByShape.mark36, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25227,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 25), (blockIndex 37), ByShape.mark25, ByShape.mark37, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 25), (blockIndex 38), ByShape.mark25, ByShape.mark38, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25398,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 25), (blockIndex 39), ByShape.mark25, ByShape.mark39, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25400,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 25), (blockIndex 40), ByShape.mark25, ByShape.mark40, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4576
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4608


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 41), ByShape.mark25, ByShape.mark41, ByShape.template482, [
      (EN.Certificate.SharedKeys.v17382,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove82),
      (EN.Certificate.SharedKeys.v25399,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 25), (blockIndex 42), ByShape.mark25, ByShape.mark42, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 25), (blockIndex 43), ByShape.mark25, ByShape.mark43, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 25), (blockIndex 44), ByShape.mark25, ByShape.mark44, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove82),
       (EN.Certificate.SharedKeys.v25403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 25), (blockIndex 45), ByShape.mark25, ByShape.mark45, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 25), (blockIndex 46), ByShape.mark25, ByShape.mark46, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 47), ByShape.mark25, ByShape.mark47, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 25), (blockIndex 48), ByShape.mark25, ByShape.mark48, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 49), ByShape.mark25, ByShape.mark49, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 25), (blockIndex 50), ByShape.mark25, ByShape.mark50, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 51), ByShape.mark25, ByShape.mark51, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 25), (blockIndex 52), ByShape.mark25, ByShape.mark52, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 53), ByShape.mark25, ByShape.mark53, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 25), (blockIndex 54), ByShape.mark25, ByShape.mark54, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 55), ByShape.mark25, ByShape.mark55, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 25), (blockIndex 56), ByShape.mark25, ByShape.mark56, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06526,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 57), ByShape.mark25, ByShape.mark57, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 25), (blockIndex 58), ByShape.mark25, ByShape.mark58, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 59), ByShape.mark25, ByShape.mark59, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 25), (blockIndex 60), ByShape.mark25, ByShape.mark60, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 25), (blockIndex 61), ByShape.mark25, ByShape.mark61, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19470,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 25), (blockIndex 62), ByShape.mark25, ByShape.mark62, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19492,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 25), (blockIndex 63), ByShape.mark25, ByShape.mark63, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19493,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 25), (blockIndex 64), ByShape.mark25, ByShape.mark64, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19494,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 25), (blockIndex 65), ByShape.mark25, ByShape.mark65, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19493,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 25), (blockIndex 66), ByShape.mark25, ByShape.mark66, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19477,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 25), (blockIndex 67), ByShape.mark25, ByShape.mark67, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 25), (blockIndex 68), ByShape.mark25, ByShape.mark68, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19495,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 25), (blockIndex 69), ByShape.mark25, ByShape.mark69, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19495,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 25), (blockIndex 70), ByShape.mark25, ByShape.mark70, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 25), (blockIndex 71), ByShape.mark25, ByShape.mark71, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 25), (blockIndex 72), ByShape.mark25, ByShape.mark72, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4608
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4640


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 73), ByShape.mark25, ByShape.mark73, ByShape.template486, [
      (EN.Certificate.SharedKeys.v18702,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
      (EN.Certificate.SharedKeys.v28414,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 25), (blockIndex 74), ByShape.mark25, ByShape.mark74, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28391,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 25), (blockIndex 75), ByShape.mark25, ByShape.mark75, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 25), (blockIndex 76), ByShape.mark25, ByShape.mark76, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 25), (blockIndex 77), ByShape.mark25, ByShape.mark77, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 25), (blockIndex 78), ByShape.mark25, ByShape.mark78, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 25), (blockIndex 79), ByShape.mark25, ByShape.mark79, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19665,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 25), (blockIndex 80), ByShape.mark25, ByShape.mark80, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 25), (blockIndex 81), ByShape.mark25, ByShape.mark81, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 25), (blockIndex 82), ByShape.mark25, ByShape.mark82, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 25), (blockIndex 83), ByShape.mark25, ByShape.mark83, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 25), (blockIndex 84), ByShape.mark25, ByShape.mark84, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19675,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 25), (blockIndex 85), ByShape.mark25, ByShape.mark85, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 25), (blockIndex 86), ByShape.mark25, ByShape.mark86, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 25), (blockIndex 87), ByShape.mark25, ByShape.mark87, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19710,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 25), (blockIndex 88), ByShape.mark25, ByShape.mark88, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 25), (blockIndex 89), ByShape.mark25, ByShape.mark89, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06434,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 90), ByShape.mark25, ByShape.mark90, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18519,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 25), (blockIndex 91), ByShape.mark25, ByShape.mark91, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 92), ByShape.mark25, ByShape.mark92, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18554,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28518,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 25), (blockIndex 93), ByShape.mark25, ByShape.mark93, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 94), ByShape.mark25, ByShape.mark94, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28513,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 25), (blockIndex 95), ByShape.mark25, ByShape.mark95, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 96), ByShape.mark25, ByShape.mark96, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28519,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 25), (blockIndex 97), ByShape.mark25, ByShape.mark97, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 98), ByShape.mark25, ByShape.mark98, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18527,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28492,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 25), (blockIndex 99), ByShape.mark25, ByShape.mark99, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06525,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 100), ByShape.mark25, ByShape.mark100, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18534,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28507,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 25), (blockIndex 101), ByShape.mark25, ByShape.mark101, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 102), ByShape.mark25, ByShape.mark102, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18549,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28522,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 25), (blockIndex 103), ByShape.mark25, ByShape.mark103, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18552,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28520,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 25), (blockIndex 104), ByShape.mark25, ByShape.mark104, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29143,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4640
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4672


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 105), ByShape.mark25, ByShape.mark105, ByShape.template490, [
      (EN.Certificate.SharedKeys.v19590,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
      (EN.Certificate.SharedKeys.v29188,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 25), (blockIndex 106), ByShape.mark25, ByShape.mark106, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 25), (blockIndex 107), ByShape.mark25, ByShape.mark107, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 25), (blockIndex 108), ByShape.mark25, ByShape.mark108, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 25), (blockIndex 109), ByShape.mark25, ByShape.mark109, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19564,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 25), (blockIndex 110), ByShape.mark25, ByShape.mark110, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 25), (blockIndex 111), ByShape.mark25, ByShape.mark111, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 25), (blockIndex 112), ByShape.mark25, ByShape.mark112, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 25), (blockIndex 113), ByShape.mark25, ByShape.mark113, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 25), (blockIndex 114), ByShape.mark25, ByShape.mark114, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 25), (blockIndex 115), ByShape.mark25, ByShape.mark115, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 25), (blockIndex 116), ByShape.mark25, ByShape.mark116, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 25), (blockIndex 117), ByShape.mark25, ByShape.mark117, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 25), (blockIndex 118), ByShape.mark25, ByShape.mark118, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 25), (blockIndex 119), ByShape.mark25, ByShape.mark119, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 25), (blockIndex 120), ByShape.mark25, ByShape.mark120, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 25), (blockIndex 121), ByShape.mark25, ByShape.mark121, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 25), (blockIndex 122), ByShape.mark25, ByShape.mark122, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 25), (blockIndex 123), ByShape.mark25, ByShape.mark123, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 25), (blockIndex 124), ByShape.mark25, ByShape.mark124, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 25), (blockIndex 125), ByShape.mark25, ByShape.mark125, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 25), (blockIndex 126), ByShape.mark25, ByShape.mark126, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 25), (blockIndex 127), ByShape.mark25, ByShape.mark127, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 25), (blockIndex 128), ByShape.mark25, ByShape.mark128, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 25), (blockIndex 129), ByShape.mark25, ByShape.mark129, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v29287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 25), (blockIndex 130), ByShape.mark25, ByShape.mark130, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 25), (blockIndex 131), ByShape.mark25, ByShape.mark131, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 25), (blockIndex 132), ByShape.mark25, ByShape.mark132, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 25), (blockIndex 133), ByShape.mark25, ByShape.mark133, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 25), (blockIndex 134), ByShape.mark25, ByShape.mark134, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 25), (blockIndex 135), ByShape.mark25, ByShape.mark135, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 25), (blockIndex 136), ByShape.mark25, ByShape.mark136, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4672
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4704


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 137), ByShape.mark25, ByShape.mark137, ByShape.template493, [
      (EN.Certificate.SharedKeys.v22775,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
      (EN.Certificate.SharedKeys.v31438,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 25), (blockIndex 138), ByShape.mark25, ByShape.mark138, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31451,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 25), (blockIndex 139), ByShape.mark25, ByShape.mark139, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31448,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 25), (blockIndex 140), ByShape.mark25, ByShape.mark140, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 25), (blockIndex 141), ByShape.mark25, ByShape.mark141, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 25), (blockIndex 142), ByShape.mark25, ByShape.mark142, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 25), (blockIndex 143), ByShape.mark25, ByShape.mark143, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 25), (blockIndex 144), ByShape.mark25, ByShape.mark144, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 25), (blockIndex 145), ByShape.mark25, ByShape.mark145, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v31812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 25), (blockIndex 146), ByShape.mark25, ByShape.mark146, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 25), (blockIndex 147), ByShape.mark25, ByShape.mark147, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 25), (blockIndex 148), ByShape.mark25, ByShape.mark148, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31825,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 25), (blockIndex 149), ByShape.mark25, ByShape.mark149, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v31822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 25), (blockIndex 150), ByShape.mark25, ByShape.mark150, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 25), (blockIndex 151), ByShape.mark25, ByShape.mark151, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 25), (blockIndex 152), ByShape.mark25, ByShape.mark152, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31500,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 25), (blockIndex 153), ByShape.mark25, ByShape.mark153, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31501,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 25), (blockIndex 154), ByShape.mark25, ByShape.mark154, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31502,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 25), (blockIndex 155), ByShape.mark25, ByShape.mark155, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31487,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 25), (blockIndex 156), ByShape.mark25, ByShape.mark156, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31496,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 25), (blockIndex 157), ByShape.mark25, ByShape.mark157, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31481,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 25), (blockIndex 158), ByShape.mark25, ByShape.mark158, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31506,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 25), (blockIndex 159), ByShape.mark25, ByShape.mark159, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31503,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 25), (blockIndex 160), ByShape.mark25, ByShape.mark160, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31504,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 25), (blockIndex 161), ByShape.mark25, ByShape.mark161, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 25), (blockIndex 162), ByShape.mark25, ByShape.mark162, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 25), (blockIndex 163), ByShape.mark25, ByShape.mark163, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 25), (blockIndex 164), ByShape.mark25, ByShape.mark164, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 25), (blockIndex 165), ByShape.mark25, ByShape.mark165, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 25), (blockIndex 166), ByShape.mark25, ByShape.mark166, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 25), (blockIndex 167), ByShape.mark25, ByShape.mark167, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 25), (blockIndex 168), ByShape.mark25, ByShape.mark168, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v31856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4704
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4736


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 169), ByShape.mark25, ByShape.mark169, ByShape.template496, [
      (EN.Certificate.SharedKeys.v23408,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
      (EN.Certificate.SharedKeys.v31888,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 25), (blockIndex 170), ByShape.mark25, ByShape.mark170, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 25), (blockIndex 171), ByShape.mark25, ByShape.mark171, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 25), (blockIndex 172), ByShape.mark25, ByShape.mark172, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06433,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 173), ByShape.mark25, ByShape.mark173, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 25), (blockIndex 174), ByShape.mark25, ByShape.mark174, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 175), ByShape.mark25, ByShape.mark175, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32255,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 25), (blockIndex 176), ByShape.mark25, ByShape.mark176, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 177), ByShape.mark25, ByShape.mark177, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 25), (blockIndex 178), ByShape.mark25, ByShape.mark178, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 179), ByShape.mark25, ByShape.mark179, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 25), (blockIndex 180), ByShape.mark25, ByShape.mark180, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06482,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 181), ByShape.mark25, ByShape.mark181, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 25), (blockIndex 182), ByShape.mark25, ByShape.mark182, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06524,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 183), ByShape.mark25, ByShape.mark183, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 25), (blockIndex 184), ByShape.mark25, ByShape.mark184, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 25), (blockIndex 185), ByShape.mark25, ByShape.mark185, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 25), (blockIndex 186), ByShape.mark25, ByShape.mark186, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 25), (blockIndex 187), ByShape.mark25, ByShape.mark187, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24240,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 25), (blockIndex 188), ByShape.mark25, ByShape.mark188, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 25), (blockIndex 189), ByShape.mark25, ByShape.mark189, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 25), (blockIndex 190), ByShape.mark25, ByShape.mark190, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 25), (blockIndex 191), ByShape.mark25, ByShape.mark191, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 25), (blockIndex 192), ByShape.mark25, ByShape.mark192, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 25), (blockIndex 193), ByShape.mark25, ByShape.mark193, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24247,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 25), (blockIndex 194), ByShape.mark25, ByShape.mark194, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24260,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 25), (blockIndex 195), ByShape.mark25, ByShape.mark195, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 25), (blockIndex 196), ByShape.mark25, ByShape.mark196, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 25), (blockIndex 197), ByShape.mark25, ByShape.mark197, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 25), (blockIndex 198), ByShape.mark25, ByShape.mark198, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 25), (blockIndex 199), ByShape.mark25, ByShape.mark199, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 25), (blockIndex 200), ByShape.mark25, ByShape.mark200, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4736
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4768


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 201), ByShape.mark25, ByShape.mark201, ByShape.template500, [
      (EN.Certificate.SharedKeys.v22278,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
      (EN.Certificate.SharedKeys.v32299,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 25), (blockIndex 202), ByShape.mark25, ByShape.mark202, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 25), (blockIndex 203), ByShape.mark25, ByShape.mark203, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 25), (blockIndex 204), ByShape.mark25, ByShape.mark204, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 25), (blockIndex 205), ByShape.mark25, ByShape.mark205, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 25), (blockIndex 206), ByShape.mark25, ByShape.mark206, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 25), (blockIndex 207), ByShape.mark25, ByShape.mark207, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24398,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 25), (blockIndex 208), ByShape.mark25, ByShape.mark208, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24397,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 25), (blockIndex 209), ByShape.mark25, ByShape.mark209, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24397,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v32827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 25), (blockIndex 210), ByShape.mark25, ByShape.mark210, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 25), (blockIndex 211), ByShape.mark25, ByShape.mark211, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 25), (blockIndex 212), ByShape.mark25, ByShape.mark212, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v32782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 25), (blockIndex 213), ByShape.mark25, ByShape.mark213, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24399,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 25), (blockIndex 214), ByShape.mark25, ByShape.mark214, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24400,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 25), (blockIndex 215), ByShape.mark25, ByShape.mark215, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 25), (blockIndex 216), ByShape.mark25, ByShape.mark216, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 25), (blockIndex 217), ByShape.mark25, ByShape.mark217, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 25), (blockIndex 218), ByShape.mark25, ByShape.mark218, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 25), (blockIndex 219), ByShape.mark25, ByShape.mark219, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 25), (blockIndex 220), ByShape.mark25, ByShape.mark220, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 25), (blockIndex 221), ByShape.mark25, ByShape.mark221, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 25), (blockIndex 222), ByShape.mark25, ByShape.mark222, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 25), (blockIndex 223), ByShape.mark25, ByShape.mark223, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33208,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 25), (blockIndex 224), ByShape.mark25, ByShape.mark224, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26656,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 25), (blockIndex 225), ByShape.mark25, ByShape.mark225, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26690,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 25), (blockIndex 226), ByShape.mark25, ByShape.mark226, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 25), (blockIndex 227), ByShape.mark25, ByShape.mark227, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 25), (blockIndex 228), ByShape.mark25, ByShape.mark228, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 25), (blockIndex 229), ByShape.mark25, ByShape.mark229, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26666,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 25), (blockIndex 230), ByShape.mark25, ByShape.mark230, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26675,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 25), (blockIndex 231), ByShape.mark25, ByShape.mark231, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 25), (blockIndex 232), ByShape.mark25, ByShape.mark232, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove949)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4768
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4800


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 233), ByShape.mark25, ByShape.mark233, ByShape.template503, [
      (EN.Certificate.SharedKeys.v26696,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
      (EN.Certificate.SharedKeys.v33857,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 25), (blockIndex 234), ByShape.mark25, ByShape.mark234, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 25), (blockIndex 235), ByShape.mark25, ByShape.mark235, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25945,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 25), (blockIndex 236), ByShape.mark25, ByShape.mark236, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25947,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 25), (blockIndex 237), ByShape.mark25, ByShape.mark237, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25946,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 25), (blockIndex 238), ByShape.mark25, ByShape.mark238, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 25), (blockIndex 239), ByShape.mark25, ByShape.mark239, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 25), (blockIndex 240), ByShape.mark25, ByShape.mark240, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 25), (blockIndex 241), ByShape.mark25, ByShape.mark241, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25947,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 25), (blockIndex 242), ByShape.mark25, ByShape.mark242, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25946,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 25), (blockIndex 243), ByShape.mark25, ByShape.mark243, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25948,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 25), (blockIndex 244), ByShape.mark25, ByShape.mark244, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 25), (blockIndex 245), ByShape.mark25, ByShape.mark245, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26955,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 25), (blockIndex 246), ByShape.mark25, ByShape.mark246, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 25), (blockIndex 247), ByShape.mark25, ByShape.mark247, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26957,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 25), (blockIndex 248), ByShape.mark25, ByShape.mark248, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26956,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 25), (blockIndex 249), ByShape.mark25, ByShape.mark249, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 25), (blockIndex 250), ByShape.mark25, ByShape.mark250, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26940,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33912,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 25), (blockIndex 251), ByShape.mark25, ByShape.mark251, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26931,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 25), (blockIndex 252), ByShape.mark25, ByShape.mark252, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26960,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 25), (blockIndex 253), ByShape.mark25, ByShape.mark253, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 25), (blockIndex 254), ByShape.mark25, ByShape.mark254, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26961,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33912,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 25), (blockIndex 255), ByShape.mark25, ByShape.mark255, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 25), (blockIndex 256), ByShape.mark25, ByShape.mark256, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26213,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33434,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 25), (blockIndex 257), ByShape.mark25, ByShape.mark257, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 25), (blockIndex 258), ByShape.mark25, ByShape.mark258, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 25), (blockIndex 259), ByShape.mark25, ByShape.mark259, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 25), (blockIndex 260), ByShape.mark25, ByShape.mark260, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 25), (blockIndex 261), ByShape.mark25, ByShape.mark261, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26208,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 25), (blockIndex 262), ByShape.mark25, ByShape.mark262, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33416,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 25), (blockIndex 263), ByShape.mark25, ByShape.mark263, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26214,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 25), (blockIndex 264), ByShape.mark25, ByShape.mark264, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33941,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4800
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4832


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 265), ByShape.mark25, ByShape.mark265, ByShape.template507, [
      (EN.Certificate.SharedKeys.v27043,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
      (EN.Certificate.SharedKeys.v33968,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 25), (blockIndex 266), ByShape.mark25, ByShape.mark266, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 25), (blockIndex 267), ByShape.mark25, ByShape.mark267, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 25), (blockIndex 268), ByShape.mark25, ByShape.mark268, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33940,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 25), (blockIndex 269), ByShape.mark25, ByShape.mark269, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33951,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 25), (blockIndex 270), ByShape.mark25, ByShape.mark270, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 25), (blockIndex 271), ByShape.mark25, ByShape.mark271, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 25), (blockIndex 272), ByShape.mark25, ByShape.mark272, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 25), (blockIndex 273), ByShape.mark25, ByShape.mark273, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 25), (blockIndex 274), ByShape.mark25, ByShape.mark274, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33460,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 25), (blockIndex 275), ByShape.mark25, ByShape.mark275, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33512,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 25), (blockIndex 276), ByShape.mark25, ByShape.mark276, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33509,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 25), (blockIndex 277), ByShape.mark25, ByShape.mark277, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33513,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 25), (blockIndex 278), ByShape.mark25, ByShape.mark278, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33470,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 25), (blockIndex 279), ByShape.mark25, ByShape.mark279, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 25), (blockIndex 280), ByShape.mark25, ByShape.mark280, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 25), (blockIndex 281), ByShape.mark25, ByShape.mark281, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33514,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 25), (blockIndex 282), ByShape.mark25, ByShape.mark282, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33494,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 25), (blockIndex 283), ByShape.mark25, ByShape.mark283, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33500,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 25), (blockIndex 284), ByShape.mark25, ByShape.mark284, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27125,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 25), (blockIndex 285), ByShape.mark25, ByShape.mark285, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 25), (blockIndex 286), ByShape.mark25, ByShape.mark286, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 25), (blockIndex 287), ByShape.mark25, ByShape.mark287, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 25), (blockIndex 288), ByShape.mark25, ByShape.mark288, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 25), (blockIndex 289), ByShape.mark25, ByShape.mark289, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34002,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 25), (blockIndex 290), ByShape.mark25, ByShape.mark290, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 25), (blockIndex 291), ByShape.mark25, ByShape.mark291, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27136,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 25), (blockIndex 292), ByShape.mark25, ByShape.mark292, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 25), (blockIndex 293), ByShape.mark25, ByShape.mark293, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34001,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 25), (blockIndex 294), ByShape.mark25, ByShape.mark294, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 25), (blockIndex 295), ByShape.mark25, ByShape.mark295, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30523,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 25), (blockIndex 296), ByShape.mark25, ByShape.mark296, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30557,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34094,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4832
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4864


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 297), ByShape.mark25, ByShape.mark297, ByShape.template510, [
      (EN.Certificate.SharedKeys.v30558,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
      (EN.Certificate.SharedKeys.v34095,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 25), (blockIndex 298), ByShape.mark25, ByShape.mark298, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30559,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 25), (blockIndex 299), ByShape.mark25, ByShape.mark299, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30533,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 25), (blockIndex 300), ByShape.mark25, ByShape.mark300, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30542,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34085,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 25), (blockIndex 301), ByShape.mark25, ByShape.mark301, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30563,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 25), (blockIndex 302), ByShape.mark25, ByShape.mark302, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30560,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 25), (blockIndex 303), ByShape.mark25, ByShape.mark303, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30561,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 25), (blockIndex 304), ByShape.mark25, ByShape.mark304, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30562,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 25), (blockIndex 305), ByShape.mark25, ByShape.mark305, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34254,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 25), (blockIndex 306), ByShape.mark25, ByShape.mark306, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 25), (blockIndex 307), ByShape.mark25, ByShape.mark307, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 25), (blockIndex 308), ByShape.mark25, ByShape.mark308, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 25), (blockIndex 309), ByShape.mark25, ByShape.mark309, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 25), (blockIndex 310), ByShape.mark25, ByShape.mark310, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 25), (blockIndex 311), ByShape.mark25, ByShape.mark311, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 25), (blockIndex 312), ByShape.mark25, ByShape.mark312, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 25), (blockIndex 313), ByShape.mark25, ByShape.mark313, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 25), (blockIndex 314), ByShape.mark25, ByShape.mark314, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34227,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 25), (blockIndex 315), ByShape.mark25, ByShape.mark315, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 25), (blockIndex 316), ByShape.mark25, ByShape.mark316, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 25), (blockIndex 317), ByShape.mark25, ByShape.mark317, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 25), (blockIndex 318), ByShape.mark25, ByShape.mark318, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 25), (blockIndex 319), ByShape.mark25, ByShape.mark319, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 25), (blockIndex 320), ByShape.mark25, ByShape.mark320, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 25), (blockIndex 321), ByShape.mark25, ByShape.mark321, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 25), (blockIndex 322), ByShape.mark25, ByShape.mark322, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 25), (blockIndex 323), ByShape.mark25, ByShape.mark323, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 25), (blockIndex 324), ByShape.mark25, ByShape.mark324, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34125,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 25), (blockIndex 325), ByShape.mark25, ByShape.mark325, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34136,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 25), (blockIndex 326), ByShape.mark25, ByShape.mark326, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 25), (blockIndex 327), ByShape.mark25, ByShape.mark327, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 25), (blockIndex 328), ByShape.mark25, ByShape.mark328, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31134,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4864
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4896


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 329), ByShape.mark25, ByShape.mark329, ByShape.template513, [
      (EN.Certificate.SharedKeys.v31135,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
      (EN.Certificate.SharedKeys.v34382,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 25), (blockIndex 330), ByShape.mark25, ByShape.mark330, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31136,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 25), (blockIndex 331), ByShape.mark25, ByShape.mark331, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31130,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 25), (blockIndex 332), ByShape.mark25, ByShape.mark332, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 25), (blockIndex 333), ByShape.mark25, ByShape.mark333, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 25), (blockIndex 334), ByShape.mark25, ByShape.mark334, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 25), (blockIndex 335), ByShape.mark25, ByShape.mark335, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31140,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 25), (blockIndex 336), ByShape.mark25, ByShape.mark336, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31137,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 25), (blockIndex 337), ByShape.mark25, ByShape.mark337, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31138,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 25), (blockIndex 338), ByShape.mark25, ByShape.mark338, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31139,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 26), (blockIndex 26), ByShape.mark26, ByShape.mark26, ByShape.template446, [
       (EN.Certificate.SharedKeys.v02938,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 27), ByShape.mark26, ByShape.mark27, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 26), (blockIndex 28), ByShape.mark26, ByShape.mark28, ByShape.template446, [
       (EN.Certificate.SharedKeys.v02952,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 26), (blockIndex 29), ByShape.mark26, ByShape.mark29, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 26), (blockIndex 30), ByShape.mark26, ByShape.mark30, ByShape.template446, [
       (EN.Certificate.SharedKeys.v02972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 31), ByShape.mark26, ByShape.mark31, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06493,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 26), (blockIndex 32), ByShape.mark26, ByShape.mark32, ByShape.template446, [
       (EN.Certificate.SharedKeys.v02993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 33), ByShape.mark26, ByShape.mark33, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06535,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 26), (blockIndex 34), ByShape.mark26, ByShape.mark34, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06570,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 26), (blockIndex 35), ByShape.mark26, ByShape.mark35, ByShape.template446, [
       (EN.Certificate.SharedKeys.v03014,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 36), ByShape.mark26, ByShape.mark36, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 26), (blockIndex 37), ByShape.mark26, ByShape.mark37, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 26), (blockIndex 38), ByShape.mark26, ByShape.mark38, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 26), (blockIndex 39), ByShape.mark26, ByShape.mark39, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07953,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 26), (blockIndex 40), ByShape.mark26, ByShape.mark40, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07960,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 26), (blockIndex 41), ByShape.mark26, ByShape.mark41, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07960,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 26), (blockIndex 42), ByShape.mark26, ByShape.mark42, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07966,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 26), (blockIndex 43), ByShape.mark26, ByShape.mark43, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07973,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 26), (blockIndex 44), ByShape.mark26, ByShape.mark44, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07973,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 26), (blockIndex 45), ByShape.mark26, ByShape.mark45, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07979,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 26), (blockIndex 46), ByShape.mark26, ByShape.mark46, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02832,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 47), ByShape.mark26, ByShape.mark47, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4896
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4928


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 48), ByShape.mark26, ByShape.mark48, ByShape.template449, [
      (EN.Certificate.SharedKeys.v02853,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 26), (blockIndex 49), ByShape.mark26, ByShape.mark49, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 26), (blockIndex 50), ByShape.mark26, ByShape.mark50, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02937,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 51), ByShape.mark26, ByShape.mark51, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 26), (blockIndex 52), ByShape.mark26, ByShape.mark52, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02953,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 26), (blockIndex 53), ByShape.mark26, ByShape.mark53, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 26), (blockIndex 54), ByShape.mark26, ByShape.mark54, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 55), ByShape.mark26, ByShape.mark55, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06498,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 26), (blockIndex 56), ByShape.mark26, ByShape.mark56, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 57), ByShape.mark26, ByShape.mark57, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 26), (blockIndex 58), ByShape.mark26, ByShape.mark58, ByShape.template449, [
       (EN.Certificate.SharedKeys.v03013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 59), ByShape.mark26, ByShape.mark59, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06540,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 26), (blockIndex 60), ByShape.mark26, ByShape.mark60, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 26), (blockIndex 61), ByShape.mark26, ByShape.mark61, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 26), (blockIndex 62), ByShape.mark26, ByShape.mark62, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 26), (blockIndex 63), ByShape.mark26, ByShape.mark63, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 26), (blockIndex 64), ByShape.mark26, ByShape.mark64, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 26), (blockIndex 65), ByShape.mark26, ByShape.mark65, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 26), (blockIndex 66), ByShape.mark26, ByShape.mark66, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 26), (blockIndex 67), ByShape.mark26, ByShape.mark67, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 26), (blockIndex 68), ByShape.mark26, ByShape.mark68, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08005,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 26), (blockIndex 69), ByShape.mark26, ByShape.mark69, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 26), (blockIndex 70), ByShape.mark26, ByShape.mark70, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 26), (blockIndex 71), ByShape.mark26, ByShape.mark71, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 26), (blockIndex 72), ByShape.mark26, ByShape.mark72, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10252,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 26), (blockIndex 73), ByShape.mark26, ByShape.mark73, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 26), (blockIndex 74), ByShape.mark26, ByShape.mark74, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 26), (blockIndex 75), ByShape.mark26, ByShape.mark75, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 26), (blockIndex 76), ByShape.mark26, ByShape.mark76, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 26), (blockIndex 77), ByShape.mark26, ByShape.mark77, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 26), (blockIndex 78), ByShape.mark26, ByShape.mark78, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 26), (blockIndex 79), ByShape.mark26, ByShape.mark79, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4928
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4960


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 80), ByShape.mark26, ByShape.mark80, ByShape.template453, [
      (EN.Certificate.SharedKeys.v10756,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 26), (blockIndex 81), ByShape.mark26, ByShape.mark81, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 26), (blockIndex 82), ByShape.mark26, ByShape.mark82, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 26), (blockIndex 83), ByShape.mark26, ByShape.mark83, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 26), (blockIndex 84), ByShape.mark26, ByShape.mark84, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 26), (blockIndex 85), ByShape.mark26, ByShape.mark85, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 26), (blockIndex 86), ByShape.mark26, ByShape.mark86, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 26), (blockIndex 87), ByShape.mark26, ByShape.mark87, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 26), (blockIndex 88), ByShape.mark26, ByShape.mark88, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 26), (blockIndex 89), ByShape.mark26, ByShape.mark89, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 90), ByShape.mark26, ByShape.mark90, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 26), (blockIndex 91), ByShape.mark26, ByShape.mark91, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 26), (blockIndex 92), ByShape.mark26, ByShape.mark92, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 26), (blockIndex 93), ByShape.mark26, ByShape.mark93, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02936,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 94), ByShape.mark26, ByShape.mark94, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08660,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 26), (blockIndex 95), ByShape.mark26, ByShape.mark95, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 26), (blockIndex 96), ByShape.mark26, ByShape.mark96, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 26), (blockIndex 97), ByShape.mark26, ByShape.mark97, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 98), ByShape.mark26, ByShape.mark98, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 26), (blockIndex 99), ByShape.mark26, ByShape.mark99, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 100), ByShape.mark26, ByShape.mark100, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 26), (blockIndex 101), ByShape.mark26, ByShape.mark101, ByShape.template454, [
       (EN.Certificate.SharedKeys.v03012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 102), ByShape.mark26, ByShape.mark102, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 26), (blockIndex 103), ByShape.mark26, ByShape.mark103, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 26), (blockIndex 104), ByShape.mark26, ByShape.mark104, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 26), (blockIndex 105), ByShape.mark26, ByShape.mark105, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 26), (blockIndex 106), ByShape.mark26, ByShape.mark106, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 26), (blockIndex 107), ByShape.mark26, ByShape.mark107, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 26), (blockIndex 108), ByShape.mark26, ByShape.mark108, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 26), (blockIndex 109), ByShape.mark26, ByShape.mark109, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10102,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 26), (blockIndex 110), ByShape.mark26, ByShape.mark110, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 26), (blockIndex 111), ByShape.mark26, ByShape.mark111, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4960
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4992


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 112), ByShape.mark26, ByShape.mark112, ByShape.template456, [
      (EN.Certificate.SharedKeys.v10095,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 26), (blockIndex 113), ByShape.mark26, ByShape.mark113, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 26), (blockIndex 114), ByShape.mark26, ByShape.mark114, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 26), (blockIndex 115), ByShape.mark26, ByShape.mark115, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 26), (blockIndex 116), ByShape.mark26, ByShape.mark116, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 26), (blockIndex 117), ByShape.mark26, ByShape.mark117, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10501,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 26), (blockIndex 118), ByShape.mark26, ByShape.mark118, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 26), (blockIndex 119), ByShape.mark26, ByShape.mark119, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10550,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 26), (blockIndex 120), ByShape.mark26, ByShape.mark120, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 26), (blockIndex 121), ByShape.mark26, ByShape.mark121, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 26), (blockIndex 122), ByShape.mark26, ByShape.mark122, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 26), (blockIndex 123), ByShape.mark26, ByShape.mark123, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 26), (blockIndex 124), ByShape.mark26, ByShape.mark124, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 26), (blockIndex 125), ByShape.mark26, ByShape.mark125, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 26), (blockIndex 126), ByShape.mark26, ByShape.mark126, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 26), (blockIndex 127), ByShape.mark26, ByShape.mark127, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 26), (blockIndex 128), ByShape.mark26, ByShape.mark128, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 26), (blockIndex 129), ByShape.mark26, ByShape.mark129, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 26), (blockIndex 130), ByShape.mark26, ByShape.mark130, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 26), (blockIndex 131), ByShape.mark26, ByShape.mark131, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 26), (blockIndex 132), ByShape.mark26, ByShape.mark132, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 26), (blockIndex 133), ByShape.mark26, ByShape.mark133, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 26), (blockIndex 134), ByShape.mark26, ByShape.mark134, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 26), (blockIndex 135), ByShape.mark26, ByShape.mark135, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 26), (blockIndex 136), ByShape.mark26, ByShape.mark136, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 26), (blockIndex 137), ByShape.mark26, ByShape.mark137, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 26), (blockIndex 138), ByShape.mark26, ByShape.mark138, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 26), (blockIndex 139), ByShape.mark26, ByShape.mark139, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 26), (blockIndex 140), ByShape.mark26, ByShape.mark140, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 26), (blockIndex 141), ByShape.mark26, ByShape.mark141, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 26), (blockIndex 142), ByShape.mark26, ByShape.mark142, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 26), (blockIndex 143), ByShape.mark26, ByShape.mark143, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4992
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5024


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 144), ByShape.mark26, ByShape.mark144, ByShape.template460, [
      (EN.Certificate.SharedKeys.v13251,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 26), (blockIndex 145), ByShape.mark26, ByShape.mark145, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13244,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 26), (blockIndex 146), ByShape.mark26, ByShape.mark146, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 26), (blockIndex 147), ByShape.mark26, ByShape.mark147, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 26), (blockIndex 148), ByShape.mark26, ByShape.mark148, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 26), (blockIndex 149), ByShape.mark26, ByShape.mark149, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 26), (blockIndex 150), ByShape.mark26, ByShape.mark150, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 26), (blockIndex 151), ByShape.mark26, ByShape.mark151, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 26), (blockIndex 152), ByShape.mark26, ByShape.mark152, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 26), (blockIndex 153), ByShape.mark26, ByShape.mark153, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 26), (blockIndex 154), ByShape.mark26, ByShape.mark154, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 26), (blockIndex 155), ByShape.mark26, ByShape.mark155, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 26), (blockIndex 156), ByShape.mark26, ByShape.mark156, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 26), (blockIndex 157), ByShape.mark26, ByShape.mark157, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 26), (blockIndex 158), ByShape.mark26, ByShape.mark158, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 26), (blockIndex 159), ByShape.mark26, ByShape.mark159, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 26), (blockIndex 160), ByShape.mark26, ByShape.mark160, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 26), (blockIndex 161), ByShape.mark26, ByShape.mark161, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 26), (blockIndex 162), ByShape.mark26, ByShape.mark162, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14120,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 26), (blockIndex 163), ByShape.mark26, ByShape.mark163, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 26), (blockIndex 164), ByShape.mark26, ByShape.mark164, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 26), (blockIndex 165), ByShape.mark26, ByShape.mark165, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14120,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 26), (blockIndex 166), ByShape.mark26, ByShape.mark166, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 26), (blockIndex 167), ByShape.mark26, ByShape.mark167, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 26), (blockIndex 168), ByShape.mark26, ByShape.mark168, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 26), (blockIndex 169), ByShape.mark26, ByShape.mark169, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 26), (blockIndex 170), ByShape.mark26, ByShape.mark170, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 26), (blockIndex 171), ByShape.mark26, ByShape.mark171, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 26), (blockIndex 172), ByShape.mark26, ByShape.mark172, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 173), ByShape.mark26, ByShape.mark173, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 26), (blockIndex 174), ByShape.mark26, ByShape.mark174, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 26), (blockIndex 175), ByShape.mark26, ByShape.mark175, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5024
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5056


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 176), ByShape.mark26, ByShape.mark176, ByShape.template463, [
      (EN.Certificate.SharedKeys.v02935,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 177), ByShape.mark26, ByShape.mark177, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 26), (blockIndex 178), ByShape.mark26, ByShape.mark178, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02951,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 26), (blockIndex 179), ByShape.mark26, ByShape.mark179, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 26), (blockIndex 180), ByShape.mark26, ByShape.mark180, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 181), ByShape.mark26, ByShape.mark181, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 26), (blockIndex 182), ByShape.mark26, ByShape.mark182, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 183), ByShape.mark26, ByShape.mark183, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 26), (blockIndex 184), ByShape.mark26, ByShape.mark184, ByShape.template463, [
       (EN.Certificate.SharedKeys.v03011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 26), (blockIndex 185), ByShape.mark26, ByShape.mark185, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 26), (blockIndex 186), ByShape.mark26, ByShape.mark186, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 26), (blockIndex 187), ByShape.mark26, ByShape.mark187, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10120,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 26), (blockIndex 188), ByShape.mark26, ByShape.mark188, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 26), (blockIndex 189), ByShape.mark26, ByShape.mark189, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10141,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 26), (blockIndex 190), ByShape.mark26, ByShape.mark190, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 26), (blockIndex 191), ByShape.mark26, ByShape.mark191, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 26), (blockIndex 192), ByShape.mark26, ByShape.mark192, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 26), (blockIndex 193), ByShape.mark26, ByShape.mark193, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 26), (blockIndex 194), ByShape.mark26, ByShape.mark194, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 26), (blockIndex 195), ByShape.mark26, ByShape.mark195, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 26), (blockIndex 196), ByShape.mark26, ByShape.mark196, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 26), (blockIndex 197), ByShape.mark26, ByShape.mark197, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 26), (blockIndex 198), ByShape.mark26, ByShape.mark198, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12714,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 26), (blockIndex 199), ByShape.mark26, ByShape.mark199, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12682,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 26), (blockIndex 200), ByShape.mark26, ByShape.mark200, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 26), (blockIndex 201), ByShape.mark26, ByShape.mark201, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 26), (blockIndex 202), ByShape.mark26, ByShape.mark202, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 26), (blockIndex 203), ByShape.mark26, ByShape.mark203, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 26), (blockIndex 204), ByShape.mark26, ByShape.mark204, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 26), (blockIndex 205), ByShape.mark26, ByShape.mark205, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 26), (blockIndex 206), ByShape.mark26, ByShape.mark206, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 26), (blockIndex 207), ByShape.mark26, ByShape.mark207, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5056
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5088


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 208), ByShape.mark26, ByShape.mark208, ByShape.template467, [
      (EN.Certificate.SharedKeys.v13250,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 26), (blockIndex 209), ByShape.mark26, ByShape.mark209, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13250,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 26), (blockIndex 210), ByShape.mark26, ByShape.mark210, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 26), (blockIndex 211), ByShape.mark26, ByShape.mark211, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 26), (blockIndex 212), ByShape.mark26, ByShape.mark212, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 26), (blockIndex 213), ByShape.mark26, ByShape.mark213, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 26), (blockIndex 214), ByShape.mark26, ByShape.mark214, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 26), (blockIndex 215), ByShape.mark26, ByShape.mark215, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10666,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 26), (blockIndex 216), ByShape.mark26, ByShape.mark216, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 26), (blockIndex 217), ByShape.mark26, ByShape.mark217, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 26), (blockIndex 218), ByShape.mark26, ByShape.mark218, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 26), (blockIndex 219), ByShape.mark26, ByShape.mark219, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10512,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 26), (blockIndex 220), ByShape.mark26, ByShape.mark220, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 26), (blockIndex 221), ByShape.mark26, ByShape.mark221, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 26), (blockIndex 222), ByShape.mark26, ByShape.mark222, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10561,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 26), (blockIndex 223), ByShape.mark26, ByShape.mark223, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 26), (blockIndex 224), ByShape.mark26, ByShape.mark224, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 26), (blockIndex 225), ByShape.mark26, ByShape.mark225, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 26), (blockIndex 226), ByShape.mark26, ByShape.mark226, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11397,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 26), (blockIndex 227), ByShape.mark26, ByShape.mark227, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 26), (blockIndex 228), ByShape.mark26, ByShape.mark228, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 26), (blockIndex 229), ByShape.mark26, ByShape.mark229, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 26), (blockIndex 230), ByShape.mark26, ByShape.mark230, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 26), (blockIndex 231), ByShape.mark26, ByShape.mark231, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 26), (blockIndex 232), ByShape.mark26, ByShape.mark232, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 26), (blockIndex 233), ByShape.mark26, ByShape.mark233, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11416,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 26), (blockIndex 234), ByShape.mark26, ByShape.mark234, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 26), (blockIndex 235), ByShape.mark26, ByShape.mark235, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 26), (blockIndex 236), ByShape.mark26, ByShape.mark236, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 26), (blockIndex 237), ByShape.mark26, ByShape.mark237, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 26), (blockIndex 238), ByShape.mark26, ByShape.mark238, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 26), (blockIndex 239), ByShape.mark26, ByShape.mark239, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5088
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5120


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 240), ByShape.mark26, ByShape.mark240, ByShape.template470, [
      (EN.Certificate.SharedKeys.v13785,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 26), (blockIndex 241), ByShape.mark26, ByShape.mark241, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 26), (blockIndex 242), ByShape.mark26, ByShape.mark242, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 26), (blockIndex 243), ByShape.mark26, ByShape.mark243, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 26), (blockIndex 244), ByShape.mark26, ByShape.mark244, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14126,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 26), (blockIndex 245), ByShape.mark26, ByShape.mark245, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 26), (blockIndex 246), ByShape.mark26, ByShape.mark246, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14212,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 26), (blockIndex 247), ByShape.mark26, ByShape.mark247, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 26), (blockIndex 248), ByShape.mark26, ByShape.mark248, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14125,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 26), (blockIndex 249), ByShape.mark26, ByShape.mark249, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 26), (blockIndex 250), ByShape.mark26, ByShape.mark250, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 26), (blockIndex 251), ByShape.mark26, ByShape.mark251, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 26), (blockIndex 252), ByShape.mark26, ByShape.mark252, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 26), (blockIndex 253), ByShape.mark26, ByShape.mark253, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 26), (blockIndex 254), ByShape.mark26, ByShape.mark254, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 26), (blockIndex 255), ByShape.mark26, ByShape.mark255, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13501,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 26), (blockIndex 256), ByShape.mark26, ByShape.mark256, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13508,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 26), (blockIndex 257), ByShape.mark26, ByShape.mark257, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13461,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 26), (blockIndex 258), ByShape.mark26, ByShape.mark258, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13481,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 26), (blockIndex 259), ByShape.mark26, ByShape.mark259, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13515,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 26), (blockIndex 260), ByShape.mark26, ByShape.mark260, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13487,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 26), (blockIndex 261), ByShape.mark26, ByShape.mark261, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13468,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 26), (blockIndex 262), ByShape.mark26, ByShape.mark262, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13475,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 26), (blockIndex 263), ByShape.mark26, ByShape.mark263, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13494,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 26), (blockIndex 264), ByShape.mark26, ByShape.mark264, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 26), (blockIndex 265), ByShape.mark26, ByShape.mark265, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 26), (blockIndex 266), ByShape.mark26, ByShape.mark266, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 26), (blockIndex 267), ByShape.mark26, ByShape.mark267, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 26), (blockIndex 268), ByShape.mark26, ByShape.mark268, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 26), (blockIndex 269), ByShape.mark26, ByShape.mark269, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 26), (blockIndex 270), ByShape.mark26, ByShape.mark270, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 26), (blockIndex 271), ByShape.mark26, ByShape.mark271, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5120
end
end
end

/- ENReplay.Batches.ProofsBlock345.B0111 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5152


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 272), ByShape.mark26, ByShape.mark272, ByShape.template473, [
      (EN.Certificate.SharedKeys.v14619,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 26), (blockIndex 273), ByShape.mark26, ByShape.mark273, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 26), (blockIndex 274), ByShape.mark26, ByShape.mark274, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 26), (blockIndex 275), ByShape.mark26, ByShape.mark275, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 26), (blockIndex 276), ByShape.mark26, ByShape.mark276, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 26), (blockIndex 277), ByShape.mark26, ByShape.mark277, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 26), (blockIndex 278), ByShape.mark26, ByShape.mark278, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 26), (blockIndex 279), ByShape.mark26, ByShape.mark279, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 26), (blockIndex 280), ByShape.mark26, ByShape.mark280, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 26), (blockIndex 281), ByShape.mark26, ByShape.mark281, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 26), (blockIndex 282), ByShape.mark26, ByShape.mark282, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 26), (blockIndex 283), ByShape.mark26, ByShape.mark283, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 26), (blockIndex 284), ByShape.mark26, ByShape.mark284, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 26), (blockIndex 285), ByShape.mark26, ByShape.mark285, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14965,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 26), (blockIndex 286), ByShape.mark26, ByShape.mark286, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14960,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 26), (blockIndex 287), ByShape.mark26, ByShape.mark287, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 26), (blockIndex 288), ByShape.mark26, ByShape.mark288, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 26), (blockIndex 289), ByShape.mark26, ByShape.mark289, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 26), (blockIndex 290), ByShape.mark26, ByShape.mark290, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 26), (blockIndex 291), ByShape.mark26, ByShape.mark291, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14979,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 26), (blockIndex 292), ByShape.mark26, ByShape.mark292, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15014,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 26), (blockIndex 293), ByShape.mark26, ByShape.mark293, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15000,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 26), (blockIndex 294), ByShape.mark26, ByShape.mark294, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15007,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 26), (blockIndex 295), ByShape.mark26, ByShape.mark295, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 26), (blockIndex 296), ByShape.mark26, ByShape.mark296, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 26), (blockIndex 297), ByShape.mark26, ByShape.mark297, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14828,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 26), (blockIndex 298), ByShape.mark26, ByShape.mark298, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 26), (blockIndex 299), ByShape.mark26, ByShape.mark299, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 26), (blockIndex 300), ByShape.mark26, ByShape.mark300, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 26), (blockIndex 301), ByShape.mark26, ByShape.mark301, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 26), (blockIndex 302), ByShape.mark26, ByShape.mark302, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 26), (blockIndex 303), ByShape.mark26, ByShape.mark303, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5152
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5184


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 304), ByShape.mark26, ByShape.mark304, ByShape.template476, [
      (EN.Certificate.SharedKeys.v14839,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 26), (blockIndex 305), ByShape.mark26, ByShape.mark305, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 26), (blockIndex 306), ByShape.mark26, ByShape.mark306, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 26), (blockIndex 307), ByShape.mark26, ByShape.mark307, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 26), (blockIndex 308), ByShape.mark26, ByShape.mark308, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 26), (blockIndex 309), ByShape.mark26, ByShape.mark309, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 26), (blockIndex 310), ByShape.mark26, ByShape.mark310, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 26), (blockIndex 311), ByShape.mark26, ByShape.mark311, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 26), (blockIndex 312), ByShape.mark26, ByShape.mark312, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 26), (blockIndex 313), ByShape.mark26, ByShape.mark313, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 26), (blockIndex 314), ByShape.mark26, ByShape.mark314, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 26), (blockIndex 315), ByShape.mark26, ByShape.mark315, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 26), (blockIndex 316), ByShape.mark26, ByShape.mark316, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 26), (blockIndex 317), ByShape.mark26, ByShape.mark317, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 26), (blockIndex 318), ByShape.mark26, ByShape.mark318, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15201,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 26), (blockIndex 319), ByShape.mark26, ByShape.mark319, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15206,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 26), (blockIndex 320), ByShape.mark26, ByShape.mark320, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 26), (blockIndex 321), ByShape.mark26, ByShape.mark321, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 26), (blockIndex 322), ByShape.mark26, ByShape.mark322, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 26), (blockIndex 323), ByShape.mark26, ByShape.mark323, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 26), (blockIndex 324), ByShape.mark26, ByShape.mark324, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 26), (blockIndex 325), ByShape.mark26, ByShape.mark325, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15213,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 26), (blockIndex 326), ByShape.mark26, ByShape.mark326, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 26), (blockIndex 327), ByShape.mark26, ByShape.mark327, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 26), (blockIndex 328), ByShape.mark26, ByShape.mark328, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 26), (blockIndex 329), ByShape.mark26, ByShape.mark329, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 26), (blockIndex 330), ByShape.mark26, ByShape.mark330, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 26), (blockIndex 331), ByShape.mark26, ByShape.mark331, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 26), (blockIndex 332), ByShape.mark26, ByShape.mark332, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 26), (blockIndex 333), ByShape.mark26, ByShape.mark333, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 26), (blockIndex 334), ByShape.mark26, ByShape.mark334, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 26), (blockIndex 335), ByShape.mark26, ByShape.mark335, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15399,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5184
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5216


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 336), ByShape.mark26, ByShape.mark336, ByShape.template479, [
      (EN.Certificate.SharedKeys.v15334,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 26), (blockIndex 337), ByShape.mark26, ByShape.mark337, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 26), (blockIndex 338), ByShape.mark26, ByShape.mark338, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 27), (blockIndex 27), ByShape.mark27, ByShape.mark27, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 27), (blockIndex 28), ByShape.mark27, ByShape.mark28, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 29), ByShape.mark27, ByShape.mark29, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 27), (blockIndex 30), ByShape.mark27, ByShape.mark30, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06493,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 31), ByShape.mark27, ByShape.mark31, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25213,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 27), (blockIndex 32), ByShape.mark27, ByShape.mark32, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06535,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 33), ByShape.mark27, ByShape.mark33, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 27), (blockIndex 34), ByShape.mark27, ByShape.mark34, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove80),
       (EN.Certificate.SharedKeys.v25206,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 27), (blockIndex 35), ByShape.mark27, ByShape.mark35, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 36), ByShape.mark27, ByShape.mark36, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 27), (blockIndex 37), ByShape.mark27, ByShape.mark37, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25395,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 27), (blockIndex 38), ByShape.mark27, ByShape.mark38, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25400,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 27), (blockIndex 39), ByShape.mark27, ByShape.mark39, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25416,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 27), (blockIndex 40), ByShape.mark27, ByShape.mark40, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 27), (blockIndex 41), ByShape.mark27, ByShape.mark41, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove82),
       (EN.Certificate.SharedKeys.v25409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 27), (blockIndex 42), ByShape.mark27, ByShape.mark42, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 27), (blockIndex 43), ByShape.mark27, ByShape.mark43, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 27), (blockIndex 44), ByShape.mark27, ByShape.mark44, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove82),
       (EN.Certificate.SharedKeys.v25404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 27), (blockIndex 45), ByShape.mark27, ByShape.mark45, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 27), (blockIndex 46), ByShape.mark27, ByShape.mark46, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 47), ByShape.mark27, ByShape.mark47, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 27), (blockIndex 48), ByShape.mark27, ByShape.mark48, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 49), ByShape.mark27, ByShape.mark49, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 27), (blockIndex 50), ByShape.mark27, ByShape.mark50, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 51), ByShape.mark27, ByShape.mark51, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 27), (blockIndex 52), ByShape.mark27, ByShape.mark52, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 53), ByShape.mark27, ByShape.mark53, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18430,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 27), (blockIndex 54), ByShape.mark27, ByShape.mark54, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06491,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 55), ByShape.mark27, ByShape.mark55, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5216
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5248


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 56), ByShape.mark27, ByShape.mark56, ByShape.template483, [
      (EN.Certificate.SharedKeys.v06533,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 57), ByShape.mark27, ByShape.mark57, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 27), (blockIndex 58), ByShape.mark27, ByShape.mark58, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 59), ByShape.mark27, ByShape.mark59, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 27), (blockIndex 60), ByShape.mark27, ByShape.mark60, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18428,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27741,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 27), (blockIndex 61), ByShape.mark27, ByShape.mark61, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19471,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 27), (blockIndex 62), ByShape.mark27, ByShape.mark62, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19493,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 27), (blockIndex 63), ByShape.mark27, ByShape.mark63, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19496,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 27), (blockIndex 64), ByShape.mark27, ByShape.mark64, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19498,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 27), (blockIndex 65), ByShape.mark27, ByShape.mark65, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19497,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 27), (blockIndex 66), ByShape.mark27, ByShape.mark66, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 27), (blockIndex 67), ByShape.mark27, ByShape.mark67, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 27), (blockIndex 68), ByShape.mark27, ByShape.mark68, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19499,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 27), (blockIndex 69), ByShape.mark27, ByShape.mark69, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19500,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 27), (blockIndex 70), ByShape.mark27, ByShape.mark70, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 27), (blockIndex 71), ByShape.mark27, ByShape.mark71, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 27), (blockIndex 72), ByShape.mark27, ByShape.mark72, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 27), (blockIndex 73), ByShape.mark27, ByShape.mark73, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 27), (blockIndex 74), ByShape.mark27, ByShape.mark74, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 27), (blockIndex 75), ByShape.mark27, ByShape.mark75, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 27), (blockIndex 76), ByShape.mark27, ByShape.mark76, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 27), (blockIndex 77), ByShape.mark27, ByShape.mark77, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 27), (blockIndex 78), ByShape.mark27, ByShape.mark78, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 27), (blockIndex 79), ByShape.mark27, ByShape.mark79, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 27), (blockIndex 80), ByShape.mark27, ByShape.mark80, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 27), (blockIndex 81), ByShape.mark27, ByShape.mark81, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19716,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 27), (blockIndex 82), ByShape.mark27, ByShape.mark82, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19717,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 27), (blockIndex 83), ByShape.mark27, ByShape.mark83, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19712,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 27), (blockIndex 84), ByShape.mark27, ByShape.mark84, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19677,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 27), (blockIndex 85), ByShape.mark27, ByShape.mark85, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 27), (blockIndex 86), ByShape.mark27, ByShape.mark86, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 27), (blockIndex 87), ByShape.mark27, ByShape.mark87, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19719,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5248
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5280


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 88), ByShape.mark27, ByShape.mark88, ByShape.template487, [
      (EN.Certificate.SharedKeys.v19718,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
      (EN.Certificate.SharedKeys.v29070,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 27), (blockIndex 89), ByShape.mark27, ByShape.mark89, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06441,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 90), ByShape.mark27, ByShape.mark90, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18516,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28482,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 27), (blockIndex 91), ByShape.mark27, ByShape.mark91, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 92), ByShape.mark27, ByShape.mark92, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28513,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 27), (blockIndex 93), ByShape.mark27, ByShape.mark93, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 94), ByShape.mark27, ByShape.mark94, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18542,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28512,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 27), (blockIndex 95), ByShape.mark27, ByShape.mark95, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 96), ByShape.mark27, ByShape.mark96, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18546,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28514,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 27), (blockIndex 97), ByShape.mark27, ByShape.mark97, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06490,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 98), ByShape.mark27, ByShape.mark98, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18524,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28491,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 27), (blockIndex 99), ByShape.mark27, ByShape.mark99, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06532,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 100), ByShape.mark27, ByShape.mark100, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18531,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28506,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 27), (blockIndex 101), ByShape.mark27, ByShape.mark101, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 102), ByShape.mark27, ByShape.mark102, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28517,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 27), (blockIndex 103), ByShape.mark27, ByShape.mark103, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18544,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28515,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 27), (blockIndex 104), ByShape.mark27, ByShape.mark104, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19554,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 27), (blockIndex 105), ByShape.mark27, ByShape.mark105, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 27), (blockIndex 106), ByShape.mark27, ByShape.mark106, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 27), (blockIndex 107), ByShape.mark27, ByShape.mark107, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 27), (blockIndex 108), ByShape.mark27, ByShape.mark108, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 27), (blockIndex 109), ByShape.mark27, ByShape.mark109, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19563,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 27), (blockIndex 110), ByShape.mark27, ByShape.mark110, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 27), (blockIndex 111), ByShape.mark27, ByShape.mark111, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 27), (blockIndex 112), ByShape.mark27, ByShape.mark112, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 27), (blockIndex 113), ByShape.mark27, ByShape.mark113, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18741,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 27), (blockIndex 114), ByShape.mark27, ByShape.mark114, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 27), (blockIndex 115), ByShape.mark27, ByShape.mark115, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 27), (blockIndex 116), ByShape.mark27, ByShape.mark116, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 27), (blockIndex 117), ByShape.mark27, ByShape.mark117, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 27), (blockIndex 118), ByShape.mark27, ByShape.mark118, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 27), (blockIndex 119), ByShape.mark27, ByShape.mark119, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5280
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5312


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 120), ByShape.mark27, ByShape.mark120, ByShape.template491, [
      (EN.Certificate.SharedKeys.v18779,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
      (EN.Certificate.SharedKeys.v28638,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 27), (blockIndex 121), ByShape.mark27, ByShape.mark121, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 27), (blockIndex 122), ByShape.mark27, ByShape.mark122, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 27), (blockIndex 123), ByShape.mark27, ByShape.mark123, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 27), (blockIndex 124), ByShape.mark27, ByShape.mark124, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 27), (blockIndex 125), ByShape.mark27, ByShape.mark125, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 27), (blockIndex 126), ByShape.mark27, ByShape.mark126, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v29320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 27), (blockIndex 127), ByShape.mark27, ByShape.mark127, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 27), (blockIndex 128), ByShape.mark27, ByShape.mark128, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 27), (blockIndex 129), ByShape.mark27, ByShape.mark129, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v29286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 27), (blockIndex 130), ByShape.mark27, ByShape.mark130, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 27), (blockIndex 131), ByShape.mark27, ByShape.mark131, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v29329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 27), (blockIndex 132), ByShape.mark27, ByShape.mark132, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 27), (blockIndex 133), ByShape.mark27, ByShape.mark133, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 27), (blockIndex 134), ByShape.mark27, ByShape.mark134, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 27), (blockIndex 135), ByShape.mark27, ByShape.mark135, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 27), (blockIndex 136), ByShape.mark27, ByShape.mark136, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 27), (blockIndex 137), ByShape.mark27, ByShape.mark137, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 27), (blockIndex 138), ByShape.mark27, ByShape.mark138, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 27), (blockIndex 139), ByShape.mark27, ByShape.mark139, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31454,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 27), (blockIndex 140), ByShape.mark27, ByShape.mark140, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31455,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 27), (blockIndex 141), ByShape.mark27, ByShape.mark141, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 27), (blockIndex 142), ByShape.mark27, ByShape.mark142, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 27), (blockIndex 143), ByShape.mark27, ByShape.mark143, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 27), (blockIndex 144), ByShape.mark27, ByShape.mark144, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 27), (blockIndex 145), ByShape.mark27, ByShape.mark145, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 27), (blockIndex 146), ByShape.mark27, ByShape.mark146, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 27), (blockIndex 147), ByShape.mark27, ByShape.mark147, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 27), (blockIndex 148), ByShape.mark27, ByShape.mark148, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 27), (blockIndex 149), ByShape.mark27, ByShape.mark149, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31828,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 27), (blockIndex 150), ByShape.mark27, ByShape.mark150, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 27), (blockIndex 151), ByShape.mark27, ByShape.mark151, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23016,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5312
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5344


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 152), ByShape.mark27, ByShape.mark152, ByShape.template495, [
      (EN.Certificate.SharedKeys.v23056,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
      (EN.Certificate.SharedKeys.v31501,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 27), (blockIndex 153), ByShape.mark27, ByShape.mark153, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31507,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 27), (blockIndex 154), ByShape.mark27, ByShape.mark154, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31508,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 27), (blockIndex 155), ByShape.mark27, ByShape.mark155, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31488,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 27), (blockIndex 156), ByShape.mark27, ByShape.mark156, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31497,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 27), (blockIndex 157), ByShape.mark27, ByShape.mark157, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31482,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 27), (blockIndex 158), ByShape.mark27, ByShape.mark158, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31511,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 27), (blockIndex 159), ByShape.mark27, ByShape.mark159, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31504,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 27), (blockIndex 160), ByShape.mark27, ByShape.mark160, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31509,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 27), (blockIndex 161), ByShape.mark27, ByShape.mark161, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 27), (blockIndex 162), ByShape.mark27, ByShape.mark162, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 27), (blockIndex 163), ByShape.mark27, ByShape.mark163, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 27), (blockIndex 164), ByShape.mark27, ByShape.mark164, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 27), (blockIndex 165), ByShape.mark27, ByShape.mark165, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v31879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 27), (blockIndex 166), ByShape.mark27, ByShape.mark166, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 27), (blockIndex 167), ByShape.mark27, ByShape.mark167, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 27), (blockIndex 168), ByShape.mark27, ByShape.mark168, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v31857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 27), (blockIndex 169), ByShape.mark27, ByShape.mark169, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 27), (blockIndex 170), ByShape.mark27, ByShape.mark170, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 27), (blockIndex 171), ByShape.mark27, ByShape.mark171, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v31891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 27), (blockIndex 172), ByShape.mark27, ByShape.mark172, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06440,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 173), ByShape.mark27, ByShape.mark173, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 27), (blockIndex 174), ByShape.mark27, ByShape.mark174, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 175), ByShape.mark27, ByShape.mark175, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 27), (blockIndex 176), ByShape.mark27, ByShape.mark176, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 177), ByShape.mark27, ByShape.mark177, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 27), (blockIndex 178), ByShape.mark27, ByShape.mark178, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 179), ByShape.mark27, ByShape.mark179, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32260,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 27), (blockIndex 180), ByShape.mark27, ByShape.mark180, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06489,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 181), ByShape.mark27, ByShape.mark181, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 27), (blockIndex 182), ByShape.mark27, ByShape.mark182, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06531,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 183), ByShape.mark27, ByShape.mark183, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5344
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5376


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 184), ByShape.mark27, ByShape.mark184, ByShape.template497, [
      (EN.Certificate.SharedKeys.v06629,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 185), ByShape.mark27, ByShape.mark185, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 27), (blockIndex 186), ByShape.mark27, ByShape.mark186, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32247,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 27), (blockIndex 187), ByShape.mark27, ByShape.mark187, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24241,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32716,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 27), (blockIndex 188), ByShape.mark27, ByShape.mark188, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 27), (blockIndex 189), ByShape.mark27, ByShape.mark189, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 27), (blockIndex 190), ByShape.mark27, ByShape.mark190, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 27), (blockIndex 191), ByShape.mark27, ByShape.mark191, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 27), (blockIndex 192), ByShape.mark27, ByShape.mark192, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24249,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 27), (blockIndex 193), ByShape.mark27, ByShape.mark193, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24248,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 27), (blockIndex 194), ByShape.mark27, ByShape.mark194, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 27), (blockIndex 195), ByShape.mark27, ByShape.mark195, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 27), (blockIndex 196), ByShape.mark27, ByShape.mark196, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 27), (blockIndex 197), ByShape.mark27, ByShape.mark197, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 27), (blockIndex 198), ByShape.mark27, ByShape.mark198, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 27), (blockIndex 199), ByShape.mark27, ByShape.mark199, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 27), (blockIndex 200), ByShape.mark27, ByShape.mark200, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 27), (blockIndex 201), ByShape.mark27, ByShape.mark201, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 27), (blockIndex 202), ByShape.mark27, ByShape.mark202, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 27), (blockIndex 203), ByShape.mark27, ByShape.mark203, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 27), (blockIndex 204), ByShape.mark27, ByShape.mark204, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 27), (blockIndex 205), ByShape.mark27, ByShape.mark205, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 27), (blockIndex 206), ByShape.mark27, ByShape.mark206, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24398,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 27), (blockIndex 207), ByShape.mark27, ByShape.mark207, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 27), (blockIndex 208), ByShape.mark27, ByShape.mark208, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 27), (blockIndex 209), ByShape.mark27, ByShape.mark209, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v32828,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 27), (blockIndex 210), ByShape.mark27, ByShape.mark210, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 27), (blockIndex 211), ByShape.mark27, ByShape.mark211, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 27), (blockIndex 212), ByShape.mark27, ByShape.mark212, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v32783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 27), (blockIndex 213), ByShape.mark27, ByShape.mark213, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 27), (blockIndex 214), ByShape.mark27, ByShape.mark214, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 27), (blockIndex 215), ByShape.mark27, ByShape.mark215, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5376
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5408


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 216), ByShape.mark27, ByShape.mark216, ByShape.template502, [
      (EN.Certificate.SharedKeys.v25821,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v33218,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 27), (blockIndex 217), ByShape.mark27, ByShape.mark217, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33221,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 27), (blockIndex 218), ByShape.mark27, ByShape.mark218, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 27), (blockIndex 219), ByShape.mark27, ByShape.mark219, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 27), (blockIndex 220), ByShape.mark27, ByShape.mark220, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 27), (blockIndex 221), ByShape.mark27, ByShape.mark221, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 27), (blockIndex 222), ByShape.mark27, ByShape.mark222, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 27), (blockIndex 223), ByShape.mark27, ByShape.mark223, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33209,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 27), (blockIndex 224), ByShape.mark27, ByShape.mark224, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26659,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 27), (blockIndex 225), ByShape.mark27, ByShape.mark225, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 27), (blockIndex 226), ByShape.mark27, ByShape.mark226, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 27), (blockIndex 227), ByShape.mark27, ByShape.mark227, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 27), (blockIndex 228), ByShape.mark27, ByShape.mark228, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26699,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 27), (blockIndex 229), ByShape.mark27, ByShape.mark229, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 27), (blockIndex 230), ByShape.mark27, ByShape.mark230, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 27), (blockIndex 231), ByShape.mark27, ByShape.mark231, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26710,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 27), (blockIndex 232), ByShape.mark27, ByShape.mark232, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 27), (blockIndex 233), ByShape.mark27, ByShape.mark233, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26711,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 27), (blockIndex 234), ByShape.mark27, ByShape.mark234, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33247,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 27), (blockIndex 235), ByShape.mark27, ByShape.mark235, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25947,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 27), (blockIndex 236), ByShape.mark27, ByShape.mark236, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25954,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 27), (blockIndex 237), ByShape.mark27, ByShape.mark237, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 27), (blockIndex 238), ByShape.mark27, ByShape.mark238, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 27), (blockIndex 239), ByShape.mark27, ByShape.mark239, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25938,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 27), (blockIndex 240), ByShape.mark27, ByShape.mark240, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25936,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 27), (blockIndex 241), ByShape.mark27, ByShape.mark241, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25955,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 27), (blockIndex 242), ByShape.mark27, ByShape.mark242, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25952,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 27), (blockIndex 243), ByShape.mark27, ByShape.mark243, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25956,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 27), (blockIndex 244), ByShape.mark27, ByShape.mark244, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 27), (blockIndex 245), ByShape.mark27, ByShape.mark245, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 27), (blockIndex 246), ByShape.mark27, ByShape.mark246, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26973,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 27), (blockIndex 247), ByShape.mark27, ByShape.mark247, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5408
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5440


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 248), ByShape.mark27, ByShape.mark248, ByShape.template505, [
      (EN.Certificate.SharedKeys.v26964,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
      (EN.Certificate.SharedKeys.v33895,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 27), (blockIndex 249), ByShape.mark27, ByShape.mark249, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 27), (blockIndex 250), ByShape.mark27, ByShape.mark250, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26943,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 27), (blockIndex 251), ByShape.mark27, ByShape.mark251, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 27), (blockIndex 252), ByShape.mark27, ByShape.mark252, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26975,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 27), (blockIndex 253), ByShape.mark27, ByShape.mark253, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26974,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 27), (blockIndex 254), ByShape.mark27, ByShape.mark254, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26976,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 27), (blockIndex 255), ByShape.mark27, ByShape.mark255, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 27), (blockIndex 256), ByShape.mark27, ByShape.mark256, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 27), (blockIndex 257), ByShape.mark27, ByShape.mark257, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33430,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 27), (blockIndex 258), ByShape.mark27, ByShape.mark258, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 27), (blockIndex 259), ByShape.mark27, ByShape.mark259, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33391,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 27), (blockIndex 260), ByShape.mark27, ByShape.mark260, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33400,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 27), (blockIndex 261), ByShape.mark27, ByShape.mark261, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33433,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 27), (blockIndex 262), ByShape.mark27, ByShape.mark262, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 27), (blockIndex 263), ByShape.mark27, ByShape.mark263, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 27), (blockIndex 264), ByShape.mark27, ByShape.mark264, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33940,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 27), (blockIndex 265), ByShape.mark27, ByShape.mark265, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 27), (blockIndex 266), ByShape.mark27, ByShape.mark266, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 27), (blockIndex 267), ByShape.mark27, ByShape.mark267, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 27), (blockIndex 268), ByShape.mark27, ByShape.mark268, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33941,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 27), (blockIndex 269), ByShape.mark27, ByShape.mark269, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 27), (blockIndex 270), ByShape.mark27, ByShape.mark270, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 27), (blockIndex 271), ByShape.mark27, ByShape.mark271, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 27), (blockIndex 272), ByShape.mark27, ByShape.mark272, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33951,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 27), (blockIndex 273), ByShape.mark27, ByShape.mark273, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 27), (blockIndex 274), ByShape.mark27, ByShape.mark274, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33459,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 27), (blockIndex 275), ByShape.mark27, ByShape.mark275, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33509,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 27), (blockIndex 276), ByShape.mark27, ByShape.mark276, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33508,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 27), (blockIndex 277), ByShape.mark27, ByShape.mark277, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33510,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 27), (blockIndex 278), ByShape.mark27, ByShape.mark278, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33469,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 27), (blockIndex 279), ByShape.mark27, ByShape.mark279, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5440
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5472


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 280), ByShape.mark27, ByShape.mark280, ByShape.template508, [
      (EN.Certificate.SharedKeys.v26331,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
      (EN.Certificate.SharedKeys.v33448,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 27), (blockIndex 281), ByShape.mark27, ByShape.mark281, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33511,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 27), (blockIndex 282), ByShape.mark27, ByShape.mark282, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33493,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 27), (blockIndex 283), ByShape.mark27, ByShape.mark283, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33499,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 27), (blockIndex 284), ByShape.mark27, ByShape.mark284, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 27), (blockIndex 285), ByShape.mark27, ByShape.mark285, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 27), (blockIndex 286), ByShape.mark27, ByShape.mark286, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 27), (blockIndex 287), ByShape.mark27, ByShape.mark287, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 27), (blockIndex 288), ByShape.mark27, ByShape.mark288, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 27), (blockIndex 289), ByShape.mark27, ByShape.mark289, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34001,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 27), (blockIndex 290), ByShape.mark27, ByShape.mark290, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 27), (blockIndex 291), ByShape.mark27, ByShape.mark291, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27135,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 27), (blockIndex 292), ByShape.mark27, ByShape.mark292, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 27), (blockIndex 293), ByShape.mark27, ByShape.mark293, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34002,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 27), (blockIndex 294), ByShape.mark27, ByShape.mark294, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 27), (blockIndex 295), ByShape.mark27, ByShape.mark295, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30524,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 27), (blockIndex 296), ByShape.mark27, ByShape.mark296, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30558,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 27), (blockIndex 297), ByShape.mark27, ByShape.mark297, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30564,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 27), (blockIndex 298), ByShape.mark27, ByShape.mark298, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30565,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 27), (blockIndex 299), ByShape.mark27, ByShape.mark299, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30534,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 27), (blockIndex 300), ByShape.mark27, ByShape.mark300, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 27), (blockIndex 301), ByShape.mark27, ByShape.mark301, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30569,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 27), (blockIndex 302), ByShape.mark27, ByShape.mark302, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30566,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 27), (blockIndex 303), ByShape.mark27, ByShape.mark303, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30567,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 27), (blockIndex 304), ByShape.mark27, ByShape.mark304, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30568,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 27), (blockIndex 305), ByShape.mark27, ByShape.mark305, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34255,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 27), (blockIndex 306), ByShape.mark27, ByShape.mark306, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 27), (blockIndex 307), ByShape.mark27, ByShape.mark307, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 27), (blockIndex 308), ByShape.mark27, ByShape.mark308, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 27), (blockIndex 309), ByShape.mark27, ByShape.mark309, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 27), (blockIndex 310), ByShape.mark27, ByShape.mark310, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 27), (blockIndex 311), ByShape.mark27, ByShape.mark311, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5472
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5504


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 312), ByShape.mark27, ByShape.mark312, ByShape.template511, [
      (EN.Certificate.SharedKeys.v31079,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
      (EN.Certificate.SharedKeys.v34282,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 27), (blockIndex 313), ByShape.mark27, ByShape.mark313, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 27), (blockIndex 314), ByShape.mark27, ByShape.mark314, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 27), (blockIndex 315), ByShape.mark27, ByShape.mark315, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 27), (blockIndex 316), ByShape.mark27, ByShape.mark316, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 27), (blockIndex 317), ByShape.mark27, ByShape.mark317, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 27), (blockIndex 318), ByShape.mark27, ByShape.mark318, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 27), (blockIndex 319), ByShape.mark27, ByShape.mark319, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 27), (blockIndex 320), ByShape.mark27, ByShape.mark320, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 27), (blockIndex 321), ByShape.mark27, ByShape.mark321, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 27), (blockIndex 322), ByShape.mark27, ByShape.mark322, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 27), (blockIndex 323), ByShape.mark27, ByShape.mark323, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 27), (blockIndex 324), ByShape.mark27, ByShape.mark324, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34126,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 27), (blockIndex 325), ByShape.mark27, ByShape.mark325, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34137,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 27), (blockIndex 326), ByShape.mark27, ByShape.mark326, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 27), (blockIndex 327), ByShape.mark27, ByShape.mark327, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31102,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 27), (blockIndex 328), ByShape.mark27, ByShape.mark328, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31135,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 27), (blockIndex 329), ByShape.mark27, ByShape.mark329, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31141,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 27), (blockIndex 330), ByShape.mark27, ByShape.mark330, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 27), (blockIndex 331), ByShape.mark27, ByShape.mark331, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31131,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 27), (blockIndex 332), ByShape.mark27, ByShape.mark332, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 27), (blockIndex 333), ByShape.mark27, ByShape.mark333, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31120,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 27), (blockIndex 334), ByShape.mark27, ByShape.mark334, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 27), (blockIndex 335), ByShape.mark27, ByShape.mark335, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 27), (blockIndex 336), ByShape.mark27, ByShape.mark336, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31138,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 27), (blockIndex 337), ByShape.mark27, ByShape.mark337, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31143,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 27), (blockIndex 338), ByShape.mark27, ByShape.mark338, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31144,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 28), (blockIndex 28), ByShape.mark28, ByShape.mark28, ByShape.template446, [
       (EN.Certificate.SharedKeys.v02933,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 29), ByShape.mark28, ByShape.mark29, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 28), (blockIndex 30), ByShape.mark28, ByShape.mark30, ByShape.template446, [
       (EN.Certificate.SharedKeys.v02967,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 31), ByShape.mark28, ByShape.mark31, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06500,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 28), (blockIndex 32), ByShape.mark28, ByShape.mark32, ByShape.template446, [
       (EN.Certificate.SharedKeys.v03009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5504
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5536


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 33), ByShape.mark28, ByShape.mark33, ByShape.template447, [
      (EN.Certificate.SharedKeys.v06542,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 28), (blockIndex 34), ByShape.mark28, ByShape.mark34, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06577,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 28), (blockIndex 35), ByShape.mark28, ByShape.mark35, ByShape.template446, [
       (EN.Certificate.SharedKeys.v02988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 36), ByShape.mark28, ByShape.mark36, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 28), (blockIndex 37), ByShape.mark28, ByShape.mark37, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 28), (blockIndex 38), ByShape.mark28, ByShape.mark38, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 28), (blockIndex 39), ByShape.mark28, ByShape.mark39, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07960,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 28), (blockIndex 40), ByShape.mark28, ByShape.mark40, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 28), (blockIndex 41), ByShape.mark28, ByShape.mark41, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 28), (blockIndex 42), ByShape.mark28, ByShape.mark42, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 28), (blockIndex 43), ByShape.mark28, ByShape.mark43, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 28), (blockIndex 44), ByShape.mark28, ByShape.mark44, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 28), (blockIndex 45), ByShape.mark28, ByShape.mark45, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 28), (blockIndex 46), ByShape.mark28, ByShape.mark46, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 28), (blockIndex 47), ByShape.mark28, ByShape.mark47, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 28), (blockIndex 48), ByShape.mark28, ByShape.mark48, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02832,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 49), ByShape.mark28, ByShape.mark49, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 28), (blockIndex 50), ByShape.mark28, ByShape.mark50, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02953,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 51), ByShape.mark28, ByShape.mark51, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 28), (blockIndex 52), ByShape.mark28, ByShape.mark52, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02937,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 53), ByShape.mark28, ByShape.mark53, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 28), (blockIndex 54), ByShape.mark28, ByShape.mark54, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 55), ByShape.mark28, ByShape.mark55, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06491,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 28), (blockIndex 56), ByShape.mark28, ByShape.mark56, ByShape.template449, [
       (EN.Certificate.SharedKeys.v03013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 57), ByShape.mark28, ByShape.mark57, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 28), (blockIndex 58), ByShape.mark28, ByShape.mark58, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 59), ByShape.mark28, ByShape.mark59, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06533,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 28), (blockIndex 60), ByShape.mark28, ByShape.mark60, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06568,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 28), (blockIndex 61), ByShape.mark28, ByShape.mark61, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07920,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 62), ByShape.mark28, ByShape.mark62, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 63), ByShape.mark28, ByShape.mark63, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 64), ByShape.mark28, ByShape.mark64, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07952,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5536
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5568


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 65), ByShape.mark28, ByShape.mark65, ByShape.template451, [
      (EN.Certificate.SharedKeys.v07959,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 28), (blockIndex 66), ByShape.mark28, ByShape.mark66, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07965,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 67), ByShape.mark28, ByShape.mark67, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07978,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 68), ByShape.mark28, ByShape.mark68, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 69), ByShape.mark28, ByShape.mark69, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 28), (blockIndex 70), ByShape.mark28, ByShape.mark70, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 28), (blockIndex 71), ByShape.mark28, ByShape.mark71, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 28), (blockIndex 72), ByShape.mark28, ByShape.mark72, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 28), (blockIndex 73), ByShape.mark28, ByShape.mark73, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10251,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 28), (blockIndex 74), ByShape.mark28, ByShape.mark74, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10245,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 28), (blockIndex 75), ByShape.mark28, ByShape.mark75, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 28), (blockIndex 76), ByShape.mark28, ByShape.mark76, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 28), (blockIndex 77), ByShape.mark28, ByShape.mark77, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 28), (blockIndex 78), ByShape.mark28, ByShape.mark78, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 28), (blockIndex 79), ByShape.mark28, ByShape.mark79, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 28), (blockIndex 80), ByShape.mark28, ByShape.mark80, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 28), (blockIndex 81), ByShape.mark28, ByShape.mark81, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 28), (blockIndex 82), ByShape.mark28, ByShape.mark82, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 28), (blockIndex 83), ByShape.mark28, ByShape.mark83, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 28), (blockIndex 84), ByShape.mark28, ByShape.mark84, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 28), (blockIndex 85), ByShape.mark28, ByShape.mark85, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 28), (blockIndex 86), ByShape.mark28, ByShape.mark86, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 28), (blockIndex 87), ByShape.mark28, ByShape.mark87, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 28), (blockIndex 88), ByShape.mark28, ByShape.mark88, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 28), (blockIndex 89), ByShape.mark28, ByShape.mark89, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 28), (blockIndex 90), ByShape.mark28, ByShape.mark90, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 28), (blockIndex 91), ByShape.mark28, ByShape.mark91, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 92), ByShape.mark28, ByShape.mark92, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 28), (blockIndex 93), ByShape.mark28, ByShape.mark93, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 94), ByShape.mark28, ByShape.mark94, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 28), (blockIndex 95), ByShape.mark28, ByShape.mark95, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02931,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 96), ByShape.mark28, ByShape.mark96, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5568
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5600


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 97), ByShape.mark28, ByShape.mark97, ByShape.template454, [
      (EN.Certificate.SharedKeys.v02965,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 98), ByShape.mark28, ByShape.mark98, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 28), (blockIndex 99), ByShape.mark28, ByShape.mark99, ByShape.template454, [
       (EN.Certificate.SharedKeys.v03007,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 100), ByShape.mark28, ByShape.mark100, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 28), (blockIndex 101), ByShape.mark28, ByShape.mark101, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 102), ByShape.mark28, ByShape.mark102, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 28), (blockIndex 103), ByShape.mark28, ByShape.mark103, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 28), (blockIndex 104), ByShape.mark28, ByShape.mark104, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 28), (blockIndex 105), ByShape.mark28, ByShape.mark105, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 28), (blockIndex 106), ByShape.mark28, ByShape.mark106, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 28), (blockIndex 107), ByShape.mark28, ByShape.mark107, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 28), (blockIndex 108), ByShape.mark28, ByShape.mark108, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 28), (blockIndex 109), ByShape.mark28, ByShape.mark109, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 28), (blockIndex 110), ByShape.mark28, ByShape.mark110, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 28), (blockIndex 111), ByShape.mark28, ByShape.mark111, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 28), (blockIndex 112), ByShape.mark28, ByShape.mark112, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 28), (blockIndex 113), ByShape.mark28, ByShape.mark113, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10459,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 28), (blockIndex 114), ByShape.mark28, ByShape.mark114, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 28), (blockIndex 115), ByShape.mark28, ByShape.mark115, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 28), (blockIndex 116), ByShape.mark28, ByShape.mark116, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10690,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 28), (blockIndex 117), ByShape.mark28, ByShape.mark117, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10515,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 28), (blockIndex 118), ByShape.mark28, ByShape.mark118, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 28), (blockIndex 119), ByShape.mark28, ByShape.mark119, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10564,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 28), (blockIndex 120), ByShape.mark28, ByShape.mark120, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 28), (blockIndex 121), ByShape.mark28, ByShape.mark121, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 28), (blockIndex 122), ByShape.mark28, ByShape.mark122, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 28), (blockIndex 123), ByShape.mark28, ByShape.mark123, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 28), (blockIndex 124), ByShape.mark28, ByShape.mark124, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 28), (blockIndex 125), ByShape.mark28, ByShape.mark125, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11399,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 28), (blockIndex 126), ByShape.mark28, ByShape.mark126, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 28), (blockIndex 127), ByShape.mark28, ByShape.mark127, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 28), (blockIndex 128), ByShape.mark28, ByShape.mark128, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5600
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5632


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 129), ByShape.mark28, ByShape.mark129, ByShape.template458, [
      (EN.Certificate.SharedKeys.v11406,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 28), (blockIndex 130), ByShape.mark28, ByShape.mark130, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 28), (blockIndex 131), ByShape.mark28, ByShape.mark131, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 28), (blockIndex 132), ByShape.mark28, ByShape.mark132, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 28), (blockIndex 133), ByShape.mark28, ByShape.mark133, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12662,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 28), (blockIndex 134), ByShape.mark28, ByShape.mark134, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 28), (blockIndex 135), ByShape.mark28, ByShape.mark135, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 28), (blockIndex 136), ByShape.mark28, ByShape.mark136, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12699,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 28), (blockIndex 137), ByShape.mark28, ByShape.mark137, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 28), (blockIndex 138), ByShape.mark28, ByShape.mark138, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 28), (blockIndex 139), ByShape.mark28, ByShape.mark139, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 28), (blockIndex 140), ByShape.mark28, ByShape.mark140, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 28), (blockIndex 141), ByShape.mark28, ByShape.mark141, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 28), (blockIndex 142), ByShape.mark28, ByShape.mark142, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13206,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 28), (blockIndex 143), ByShape.mark28, ByShape.mark143, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13251,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 28), (blockIndex 144), ByShape.mark28, ByShape.mark144, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 28), (blockIndex 145), ByShape.mark28, ByShape.mark145, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13251,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 28), (blockIndex 146), ByShape.mark28, ByShape.mark146, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 28), (blockIndex 147), ByShape.mark28, ByShape.mark147, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 28), (blockIndex 148), ByShape.mark28, ByShape.mark148, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 28), (blockIndex 149), ByShape.mark28, ByShape.mark149, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 28), (blockIndex 150), ByShape.mark28, ByShape.mark150, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 28), (blockIndex 151), ByShape.mark28, ByShape.mark151, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 152), ByShape.mark28, ByShape.mark152, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 153), ByShape.mark28, ByShape.mark153, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 154), ByShape.mark28, ByShape.mark154, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 155), ByShape.mark28, ByShape.mark155, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 28), (blockIndex 156), ByShape.mark28, ByShape.mark156, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 157), ByShape.mark28, ByShape.mark157, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 28), (blockIndex 158), ByShape.mark28, ByShape.mark158, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 159), ByShape.mark28, ByShape.mark159, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 160), ByShape.mark28, ByShape.mark160, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5632
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5664


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 161), ByShape.mark28, ByShape.mark161, ByShape.template462, [
      (EN.Certificate.SharedKeys.v14074,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 28), (blockIndex 162), ByShape.mark28, ByShape.mark162, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14127,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 28), (blockIndex 163), ByShape.mark28, ByShape.mark163, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 28), (blockIndex 164), ByShape.mark28, ByShape.mark164, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14213,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 28), (blockIndex 165), ByShape.mark28, ByShape.mark165, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14127,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 28), (blockIndex 166), ByShape.mark28, ByShape.mark166, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 28), (blockIndex 167), ByShape.mark28, ByShape.mark167, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 28), (blockIndex 168), ByShape.mark28, ByShape.mark168, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 28), (blockIndex 169), ByShape.mark28, ByShape.mark169, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14239,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 28), (blockIndex 170), ByShape.mark28, ByShape.mark170, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 28), (blockIndex 171), ByShape.mark28, ByShape.mark171, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14239,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 28), (blockIndex 172), ByShape.mark28, ByShape.mark172, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 28), (blockIndex 173), ByShape.mark28, ByShape.mark173, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 28), (blockIndex 174), ByShape.mark28, ByShape.mark174, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 175), ByShape.mark28, ByShape.mark175, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 28), (blockIndex 176), ByShape.mark28, ByShape.mark176, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02951,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 177), ByShape.mark28, ByShape.mark177, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 28), (blockIndex 178), ByShape.mark28, ByShape.mark178, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02932,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 179), ByShape.mark28, ByShape.mark179, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08659,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 28), (blockIndex 180), ByShape.mark28, ByShape.mark180, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02966,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 181), ByShape.mark28, ByShape.mark181, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 28), (blockIndex 182), ByShape.mark28, ByShape.mark182, ByShape.template463, [
       (EN.Certificate.SharedKeys.v03008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 183), ByShape.mark28, ByShape.mark183, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08666,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 28), (blockIndex 184), ByShape.mark28, ByShape.mark184, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02987,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 185), ByShape.mark28, ByShape.mark185, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 28), (blockIndex 186), ByShape.mark28, ByShape.mark186, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 28), (blockIndex 187), ByShape.mark28, ByShape.mark187, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 28), (blockIndex 188), ByShape.mark28, ByShape.mark188, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 28), (blockIndex 189), ByShape.mark28, ByShape.mark189, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 28), (blockIndex 190), ByShape.mark28, ByShape.mark190, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 28), (blockIndex 191), ByShape.mark28, ByShape.mark191, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 28), (blockIndex 192), ByShape.mark28, ByShape.mark192, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5664
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5696


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 193), ByShape.mark28, ByShape.mark193, ByShape.template465, [
      (EN.Certificate.SharedKeys.v10087,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 28), (blockIndex 194), ByShape.mark28, ByShape.mark194, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10108,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 28), (blockIndex 195), ByShape.mark28, ByShape.mark195, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10094,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 28), (blockIndex 196), ByShape.mark28, ByShape.mark196, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12654,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 28), (blockIndex 197), ByShape.mark28, ByShape.mark197, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 28), (blockIndex 198), ByShape.mark28, ByShape.mark198, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12682,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 28), (blockIndex 199), ByShape.mark28, ByShape.mark199, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12675,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 28), (blockIndex 200), ByShape.mark28, ByShape.mark200, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 28), (blockIndex 201), ByShape.mark28, ByShape.mark201, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 28), (blockIndex 202), ByShape.mark28, ByShape.mark202, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 28), (blockIndex 203), ByShape.mark28, ByShape.mark203, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 28), (blockIndex 204), ByShape.mark28, ByShape.mark204, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 28), (blockIndex 205), ByShape.mark28, ByShape.mark205, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 28), (blockIndex 206), ByShape.mark28, ByShape.mark206, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 28), (blockIndex 207), ByShape.mark28, ByShape.mark207, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13250,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 28), (blockIndex 208), ByShape.mark28, ByShape.mark208, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 28), (blockIndex 209), ByShape.mark28, ByShape.mark209, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13243,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 28), (blockIndex 210), ByShape.mark28, ByShape.mark210, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 28), (blockIndex 211), ByShape.mark28, ByShape.mark211, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 28), (blockIndex 212), ByShape.mark28, ByShape.mark212, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 28), (blockIndex 213), ByShape.mark28, ByShape.mark213, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 28), (blockIndex 214), ByShape.mark28, ByShape.mark214, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 28), (blockIndex 215), ByShape.mark28, ByShape.mark215, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 28), (blockIndex 216), ByShape.mark28, ByShape.mark216, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 28), (blockIndex 217), ByShape.mark28, ByShape.mark217, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 28), (blockIndex 218), ByShape.mark28, ByShape.mark218, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 28), (blockIndex 219), ByShape.mark28, ByShape.mark219, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10498,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 28), (blockIndex 220), ByShape.mark28, ByShape.mark220, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 28), (blockIndex 221), ByShape.mark28, ByShape.mark221, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 28), (blockIndex 222), ByShape.mark28, ByShape.mark222, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10547,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 28), (blockIndex 223), ByShape.mark28, ByShape.mark223, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 28), (blockIndex 224), ByShape.mark28, ByShape.mark224, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5696
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5728


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 225), ByShape.mark28, ByShape.mark225, ByShape.template469, [
      (EN.Certificate.SharedKeys.v11264,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 28), (blockIndex 226), ByShape.mark28, ByShape.mark226, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 28), (blockIndex 227), ByShape.mark28, ByShape.mark227, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 28), (blockIndex 228), ByShape.mark28, ByShape.mark228, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 28), (blockIndex 229), ByShape.mark28, ByShape.mark229, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 28), (blockIndex 230), ByShape.mark28, ByShape.mark230, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 28), (blockIndex 231), ByShape.mark28, ByShape.mark231, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 28), (blockIndex 232), ByShape.mark28, ByShape.mark232, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 28), (blockIndex 233), ByShape.mark28, ByShape.mark233, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 28), (blockIndex 234), ByShape.mark28, ByShape.mark234, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13672,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 28), (blockIndex 235), ByShape.mark28, ByShape.mark235, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 28), (blockIndex 236), ByShape.mark28, ByShape.mark236, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 28), (blockIndex 237), ByShape.mark28, ByShape.mark237, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 28), (blockIndex 238), ByShape.mark28, ByShape.mark238, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 28), (blockIndex 239), ByShape.mark28, ByShape.mark239, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 28), (blockIndex 240), ByShape.mark28, ByShape.mark240, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 28), (blockIndex 241), ByShape.mark28, ByShape.mark241, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 28), (blockIndex 242), ByShape.mark28, ByShape.mark242, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 28), (blockIndex 243), ByShape.mark28, ByShape.mark243, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 28), (blockIndex 244), ByShape.mark28, ByShape.mark244, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 28), (blockIndex 245), ByShape.mark28, ByShape.mark245, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 28), (blockIndex 246), ByShape.mark28, ByShape.mark246, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 28), (blockIndex 247), ByShape.mark28, ByShape.mark247, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 28), (blockIndex 248), ByShape.mark28, ByShape.mark248, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14118,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 28), (blockIndex 249), ByShape.mark28, ByShape.mark249, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 28), (blockIndex 250), ByShape.mark28, ByShape.mark250, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14206,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 28), (blockIndex 251), ByShape.mark28, ByShape.mark251, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 28), (blockIndex 252), ByShape.mark28, ByShape.mark252, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 28), (blockIndex 253), ByShape.mark28, ByShape.mark253, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 28), (blockIndex 254), ByShape.mark28, ByShape.mark254, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 28), (blockIndex 255), ByShape.mark28, ByShape.mark255, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13507,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 28), (blockIndex 256), ByShape.mark28, ByShape.mark256, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13500,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5728
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5760


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 257), ByShape.mark28, ByShape.mark257, ByShape.template472, [
      (EN.Certificate.SharedKeys.v13481,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 28), (blockIndex 258), ByShape.mark28, ByShape.mark258, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13460,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 28), (blockIndex 259), ByShape.mark28, ByShape.mark259, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13514,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 28), (blockIndex 260), ByShape.mark28, ByShape.mark260, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13467,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 28), (blockIndex 261), ByShape.mark28, ByShape.mark261, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13486,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 28), (blockIndex 262), ByShape.mark28, ByShape.mark262, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13493,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 28), (blockIndex 263), ByShape.mark28, ByShape.mark263, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13474,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 28), (blockIndex 264), ByShape.mark28, ByShape.mark264, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 28), (blockIndex 265), ByShape.mark28, ByShape.mark265, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 28), (blockIndex 266), ByShape.mark28, ByShape.mark266, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 28), (blockIndex 267), ByShape.mark28, ByShape.mark267, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 28), (blockIndex 268), ByShape.mark28, ByShape.mark268, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 28), (blockIndex 269), ByShape.mark28, ByShape.mark269, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 28), (blockIndex 270), ByShape.mark28, ByShape.mark270, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 28), (blockIndex 271), ByShape.mark28, ByShape.mark271, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 28), (blockIndex 272), ByShape.mark28, ByShape.mark272, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 28), (blockIndex 273), ByShape.mark28, ByShape.mark273, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 28), (blockIndex 274), ByShape.mark28, ByShape.mark274, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 28), (blockIndex 275), ByShape.mark28, ByShape.mark275, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 28), (blockIndex 276), ByShape.mark28, ByShape.mark276, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 28), (blockIndex 277), ByShape.mark28, ByShape.mark277, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 28), (blockIndex 278), ByShape.mark28, ByShape.mark278, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 28), (blockIndex 279), ByShape.mark28, ByShape.mark279, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 28), (blockIndex 280), ByShape.mark28, ByShape.mark280, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 28), (blockIndex 281), ByShape.mark28, ByShape.mark281, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 28), (blockIndex 282), ByShape.mark28, ByShape.mark282, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 28), (blockIndex 283), ByShape.mark28, ByShape.mark283, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 28), (blockIndex 284), ByShape.mark28, ByShape.mark284, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14911,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 28), (blockIndex 285), ByShape.mark28, ByShape.mark285, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 28), (blockIndex 286), ByShape.mark28, ByShape.mark286, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 28), (blockIndex 287), ByShape.mark28, ByShape.mark287, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 28), (blockIndex 288), ByShape.mark28, ByShape.mark288, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5760
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5792


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 289), ByShape.mark28, ByShape.mark289, ByShape.template475, [
      (EN.Certificate.SharedKeys.v15031,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 28), (blockIndex 290), ByShape.mark28, ByShape.mark290, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 28), (blockIndex 291), ByShape.mark28, ByShape.mark291, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 28), (blockIndex 292), ByShape.mark28, ByShape.mark292, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 28), (blockIndex 293), ByShape.mark28, ByShape.mark293, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 28), (blockIndex 294), ByShape.mark28, ByShape.mark294, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 28), (blockIndex 295), ByShape.mark28, ByShape.mark295, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 28), (blockIndex 296), ByShape.mark28, ByShape.mark296, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14690,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 28), (blockIndex 297), ByShape.mark28, ByShape.mark297, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 28), (blockIndex 298), ByShape.mark28, ByShape.mark298, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 28), (blockIndex 299), ByShape.mark28, ByShape.mark299, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 28), (blockIndex 300), ByShape.mark28, ByShape.mark300, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 28), (blockIndex 301), ByShape.mark28, ByShape.mark301, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 28), (blockIndex 302), ByShape.mark28, ByShape.mark302, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 28), (blockIndex 303), ByShape.mark28, ByShape.mark303, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 28), (blockIndex 304), ByShape.mark28, ByShape.mark304, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 28), (blockIndex 305), ByShape.mark28, ByShape.mark305, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 28), (blockIndex 306), ByShape.mark28, ByShape.mark306, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 28), (blockIndex 307), ByShape.mark28, ByShape.mark307, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 28), (blockIndex 308), ByShape.mark28, ByShape.mark308, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14957,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 28), (blockIndex 309), ByShape.mark28, ByShape.mark309, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 28), (blockIndex 310), ByShape.mark28, ByShape.mark310, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 28), (blockIndex 311), ByShape.mark28, ByShape.mark311, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 28), (blockIndex 312), ByShape.mark28, ByShape.mark312, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 28), (blockIndex 313), ByShape.mark28, ByShape.mark313, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14976,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 28), (blockIndex 314), ByShape.mark28, ByShape.mark314, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 28), (blockIndex 315), ByShape.mark28, ByShape.mark315, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 28), (blockIndex 316), ByShape.mark28, ByShape.mark316, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 28), (blockIndex 317), ByShape.mark28, ByShape.mark317, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15141,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 28), (blockIndex 318), ByShape.mark28, ByShape.mark318, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15206,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 28), (blockIndex 319), ByShape.mark28, ByShape.mark319, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 28), (blockIndex 320), ByShape.mark28, ByShape.mark320, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5792
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5824


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 321), ByShape.mark28, ByShape.mark321, ByShape.template478, [
      (EN.Certificate.SharedKeys.v15236,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 28), (blockIndex 322), ByShape.mark28, ByShape.mark322, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 28), (blockIndex 323), ByShape.mark28, ByShape.mark323, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 28), (blockIndex 324), ByShape.mark28, ByShape.mark324, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 28), (blockIndex 325), ByShape.mark28, ByShape.mark325, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 28), (blockIndex 326), ByShape.mark28, ByShape.mark326, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15212,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 28), (blockIndex 327), ByShape.mark28, ByShape.mark327, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 28), (blockIndex 328), ByShape.mark28, ByShape.mark328, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 28), (blockIndex 329), ByShape.mark28, ByShape.mark329, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 28), (blockIndex 330), ByShape.mark28, ByShape.mark330, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 28), (blockIndex 331), ByShape.mark28, ByShape.mark331, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 28), (blockIndex 332), ByShape.mark28, ByShape.mark332, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 28), (blockIndex 333), ByShape.mark28, ByShape.mark333, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15398,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 28), (blockIndex 334), ByShape.mark28, ByShape.mark334, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 28), (blockIndex 335), ByShape.mark28, ByShape.mark335, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15391,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 28), (blockIndex 336), ByShape.mark28, ByShape.mark336, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 28), (blockIndex 337), ByShape.mark28, ByShape.mark337, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 28), (blockIndex 338), ByShape.mark28, ByShape.mark338, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 29), (blockIndex 29), ByShape.mark29, ByShape.mark29, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 29), (blockIndex 30), ByShape.mark29, ByShape.mark30, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06500,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 31), ByShape.mark29, ByShape.mark31, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25214,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 29), (blockIndex 32), ByShape.mark29, ByShape.mark32, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06542,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 33), ByShape.mark29, ByShape.mark33, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 29), (blockIndex 34), ByShape.mark29, ByShape.mark34, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove80),
       (EN.Certificate.SharedKeys.v25207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 29), (blockIndex 35), ByShape.mark29, ByShape.mark35, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 36), ByShape.mark29, ByShape.mark36, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 29), (blockIndex 37), ByShape.mark29, ByShape.mark37, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 29), (blockIndex 38), ByShape.mark29, ByShape.mark38, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 29), (blockIndex 39), ByShape.mark29, ByShape.mark39, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 29), (blockIndex 40), ByShape.mark29, ByShape.mark40, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 29), (blockIndex 41), ByShape.mark29, ByShape.mark41, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 29), (blockIndex 42), ByShape.mark29, ByShape.mark42, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5824
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5856


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 43), ByShape.mark29, ByShape.mark43, ByShape.template482, [
      (EN.Certificate.SharedKeys.v17372,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
      (EN.Certificate.SharedKeys.v25423,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 29), (blockIndex 44), ByShape.mark29, ByShape.mark44, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove82),
       (EN.Certificate.SharedKeys.v25405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 29), (blockIndex 45), ByShape.mark29, ByShape.mark45, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 29), (blockIndex 46), ByShape.mark29, ByShape.mark46, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 47), ByShape.mark29, ByShape.mark47, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 29), (blockIndex 48), ByShape.mark29, ByShape.mark48, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 49), ByShape.mark29, ByShape.mark49, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 29), (blockIndex 50), ByShape.mark29, ByShape.mark50, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 51), ByShape.mark29, ByShape.mark51, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18430,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 29), (blockIndex 52), ByShape.mark29, ByShape.mark52, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 53), ByShape.mark29, ByShape.mark53, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 29), (blockIndex 54), ByShape.mark29, ByShape.mark54, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06498,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 55), ByShape.mark29, ByShape.mark55, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 29), (blockIndex 56), ByShape.mark29, ByShape.mark56, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06540,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 57), ByShape.mark29, ByShape.mark57, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 29), (blockIndex 58), ByShape.mark29, ByShape.mark58, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 59), ByShape.mark29, ByShape.mark59, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 29), (blockIndex 60), ByShape.mark29, ByShape.mark60, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18427,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 29), (blockIndex 61), ByShape.mark29, ByShape.mark61, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 29), (blockIndex 62), ByShape.mark29, ByShape.mark62, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19494,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 29), (blockIndex 63), ByShape.mark29, ByShape.mark63, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19498,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 29), (blockIndex 64), ByShape.mark29, ByShape.mark64, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19501,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 29), (blockIndex 65), ByShape.mark29, ByShape.mark65, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19498,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 29), (blockIndex 66), ByShape.mark29, ByShape.mark66, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 29), (blockIndex 67), ByShape.mark29, ByShape.mark67, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19485,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 29), (blockIndex 68), ByShape.mark29, ByShape.mark68, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19502,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27911,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 29), (blockIndex 69), ByShape.mark29, ByShape.mark69, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19502,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 29), (blockIndex 70), ByShape.mark29, ByShape.mark70, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 29), (blockIndex 71), ByShape.mark29, ByShape.mark71, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 29), (blockIndex 72), ByShape.mark29, ByShape.mark72, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 29), (blockIndex 73), ByShape.mark29, ByShape.mark73, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 29), (blockIndex 74), ByShape.mark29, ByShape.mark74, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5856
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5888


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 75), ByShape.mark29, ByShape.mark75, ByShape.template486, [
      (EN.Certificate.SharedKeys.v18695,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
      (EN.Certificate.SharedKeys.v28408,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 29), (blockIndex 76), ByShape.mark29, ByShape.mark76, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 29), (blockIndex 77), ByShape.mark29, ByShape.mark77, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28426,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 29), (blockIndex 78), ByShape.mark29, ByShape.mark78, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 29), (blockIndex 79), ByShape.mark29, ByShape.mark79, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 29), (blockIndex 80), ByShape.mark29, ByShape.mark80, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 29), (blockIndex 81), ByShape.mark29, ByShape.mark81, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19717,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 29), (blockIndex 82), ByShape.mark29, ByShape.mark82, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 29), (blockIndex 83), ByShape.mark29, ByShape.mark83, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 29), (blockIndex 84), ByShape.mark29, ByShape.mark84, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 29), (blockIndex 85), ByShape.mark29, ByShape.mark85, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 29), (blockIndex 86), ByShape.mark29, ByShape.mark86, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 29), (blockIndex 87), ByShape.mark29, ByShape.mark87, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 29), (blockIndex 88), ByShape.mark29, ByShape.mark88, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 29), (blockIndex 89), ByShape.mark29, ByShape.mark89, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06448,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 90), ByShape.mark29, ByShape.mark90, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18520,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 29), (blockIndex 91), ByShape.mark29, ByShape.mark91, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 92), ByShape.mark29, ByShape.mark92, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28519,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 29), (blockIndex 93), ByShape.mark29, ByShape.mark93, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 94), ByShape.mark29, ByShape.mark94, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18546,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28514,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 29), (blockIndex 95), ByShape.mark29, ByShape.mark95, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 96), ByShape.mark29, ByShape.mark96, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18556,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28523,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 29), (blockIndex 97), ByShape.mark29, ByShape.mark97, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06497,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 98), ByShape.mark29, ByShape.mark98, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18528,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28493,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 29), (blockIndex 99), ByShape.mark29, ByShape.mark99, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06539,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 100), ByShape.mark29, ByShape.mark100, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18535,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28508,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 29), (blockIndex 101), ByShape.mark29, ByShape.mark101, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 102), ByShape.mark29, ByShape.mark102, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18550,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28526,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 29), (blockIndex 103), ByShape.mark29, ByShape.mark103, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18553,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28524,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 29), (blockIndex 104), ByShape.mark29, ByShape.mark104, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19557,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29144,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 29), (blockIndex 105), ByShape.mark29, ByShape.mark105, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 29), (blockIndex 106), ByShape.mark29, ByShape.mark106, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5888
end
end
end

/- ENReplay.Batches.ProofsBlock345.B0114 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5920


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 107), ByShape.mark29, ByShape.mark107, ByShape.template490, [
      (EN.Certificate.SharedKeys.v19599,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
      (EN.Certificate.SharedKeys.v29193,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 29), (blockIndex 108), ByShape.mark29, ByShape.mark108, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 29), (blockIndex 109), ByShape.mark29, ByShape.mark109, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19566,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 29), (blockIndex 110), ByShape.mark29, ByShape.mark110, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 29), (blockIndex 111), ByShape.mark29, ByShape.mark111, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 29), (blockIndex 112), ByShape.mark29, ByShape.mark112, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 29), (blockIndex 113), ByShape.mark29, ByShape.mark113, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 29), (blockIndex 114), ByShape.mark29, ByShape.mark114, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 29), (blockIndex 115), ByShape.mark29, ByShape.mark115, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 29), (blockIndex 116), ByShape.mark29, ByShape.mark116, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 29), (blockIndex 117), ByShape.mark29, ByShape.mark117, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 29), (blockIndex 118), ByShape.mark29, ByShape.mark118, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 29), (blockIndex 119), ByShape.mark29, ByShape.mark119, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 29), (blockIndex 120), ByShape.mark29, ByShape.mark120, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 29), (blockIndex 121), ByShape.mark29, ByShape.mark121, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 29), (blockIndex 122), ByShape.mark29, ByShape.mark122, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 29), (blockIndex 123), ByShape.mark29, ByShape.mark123, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 29), (blockIndex 124), ByShape.mark29, ByShape.mark124, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 29), (blockIndex 125), ByShape.mark29, ByShape.mark125, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 29), (blockIndex 126), ByShape.mark29, ByShape.mark126, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v29322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 29), (blockIndex 127), ByShape.mark29, ByShape.mark127, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 29), (blockIndex 128), ByShape.mark29, ByShape.mark128, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 29), (blockIndex 129), ByShape.mark29, ByShape.mark129, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v29288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 29), (blockIndex 130), ByShape.mark29, ByShape.mark130, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 29), (blockIndex 131), ByShape.mark29, ByShape.mark131, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v29338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 29), (blockIndex 132), ByShape.mark29, ByShape.mark132, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 29), (blockIndex 133), ByShape.mark29, ByShape.mark133, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 29), (blockIndex 134), ByShape.mark29, ByShape.mark134, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 29), (blockIndex 135), ByShape.mark29, ByShape.mark135, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31458,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 29), (blockIndex 136), ByShape.mark29, ByShape.mark136, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 29), (blockIndex 137), ByShape.mark29, ByShape.mark137, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31440,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 29), (blockIndex 138), ByShape.mark29, ByShape.mark138, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31462,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5920
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5952


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 139), ByShape.mark29, ByShape.mark139, ByShape.template493, [
      (EN.Certificate.SharedKeys.v22801,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
      (EN.Certificate.SharedKeys.v31459,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 29), (blockIndex 140), ByShape.mark29, ByShape.mark140, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31460,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 29), (blockIndex 141), ByShape.mark29, ByShape.mark141, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 29), (blockIndex 142), ByShape.mark29, ByShape.mark142, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 29), (blockIndex 143), ByShape.mark29, ByShape.mark143, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 29), (blockIndex 144), ByShape.mark29, ByShape.mark144, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31832,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 29), (blockIndex 145), ByShape.mark29, ByShape.mark145, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v31814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 29), (blockIndex 146), ByShape.mark29, ByShape.mark146, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 29), (blockIndex 147), ByShape.mark29, ByShape.mark147, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 29), (blockIndex 148), ByShape.mark29, ByShape.mark148, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 29), (blockIndex 149), ByShape.mark29, ByShape.mark149, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v31833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 29), (blockIndex 150), ByShape.mark29, ByShape.mark150, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 29), (blockIndex 151), ByShape.mark29, ByShape.mark151, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31480,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 29), (blockIndex 152), ByShape.mark29, ByShape.mark152, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31502,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 29), (blockIndex 153), ByShape.mark29, ByShape.mark153, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31508,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 29), (blockIndex 154), ByShape.mark29, ByShape.mark154, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31512,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 29), (blockIndex 155), ByShape.mark29, ByShape.mark155, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31489,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 29), (blockIndex 156), ByShape.mark29, ByShape.mark156, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31498,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 29), (blockIndex 157), ByShape.mark29, ByShape.mark157, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 29), (blockIndex 158), ByShape.mark29, ByShape.mark158, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31514,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 29), (blockIndex 159), ByShape.mark29, ByShape.mark159, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31505,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 29), (blockIndex 160), ByShape.mark29, ByShape.mark160, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31510,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 29), (blockIndex 161), ByShape.mark29, ByShape.mark161, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 29), (blockIndex 162), ByShape.mark29, ByShape.mark162, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 29), (blockIndex 163), ByShape.mark29, ByShape.mark163, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 29), (blockIndex 164), ByShape.mark29, ByShape.mark164, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 29), (blockIndex 165), ByShape.mark29, ByShape.mark165, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v31880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 29), (blockIndex 166), ByShape.mark29, ByShape.mark166, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 29), (blockIndex 167), ByShape.mark29, ByShape.mark167, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 29), (blockIndex 168), ByShape.mark29, ByShape.mark168, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v31858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 29), (blockIndex 169), ByShape.mark29, ByShape.mark169, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23416,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 29), (blockIndex 170), ByShape.mark29, ByShape.mark170, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5952
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives5984


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 171), ByShape.mark29, ByShape.mark171, ByShape.template496, [
      (EN.Certificate.SharedKeys.v23416,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove188),
      (EN.Certificate.SharedKeys.v31892,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 29), (blockIndex 172), ByShape.mark29, ByShape.mark172, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 173), ByShape.mark29, ByShape.mark173, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 29), (blockIndex 174), ByShape.mark29, ByShape.mark174, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 175), ByShape.mark29, ByShape.mark175, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 29), (blockIndex 176), ByShape.mark29, ByShape.mark176, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 177), ByShape.mark29, ByShape.mark177, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32260,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 29), (blockIndex 178), ByShape.mark29, ByShape.mark178, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 179), ByShape.mark29, ByShape.mark179, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 29), (blockIndex 180), ByShape.mark29, ByShape.mark180, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06496,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 181), ByShape.mark29, ByShape.mark181, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32227,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 29), (blockIndex 182), ByShape.mark29, ByShape.mark182, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06538,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 183), ByShape.mark29, ByShape.mark183, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 29), (blockIndex 184), ByShape.mark29, ByShape.mark184, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 29), (blockIndex 185), ByShape.mark29, ByShape.mark185, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 29), (blockIndex 186), ByShape.mark29, ByShape.mark186, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32248,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 29), (blockIndex 187), ByShape.mark29, ByShape.mark187, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24240,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32717,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 29), (blockIndex 188), ByShape.mark29, ByShape.mark188, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 29), (blockIndex 189), ByShape.mark29, ByShape.mark189, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 29), (blockIndex 190), ByShape.mark29, ByShape.mark190, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 29), (blockIndex 191), ByShape.mark29, ByShape.mark191, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 29), (blockIndex 192), ByShape.mark29, ByShape.mark192, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24247,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 29), (blockIndex 193), ByShape.mark29, ByShape.mark193, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 29), (blockIndex 194), ByShape.mark29, ByShape.mark194, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 29), (blockIndex 195), ByShape.mark29, ByShape.mark195, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24260,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 29), (blockIndex 196), ByShape.mark29, ByShape.mark196, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 29), (blockIndex 197), ByShape.mark29, ByShape.mark197, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 29), (blockIndex 198), ByShape.mark29, ByShape.mark198, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 29), (blockIndex 199), ByShape.mark29, ByShape.mark199, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 29), (blockIndex 200), ByShape.mark29, ByShape.mark200, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 29), (blockIndex 201), ByShape.mark29, ByShape.mark201, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 29), (blockIndex 202), ByShape.mark29, ByShape.mark202, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives5984
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6016


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 203), ByShape.mark29, ByShape.mark203, ByShape.template500, [
      (EN.Certificate.SharedKeys.v22315,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
      (EN.Certificate.SharedKeys.v32329,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 29), (blockIndex 204), ByShape.mark29, ByShape.mark204, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 29), (blockIndex 205), ByShape.mark29, ByShape.mark205, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 29), (blockIndex 206), ByShape.mark29, ByShape.mark206, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24397,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 29), (blockIndex 207), ByShape.mark29, ByShape.mark207, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 29), (blockIndex 208), ByShape.mark29, ByShape.mark208, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 29), (blockIndex 209), ByShape.mark29, ByShape.mark209, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 29), (blockIndex 210), ByShape.mark29, ByShape.mark210, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 29), (blockIndex 211), ByShape.mark29, ByShape.mark211, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 29), (blockIndex 212), ByShape.mark29, ByShape.mark212, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v32784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 29), (blockIndex 213), ByShape.mark29, ByShape.mark213, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 29), (blockIndex 214), ByShape.mark29, ByShape.mark214, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 29), (blockIndex 215), ByShape.mark29, ByShape.mark215, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 29), (blockIndex 216), ByShape.mark29, ByShape.mark216, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 29), (blockIndex 217), ByShape.mark29, ByShape.mark217, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 29), (blockIndex 218), ByShape.mark29, ByShape.mark218, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25832,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 29), (blockIndex 219), ByShape.mark29, ByShape.mark219, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 29), (blockIndex 220), ByShape.mark29, ByShape.mark220, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 29), (blockIndex 221), ByShape.mark29, ByShape.mark221, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 29), (blockIndex 222), ByShape.mark29, ByShape.mark222, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25825,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 29), (blockIndex 223), ByShape.mark29, ByShape.mark223, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33210,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 29), (blockIndex 224), ByShape.mark29, ByShape.mark224, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 29), (blockIndex 225), ByShape.mark29, ByShape.mark225, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 29), (blockIndex 226), ByShape.mark29, ByShape.mark226, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 29), (blockIndex 227), ByShape.mark29, ByShape.mark227, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 29), (blockIndex 228), ByShape.mark29, ByShape.mark228, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 29), (blockIndex 229), ByShape.mark29, ByShape.mark229, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 29), (blockIndex 230), ByShape.mark29, ByShape.mark230, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26677,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 29), (blockIndex 231), ByShape.mark29, ByShape.mark231, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 29), (blockIndex 232), ByShape.mark29, ByShape.mark232, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 29), (blockIndex 233), ByShape.mark29, ByShape.mark233, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 29), (blockIndex 234), ByShape.mark29, ByShape.mark234, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33248,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6016
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6048


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 235), ByShape.mark29, ByShape.mark235, ByShape.template504, [
      (EN.Certificate.SharedKeys.v25946,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
      (EN.Certificate.SharedKeys.v33297,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 29), (blockIndex 236), ByShape.mark29, ByShape.mark236, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 29), (blockIndex 237), ByShape.mark29, ByShape.mark237, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25949,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 29), (blockIndex 238), ByShape.mark29, ByShape.mark238, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 29), (blockIndex 239), ByShape.mark29, ByShape.mark239, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25937,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 29), (blockIndex 240), ByShape.mark29, ByShape.mark240, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25935,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 29), (blockIndex 241), ByShape.mark29, ByShape.mark241, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25952,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 29), (blockIndex 242), ByShape.mark29, ByShape.mark242, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25951,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 29), (blockIndex 243), ByShape.mark29, ByShape.mark243, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25953,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 29), (blockIndex 244), ByShape.mark29, ByShape.mark244, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26912,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 29), (blockIndex 245), ByShape.mark29, ByShape.mark245, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26957,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 29), (blockIndex 246), ByShape.mark29, ByShape.mark246, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 29), (blockIndex 247), ByShape.mark29, ByShape.mark247, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 29), (blockIndex 248), ByShape.mark29, ByShape.mark248, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26963,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 29), (blockIndex 249), ByShape.mark29, ByShape.mark249, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 29), (blockIndex 250), ByShape.mark29, ByShape.mark250, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26942,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 29), (blockIndex 251), ByShape.mark29, ByShape.mark251, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26933,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 29), (blockIndex 252), ByShape.mark29, ByShape.mark252, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 29), (blockIndex 253), ByShape.mark29, ByShape.mark253, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 29), (blockIndex 254), ByShape.mark29, ByShape.mark254, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 29), (blockIndex 255), ByShape.mark29, ByShape.mark255, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 29), (blockIndex 256), ByShape.mark29, ByShape.mark256, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 29), (blockIndex 257), ByShape.mark29, ByShape.mark257, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 29), (blockIndex 258), ByShape.mark29, ByShape.mark258, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26210,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 29), (blockIndex 259), ByShape.mark29, ByShape.mark259, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 29), (blockIndex 260), ByShape.mark29, ByShape.mark260, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 29), (blockIndex 261), ByShape.mark29, ByShape.mark261, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33438,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 29), (blockIndex 262), ByShape.mark29, ByShape.mark262, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 29), (blockIndex 263), ByShape.mark29, ByShape.mark263, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26212,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 29), (blockIndex 264), ByShape.mark29, ByShape.mark264, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33942,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 29), (blockIndex 265), ByShape.mark29, ByShape.mark265, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 29), (blockIndex 266), ByShape.mark29, ByShape.mark266, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6048
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6080


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 267), ByShape.mark29, ByShape.mark267, ByShape.template507, [
      (EN.Certificate.SharedKeys.v27043,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
      (EN.Certificate.SharedKeys.v33972,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 29), (blockIndex 268), ByShape.mark29, ByShape.mark268, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33942,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 29), (blockIndex 269), ByShape.mark29, ByShape.mark269, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33952,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 29), (blockIndex 270), ByShape.mark29, ByShape.mark270, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33960,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 29), (blockIndex 271), ByShape.mark29, ByShape.mark271, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33973,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 29), (blockIndex 272), ByShape.mark29, ByShape.mark272, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33952,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 29), (blockIndex 273), ByShape.mark29, ByShape.mark273, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33960,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 29), (blockIndex 274), ByShape.mark29, ByShape.mark274, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33461,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 29), (blockIndex 275), ByShape.mark29, ByShape.mark275, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33513,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 29), (blockIndex 276), ByShape.mark29, ByShape.mark276, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33510,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 29), (blockIndex 277), ByShape.mark29, ByShape.mark277, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33515,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 29), (blockIndex 278), ByShape.mark29, ByShape.mark278, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33471,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 29), (blockIndex 279), ByShape.mark29, ByShape.mark279, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33480,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 29), (blockIndex 280), ByShape.mark29, ByShape.mark280, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 29), (blockIndex 281), ByShape.mark29, ByShape.mark281, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33516,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 29), (blockIndex 282), ByShape.mark29, ByShape.mark282, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33495,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 29), (blockIndex 283), ByShape.mark29, ByShape.mark283, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33501,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 29), (blockIndex 284), ByShape.mark29, ByShape.mark284, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27126,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 29), (blockIndex 285), ByShape.mark29, ByShape.mark285, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 29), (blockIndex 286), ByShape.mark29, ByShape.mark286, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 29), (blockIndex 287), ByShape.mark29, ByShape.mark287, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 29), (blockIndex 288), ByShape.mark29, ByShape.mark288, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 29), (blockIndex 289), ByShape.mark29, ByShape.mark289, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 29), (blockIndex 290), ByShape.mark29, ByShape.mark290, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 29), (blockIndex 291), ByShape.mark29, ByShape.mark291, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27137,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 29), (blockIndex 292), ByShape.mark29, ByShape.mark292, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 29), (blockIndex 293), ByShape.mark29, ByShape.mark293, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 29), (blockIndex 294), ByShape.mark29, ByShape.mark294, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 29), (blockIndex 295), ByShape.mark29, ByShape.mark295, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30525,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 29), (blockIndex 296), ByShape.mark29, ByShape.mark296, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30559,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 29), (blockIndex 297), ByShape.mark29, ByShape.mark297, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30565,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 29), (blockIndex 298), ByShape.mark29, ByShape.mark298, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30570,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6080
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6112


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 299), ByShape.mark29, ByShape.mark299, ByShape.template510, [
      (EN.Certificate.SharedKeys.v30535,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
      (EN.Certificate.SharedKeys.v34081,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 29), (blockIndex 300), ByShape.mark29, ByShape.mark300, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30544,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 29), (blockIndex 301), ByShape.mark29, ByShape.mark301, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34102,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 29), (blockIndex 302), ByShape.mark29, ByShape.mark302, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 29), (blockIndex 303), ByShape.mark29, ByShape.mark303, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 29), (blockIndex 304), ByShape.mark29, ByShape.mark304, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 29), (blockIndex 305), ByShape.mark29, ByShape.mark305, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 29), (blockIndex 306), ByShape.mark29, ByShape.mark306, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 29), (blockIndex 307), ByShape.mark29, ByShape.mark307, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 29), (blockIndex 308), ByShape.mark29, ByShape.mark308, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 29), (blockIndex 309), ByShape.mark29, ByShape.mark309, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34206,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 29), (blockIndex 310), ByShape.mark29, ByShape.mark310, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 29), (blockIndex 311), ByShape.mark29, ByShape.mark311, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 29), (blockIndex 312), ByShape.mark29, ByShape.mark312, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 29), (blockIndex 313), ByShape.mark29, ByShape.mark313, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 29), (blockIndex 314), ByShape.mark29, ByShape.mark314, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 29), (blockIndex 315), ByShape.mark29, ByShape.mark315, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34239,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 29), (blockIndex 316), ByShape.mark29, ByShape.mark316, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 29), (blockIndex 317), ByShape.mark29, ByShape.mark317, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 29), (blockIndex 318), ByShape.mark29, ByShape.mark318, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 29), (blockIndex 319), ByShape.mark29, ByShape.mark319, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 29), (blockIndex 320), ByShape.mark29, ByShape.mark320, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 29), (blockIndex 321), ByShape.mark29, ByShape.mark321, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 29), (blockIndex 322), ByShape.mark29, ByShape.mark322, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 29), (blockIndex 323), ByShape.mark29, ByShape.mark323, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 29), (blockIndex 324), ByShape.mark29, ByShape.mark324, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34127,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 29), (blockIndex 325), ByShape.mark29, ByShape.mark325, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34138,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 29), (blockIndex 326), ByShape.mark29, ByShape.mark326, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 29), (blockIndex 327), ByShape.mark29, ByShape.mark327, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31103,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 29), (blockIndex 328), ByShape.mark29, ByShape.mark328, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31136,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 29), (blockIndex 329), ByShape.mark29, ByShape.mark329, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 29), (blockIndex 330), ByShape.mark29, ByShape.mark330, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6112
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6144


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 331), ByShape.mark29, ByShape.mark331, ByShape.template513, [
      (EN.Certificate.SharedKeys.v31132,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
      (EN.Certificate.SharedKeys.v34311,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 29), (blockIndex 332), ByShape.mark29, ByShape.mark332, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 29), (blockIndex 333), ByShape.mark29, ByShape.mark333, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 29), (blockIndex 334), ByShape.mark29, ByShape.mark334, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 29), (blockIndex 335), ByShape.mark29, ByShape.mark335, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 29), (blockIndex 336), ByShape.mark29, ByShape.mark336, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31139,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 29), (blockIndex 337), ByShape.mark29, ByShape.mark337, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31144,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 29), (blockIndex 338), ByShape.mark29, ByShape.mark338, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 30), (blockIndex 30), ByShape.mark30, ByShape.mark30, ByShape.template446, [
       (EN.Certificate.SharedKeys.v03028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 30), (blockIndex 31), ByShape.mark30, ByShape.mark31, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06465,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 30), (blockIndex 32), ByShape.mark30, ByShape.mark32, ByShape.template446, [
       (EN.Certificate.SharedKeys.v03048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 33), ByShape.mark30, ByShape.mark33, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 30), (blockIndex 34), ByShape.mark30, ByShape.mark34, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 30), (blockIndex 35), ByShape.mark30, ByShape.mark35, ByShape.template446, [
       (EN.Certificate.SharedKeys.v03043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 30), (blockIndex 36), ByShape.mark30, ByShape.mark36, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06507,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 30), (blockIndex 37), ByShape.mark30, ByShape.mark37, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 30), (blockIndex 38), ByShape.mark30, ByShape.mark38, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 30), (blockIndex 39), ByShape.mark30, ByShape.mark39, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07966,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 30), (blockIndex 40), ByShape.mark30, ByShape.mark40, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 30), (blockIndex 41), ByShape.mark30, ByShape.mark41, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 30), (blockIndex 42), ByShape.mark30, ByShape.mark42, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 30), (blockIndex 43), ByShape.mark30, ByShape.mark43, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 30), (blockIndex 44), ByShape.mark30, ByShape.mark44, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 30), (blockIndex 45), ByShape.mark30, ByShape.mark45, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 30), (blockIndex 46), ByShape.mark30, ByShape.mark46, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 47), ByShape.mark30, ByShape.mark47, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 30), (blockIndex 48), ByShape.mark30, ByShape.mark48, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 30), (blockIndex 49), ByShape.mark30, ByShape.mark49, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 30), (blockIndex 50), ByShape.mark30, ByShape.mark50, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 51), ByShape.mark30, ByShape.mark51, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06498,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 30), (blockIndex 52), ByShape.mark30, ByShape.mark52, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 30), (blockIndex 53), ByShape.mark30, ByShape.mark53, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06491,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6144
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6176


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 54), ByShape.mark30, ByShape.mark54, ByShape.template449, [
      (EN.Certificate.SharedKeys.v03029,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 30), (blockIndex 55), ByShape.mark30, ByShape.mark55, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06463,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 30), (blockIndex 56), ByShape.mark30, ByShape.mark56, ByShape.template449, [
       (EN.Certificate.SharedKeys.v03047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 57), ByShape.mark30, ByShape.mark57, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06505,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 30), (blockIndex 58), ByShape.mark30, ByShape.mark58, ByShape.template449, [
       (EN.Certificate.SharedKeys.v03047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 30), (blockIndex 59), ByShape.mark30, ByShape.mark59, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06470,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 30), (blockIndex 60), ByShape.mark30, ByShape.mark60, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06477,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 30), (blockIndex 61), ByShape.mark30, ByShape.mark61, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07933,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 30), (blockIndex 62), ByShape.mark30, ByShape.mark62, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 30), (blockIndex 63), ByShape.mark30, ByShape.mark63, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 30), (blockIndex 64), ByShape.mark30, ByShape.mark64, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07965,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 30), (blockIndex 65), ByShape.mark30, ByShape.mark65, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 30), (blockIndex 66), ByShape.mark30, ByShape.mark66, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 30), (blockIndex 67), ByShape.mark30, ByShape.mark67, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 30), (blockIndex 68), ByShape.mark30, ByShape.mark68, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 30), (blockIndex 69), ByShape.mark30, ByShape.mark69, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 30), (blockIndex 70), ByShape.mark30, ByShape.mark70, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 30), (blockIndex 71), ByShape.mark30, ByShape.mark71, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 30), (blockIndex 72), ByShape.mark30, ByShape.mark72, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 30), (blockIndex 73), ByShape.mark30, ByShape.mark73, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10245,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 30), (blockIndex 74), ByShape.mark30, ByShape.mark74, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 30), (blockIndex 75), ByShape.mark30, ByShape.mark75, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 30), (blockIndex 76), ByShape.mark30, ByShape.mark76, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10239,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 30), (blockIndex 77), ByShape.mark30, ByShape.mark77, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 30), (blockIndex 78), ByShape.mark30, ByShape.mark78, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 30), (blockIndex 79), ByShape.mark30, ByShape.mark79, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 30), (blockIndex 80), ByShape.mark30, ByShape.mark80, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10763,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 30), (blockIndex 81), ByShape.mark30, ByShape.mark81, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 30), (blockIndex 82), ByShape.mark30, ByShape.mark82, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 30), (blockIndex 83), ByShape.mark30, ByShape.mark83, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 30), (blockIndex 84), ByShape.mark30, ByShape.mark84, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 30), (blockIndex 85), ByShape.mark30, ByShape.mark85, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6176
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6208


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 86), ByShape.mark30, ByShape.mark86, ByShape.template453, [
      (EN.Certificate.SharedKeys.v10882,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 30), (blockIndex 87), ByShape.mark30, ByShape.mark87, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 30), (blockIndex 88), ByShape.mark30, ByShape.mark88, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 30), (blockIndex 89), ByShape.mark30, ByShape.mark89, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 90), ByShape.mark30, ByShape.mark90, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08828,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 30), (blockIndex 91), ByShape.mark30, ByShape.mark91, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 30), (blockIndex 92), ByShape.mark30, ByShape.mark92, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 30), (blockIndex 93), ByShape.mark30, ByShape.mark93, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 94), ByShape.mark30, ByShape.mark94, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 30), (blockIndex 95), ByShape.mark30, ByShape.mark95, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02965,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 30), (blockIndex 96), ByShape.mark30, ByShape.mark96, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 30), (blockIndex 97), ByShape.mark30, ByShape.mark97, ByShape.template454, [
       (EN.Certificate.SharedKeys.v03026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 30), (blockIndex 98), ByShape.mark30, ByShape.mark98, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 30), (blockIndex 99), ByShape.mark30, ByShape.mark99, ByShape.template454, [
       (EN.Certificate.SharedKeys.v03046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 100), ByShape.mark30, ByShape.mark100, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 30), (blockIndex 101), ByShape.mark30, ByShape.mark101, ByShape.template454, [
       (EN.Certificate.SharedKeys.v03041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 30), (blockIndex 102), ByShape.mark30, ByShape.mark102, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 30), (blockIndex 103), ByShape.mark30, ByShape.mark103, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 30), (blockIndex 104), ByShape.mark30, ByShape.mark104, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 30), (blockIndex 105), ByShape.mark30, ByShape.mark105, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10129,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 30), (blockIndex 106), ByShape.mark30, ByShape.mark106, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10102,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 30), (blockIndex 107), ByShape.mark30, ByShape.mark107, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 30), (blockIndex 108), ByShape.mark30, ByShape.mark108, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 30), (blockIndex 109), ByShape.mark30, ByShape.mark109, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 30), (blockIndex 110), ByShape.mark30, ByShape.mark110, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 30), (blockIndex 111), ByShape.mark30, ByShape.mark111, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 30), (blockIndex 112), ByShape.mark30, ByShape.mark112, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 30), (blockIndex 113), ByShape.mark30, ByShape.mark113, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 30), (blockIndex 114), ByShape.mark30, ByShape.mark114, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10508,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 30), (blockIndex 115), ByShape.mark30, ByShape.mark115, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10501,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 30), (blockIndex 116), ByShape.mark30, ByShape.mark116, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10515,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 30), (blockIndex 117), ByShape.mark30, ByShape.mark117, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10480,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6208
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6240


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 118), ByShape.mark30, ByShape.mark118, ByShape.template457, [
      (EN.Certificate.SharedKeys.v10494,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 30), (blockIndex 119), ByShape.mark30, ByShape.mark119, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10487,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 30), (blockIndex 120), ByShape.mark30, ByShape.mark120, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10522,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 30), (blockIndex 121), ByShape.mark30, ByShape.mark121, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 30), (blockIndex 122), ByShape.mark30, ByShape.mark122, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 30), (blockIndex 123), ByShape.mark30, ByShape.mark123, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 30), (blockIndex 124), ByShape.mark30, ByShape.mark124, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 30), (blockIndex 125), ByShape.mark30, ByShape.mark125, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 30), (blockIndex 126), ByShape.mark30, ByShape.mark126, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 30), (blockIndex 127), ByShape.mark30, ByShape.mark127, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11426,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 30), (blockIndex 128), ByShape.mark30, ByShape.mark128, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 30), (blockIndex 129), ByShape.mark30, ByShape.mark129, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 30), (blockIndex 130), ByShape.mark30, ByShape.mark130, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 30), (blockIndex 131), ByShape.mark30, ByShape.mark131, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 30), (blockIndex 132), ByShape.mark30, ByShape.mark132, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 30), (blockIndex 133), ByShape.mark30, ByShape.mark133, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 30), (blockIndex 134), ByShape.mark30, ByShape.mark134, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 30), (blockIndex 135), ByShape.mark30, ByShape.mark135, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12699,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 30), (blockIndex 136), ByShape.mark30, ByShape.mark136, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 30), (blockIndex 137), ByShape.mark30, ByShape.mark137, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 30), (blockIndex 138), ByShape.mark30, ByShape.mark138, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 30), (blockIndex 139), ByShape.mark30, ByShape.mark139, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 30), (blockIndex 140), ByShape.mark30, ByShape.mark140, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 30), (blockIndex 141), ByShape.mark30, ByShape.mark141, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 30), (blockIndex 142), ByShape.mark30, ByShape.mark142, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13212,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 30), (blockIndex 143), ByShape.mark30, ByShape.mark143, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 30), (blockIndex 144), ByShape.mark30, ByShape.mark144, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 30), (blockIndex 145), ByShape.mark30, ByShape.mark145, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 30), (blockIndex 146), ByShape.mark30, ByShape.mark146, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 30), (blockIndex 147), ByShape.mark30, ByShape.mark147, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 30), (blockIndex 148), ByShape.mark30, ByShape.mark148, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 30), (blockIndex 149), ByShape.mark30, ByShape.mark149, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6240
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6272


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 150), ByShape.mark30, ByShape.mark150, ByShape.template460, [
      (EN.Certificate.SharedKeys.v13342,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 30), (blockIndex 151), ByShape.mark30, ByShape.mark151, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 30), (blockIndex 152), ByShape.mark30, ByShape.mark152, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 30), (blockIndex 153), ByShape.mark30, ByShape.mark153, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 30), (blockIndex 154), ByShape.mark30, ByShape.mark154, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 30), (blockIndex 155), ByShape.mark30, ByShape.mark155, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 30), (blockIndex 156), ByShape.mark30, ByShape.mark156, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 30), (blockIndex 157), ByShape.mark30, ByShape.mark157, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 30), (blockIndex 158), ByShape.mark30, ByShape.mark158, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 30), (blockIndex 159), ByShape.mark30, ByShape.mark159, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13714,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 30), (blockIndex 160), ByShape.mark30, ByShape.mark160, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 30), (blockIndex 161), ByShape.mark30, ByShape.mark161, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 30), (blockIndex 162), ByShape.mark30, ByShape.mark162, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14134,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 30), (blockIndex 163), ByShape.mark30, ByShape.mark163, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 30), (blockIndex 164), ByShape.mark30, ByShape.mark164, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 30), (blockIndex 165), ByShape.mark30, ByShape.mark165, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14141,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 30), (blockIndex 166), ByShape.mark30, ByShape.mark166, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 30), (blockIndex 167), ByShape.mark30, ByShape.mark167, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 30), (blockIndex 168), ByShape.mark30, ByShape.mark168, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14252,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 30), (blockIndex 169), ByShape.mark30, ByShape.mark169, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 30), (blockIndex 170), ByShape.mark30, ByShape.mark170, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 30), (blockIndex 171), ByShape.mark30, ByShape.mark171, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 30), (blockIndex 172), ByShape.mark30, ByShape.mark172, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 173), ByShape.mark30, ByShape.mark173, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 30), (blockIndex 174), ByShape.mark30, ByShape.mark174, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 30), (blockIndex 175), ByShape.mark30, ByShape.mark175, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 30), (blockIndex 176), ByShape.mark30, ByShape.mark176, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 177), ByShape.mark30, ByShape.mark177, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 30), (blockIndex 178), ByShape.mark30, ByShape.mark178, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02966,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 30), (blockIndex 179), ByShape.mark30, ByShape.mark179, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 30), (blockIndex 180), ByShape.mark30, ByShape.mark180, ByShape.template463, [
       (EN.Certificate.SharedKeys.v03027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 30), (blockIndex 181), ByShape.mark30, ByShape.mark181, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6272
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6304


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 182), ByShape.mark30, ByShape.mark182, ByShape.template463, [
      (EN.Certificate.SharedKeys.v03045,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 183), ByShape.mark30, ByShape.mark183, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 30), (blockIndex 184), ByShape.mark30, ByShape.mark184, ByShape.template463, [
       (EN.Certificate.SharedKeys.v03042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 30), (blockIndex 185), ByShape.mark30, ByShape.mark185, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 30), (blockIndex 186), ByShape.mark30, ByShape.mark186, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 30), (blockIndex 187), ByShape.mark30, ByShape.mark187, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10127,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 30), (blockIndex 188), ByShape.mark30, ByShape.mark188, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 30), (blockIndex 189), ByShape.mark30, ByShape.mark189, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 30), (blockIndex 190), ByShape.mark30, ByShape.mark190, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 30), (blockIndex 191), ByShape.mark30, ByShape.mark191, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 30), (blockIndex 192), ByShape.mark30, ByShape.mark192, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 30), (blockIndex 193), ByShape.mark30, ByShape.mark193, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 30), (blockIndex 194), ByShape.mark30, ByShape.mark194, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 30), (blockIndex 195), ByShape.mark30, ByShape.mark195, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 30), (blockIndex 196), ByShape.mark30, ByShape.mark196, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12656,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 30), (blockIndex 197), ByShape.mark30, ByShape.mark197, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 30), (blockIndex 198), ByShape.mark30, ByShape.mark198, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 30), (blockIndex 199), ByShape.mark30, ByShape.mark199, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 30), (blockIndex 200), ByShape.mark30, ByShape.mark200, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12677,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 30), (blockIndex 201), ByShape.mark30, ByShape.mark201, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 30), (blockIndex 202), ByShape.mark30, ByShape.mark202, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 30), (blockIndex 203), ByShape.mark30, ByShape.mark203, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 30), (blockIndex 204), ByShape.mark30, ByShape.mark204, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 30), (blockIndex 205), ByShape.mark30, ByShape.mark205, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 30), (blockIndex 206), ByShape.mark30, ByShape.mark206, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 30), (blockIndex 207), ByShape.mark30, ByShape.mark207, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 30), (blockIndex 208), ByShape.mark30, ByShape.mark208, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 30), (blockIndex 209), ByShape.mark30, ByShape.mark209, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 30), (blockIndex 210), ByShape.mark30, ByShape.mark210, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 30), (blockIndex 211), ByShape.mark30, ByShape.mark211, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 30), (blockIndex 212), ByShape.mark30, ByShape.mark212, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 30), (blockIndex 213), ByShape.mark30, ByShape.mark213, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6304
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6336


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 214), ByShape.mark30, ByShape.mark214, ByShape.template467, [
      (EN.Certificate.SharedKeys.v13341,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 30), (blockIndex 215), ByShape.mark30, ByShape.mark215, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10505,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 30), (blockIndex 216), ByShape.mark30, ByShape.mark216, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 30), (blockIndex 217), ByShape.mark30, ByShape.mark217, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10512,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 30), (blockIndex 218), ByShape.mark30, ByShape.mark218, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10498,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 30), (blockIndex 219), ByShape.mark30, ByShape.mark219, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10477,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 30), (blockIndex 220), ByShape.mark30, ByShape.mark220, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10519,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 30), (blockIndex 221), ByShape.mark30, ByShape.mark221, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10491,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 30), (blockIndex 222), ByShape.mark30, ByShape.mark222, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 30), (blockIndex 223), ByShape.mark30, ByShape.mark223, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10526,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 30), (blockIndex 224), ByShape.mark30, ByShape.mark224, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 30), (blockIndex 225), ByShape.mark30, ByShape.mark225, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 30), (blockIndex 226), ByShape.mark30, ByShape.mark226, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 30), (blockIndex 227), ByShape.mark30, ByShape.mark227, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 30), (blockIndex 228), ByShape.mark30, ByShape.mark228, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 229), ByShape.mark30, ByShape.mark229, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 30), (blockIndex 230), ByShape.mark30, ByShape.mark230, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 30), (blockIndex 231), ByShape.mark30, ByShape.mark231, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 30), (blockIndex 232), ByShape.mark30, ByShape.mark232, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11430,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 233), ByShape.mark30, ByShape.mark233, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11451,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 30), (blockIndex 234), ByShape.mark30, ByShape.mark234, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 30), (blockIndex 235), ByShape.mark30, ByShape.mark235, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 236), ByShape.mark30, ByShape.mark236, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 237), ByShape.mark30, ByShape.mark237, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 238), ByShape.mark30, ByShape.mark238, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13665,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 239), ByShape.mark30, ByShape.mark239, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 240), ByShape.mark30, ByShape.mark240, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13712,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 241), ByShape.mark30, ByShape.mark241, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 242), ByShape.mark30, ByShape.mark242, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13672,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 243), ByShape.mark30, ByShape.mark243, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13719,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 244), ByShape.mark30, ByShape.mark244, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 245), ByShape.mark30, ByShape.mark245, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6336
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6368


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 246), ByShape.mark30, ByShape.mark246, ByShape.template471, [
      (EN.Certificate.SharedKeys.v14219,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 247), ByShape.mark30, ByShape.mark247, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 248), ByShape.mark30, ByShape.mark248, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14139,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 30), (blockIndex 249), ByShape.mark30, ByShape.mark249, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14245,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 250), ByShape.mark30, ByShape.mark250, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 251), ByShape.mark30, ByShape.mark251, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 252), ByShape.mark30, ByShape.mark252, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 253), ByShape.mark30, ByShape.mark253, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14251,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 30), (blockIndex 254), ByShape.mark30, ByShape.mark254, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 255), ByShape.mark30, ByShape.mark255, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 30), (blockIndex 256), ByShape.mark30, ByShape.mark256, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 257), ByShape.mark30, ByShape.mark257, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13515,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 30), (blockIndex 258), ByShape.mark30, ByShape.mark258, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13514,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 259), ByShape.mark30, ByShape.mark259, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 260), ByShape.mark30, ByShape.mark260, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13561,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 261), ByShape.mark30, ByShape.mark261, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13562,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 30), (blockIndex 262), ByShape.mark30, ByShape.mark262, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 30), (blockIndex 263), ByShape.mark30, ByShape.mark263, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 264), ByShape.mark30, ByShape.mark264, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 30), (blockIndex 265), ByShape.mark30, ByShape.mark265, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 30), (blockIndex 266), ByShape.mark30, ByShape.mark266, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 30), (blockIndex 267), ByShape.mark30, ByShape.mark267, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 30), (blockIndex 268), ByShape.mark30, ByShape.mark268, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 30), (blockIndex 269), ByShape.mark30, ByShape.mark269, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 30), (blockIndex 270), ByShape.mark30, ByShape.mark270, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 30), (blockIndex 271), ByShape.mark30, ByShape.mark271, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 30), (blockIndex 272), ByShape.mark30, ByShape.mark272, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 30), (blockIndex 273), ByShape.mark30, ByShape.mark273, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 30), (blockIndex 274), ByShape.mark30, ByShape.mark274, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 30), (blockIndex 275), ByShape.mark30, ByShape.mark275, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 276), ByShape.mark30, ByShape.mark276, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 277), ByShape.mark30, ByShape.mark277, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6368
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6400


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 278), ByShape.mark30, ByShape.mark278, ByShape.template474, [
      (EN.Certificate.SharedKeys.v14832,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 30), (blockIndex 279), ByShape.mark30, ByShape.mark279, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 30), (blockIndex 280), ByShape.mark30, ByShape.mark280, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 30), (blockIndex 281), ByShape.mark30, ByShape.mark281, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 30), (blockIndex 282), ByShape.mark30, ByShape.mark282, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 30), (blockIndex 283), ByShape.mark30, ByShape.mark283, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 30), (blockIndex 284), ByShape.mark30, ByShape.mark284, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 30), (blockIndex 285), ByShape.mark30, ByShape.mark285, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 30), (blockIndex 286), ByShape.mark30, ByShape.mark286, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 30), (blockIndex 287), ByShape.mark30, ByShape.mark287, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 30), (blockIndex 288), ByShape.mark30, ByShape.mark288, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14938,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 30), (blockIndex 289), ByShape.mark30, ByShape.mark289, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 30), (blockIndex 290), ByShape.mark30, ByShape.mark290, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 30), (blockIndex 291), ByShape.mark30, ByShape.mark291, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 30), (blockIndex 292), ByShape.mark30, ByShape.mark292, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 30), (blockIndex 293), ByShape.mark30, ByShape.mark293, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 30), (blockIndex 294), ByShape.mark30, ByShape.mark294, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 30), (blockIndex 295), ByShape.mark30, ByShape.mark295, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 30), (blockIndex 296), ByShape.mark30, ByShape.mark296, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 30), (blockIndex 297), ByShape.mark30, ByShape.mark297, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 30), (blockIndex 298), ByShape.mark30, ByShape.mark298, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 30), (blockIndex 299), ByShape.mark30, ByShape.mark299, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 30), (blockIndex 300), ByShape.mark30, ByShape.mark300, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 30), (blockIndex 301), ByShape.mark30, ByShape.mark301, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 30), (blockIndex 302), ByShape.mark30, ByShape.mark302, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 30), (blockIndex 303), ByShape.mark30, ByShape.mark303, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 30), (blockIndex 304), ByShape.mark30, ByShape.mark304, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 30), (blockIndex 305), ByShape.mark30, ByShape.mark305, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 30), (blockIndex 306), ByShape.mark30, ByShape.mark306, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 30), (blockIndex 307), ByShape.mark30, ByShape.mark307, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 30), (blockIndex 308), ByShape.mark30, ByShape.mark308, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 30), (blockIndex 309), ByShape.mark30, ByShape.mark309, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14937,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6400
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6432


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 310), ByShape.mark30, ByShape.mark310, ByShape.template477, [
      (EN.Certificate.SharedKeys.v15071,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 30), (blockIndex 311), ByShape.mark30, ByShape.mark311, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 30), (blockIndex 312), ByShape.mark30, ByShape.mark312, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 30), (blockIndex 313), ByShape.mark30, ByShape.mark313, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 30), (blockIndex 314), ByShape.mark30, ByShape.mark314, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 30), (blockIndex 315), ByShape.mark30, ByShape.mark315, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15085,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 30), (blockIndex 316), ByShape.mark30, ByShape.mark316, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 30), (blockIndex 317), ByShape.mark30, ByShape.mark317, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 30), (blockIndex 318), ByShape.mark30, ByShape.mark318, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 30), (blockIndex 319), ByShape.mark30, ByShape.mark319, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 30), (blockIndex 320), ByShape.mark30, ByShape.mark320, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15242,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 30), (blockIndex 321), ByShape.mark30, ByShape.mark321, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15248,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 30), (blockIndex 322), ByShape.mark30, ByShape.mark322, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 30), (blockIndex 323), ByShape.mark30, ByShape.mark323, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15247,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 30), (blockIndex 324), ByShape.mark30, ByShape.mark324, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 30), (blockIndex 325), ByShape.mark30, ByShape.mark325, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 30), (blockIndex 326), ByShape.mark30, ByShape.mark326, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 30), (blockIndex 327), ByShape.mark30, ByShape.mark327, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 30), (blockIndex 328), ByShape.mark30, ByShape.mark328, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 30), (blockIndex 329), ByShape.mark30, ByShape.mark329, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 30), (blockIndex 330), ByShape.mark30, ByShape.mark330, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 30), (blockIndex 331), ByShape.mark30, ByShape.mark331, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 30), (blockIndex 332), ByShape.mark30, ByShape.mark332, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 30), (blockIndex 333), ByShape.mark30, ByShape.mark333, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 30), (blockIndex 334), ByShape.mark30, ByShape.mark334, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 30), (blockIndex 335), ByShape.mark30, ByShape.mark335, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 30), (blockIndex 336), ByShape.mark30, ByShape.mark336, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 30), (blockIndex 337), ByShape.mark30, ByShape.mark337, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 30), (blockIndex 338), ByShape.mark30, ByShape.mark338, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 31), (blockIndex 31), ByShape.mark31, ByShape.mark31, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25210,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 31), (blockIndex 32), ByShape.mark31, ByShape.mark32, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 33), ByShape.mark31, ByShape.mark33, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6432
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6464


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 34), ByShape.mark31, ByShape.mark34, ByShape.template480, [
      (EN.Certificate.SharedKeys.v16589,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove80),
      (EN.Certificate.SharedKeys.v25202,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 31), (blockIndex 35), ByShape.mark31, ByShape.mark35, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06507,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 36), ByShape.mark31, ByShape.mark36, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 31), (blockIndex 37), ByShape.mark31, ByShape.mark37, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 31), (blockIndex 38), ByShape.mark31, ByShape.mark38, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 31), (blockIndex 39), ByShape.mark31, ByShape.mark39, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 31), (blockIndex 40), ByShape.mark31, ByShape.mark40, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 31), (blockIndex 41), ByShape.mark31, ByShape.mark41, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove82),
       (EN.Certificate.SharedKeys.v25411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 31), (blockIndex 42), ByShape.mark31, ByShape.mark42, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 31), (blockIndex 43), ByShape.mark31, ByShape.mark43, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 31), (blockIndex 44), ByShape.mark31, ByShape.mark44, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove82),
       (EN.Certificate.SharedKeys.v25399,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 31), (blockIndex 45), ByShape.mark31, ByShape.mark45, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 31), (blockIndex 46), ByShape.mark31, ByShape.mark46, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 47), ByShape.mark31, ByShape.mark47, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 31), (blockIndex 48), ByShape.mark31, ByShape.mark48, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 49), ByShape.mark31, ByShape.mark49, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 31), (blockIndex 50), ByShape.mark31, ByShape.mark50, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06491,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 51), ByShape.mark31, ByShape.mark51, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 31), (blockIndex 52), ByShape.mark31, ByShape.mark52, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06498,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 53), ByShape.mark31, ByShape.mark53, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 31), (blockIndex 54), ByShape.mark31, ByShape.mark54, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06463,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 55), ByShape.mark31, ByShape.mark55, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 31), (blockIndex 56), ByShape.mark31, ByShape.mark56, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06470,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 57), ByShape.mark31, ByShape.mark57, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 31), (blockIndex 58), ByShape.mark31, ByShape.mark58, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06505,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 59), ByShape.mark31, ByShape.mark59, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 31), (blockIndex 60), ByShape.mark31, ByShape.mark60, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 31), (blockIndex 61), ByShape.mark31, ByShape.mark61, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19467,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 31), (blockIndex 62), ByShape.mark31, ByShape.mark62, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19477,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 31), (blockIndex 63), ByShape.mark31, ByShape.mark63, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 31), (blockIndex 64), ByShape.mark31, ByShape.mark64, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 31), (blockIndex 65), ByShape.mark31, ByShape.mark65, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6464
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6496


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 66), ByShape.mark31, ByShape.mark66, ByShape.template485, [
      (EN.Certificate.SharedKeys.v19474,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
      (EN.Certificate.SharedKeys.v27913,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 31), (blockIndex 67), ByShape.mark31, ByShape.mark67, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19475,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 31), (blockIndex 68), ByShape.mark31, ByShape.mark68, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19480,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 31), (blockIndex 69), ByShape.mark31, ByShape.mark69, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19480,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 31), (blockIndex 70), ByShape.mark31, ByShape.mark70, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 31), (blockIndex 71), ByShape.mark31, ByShape.mark71, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28391,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 31), (blockIndex 72), ByShape.mark31, ByShape.mark72, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 31), (blockIndex 73), ByShape.mark31, ByShape.mark73, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 31), (blockIndex 74), ByShape.mark31, ByShape.mark74, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 31), (blockIndex 75), ByShape.mark31, ByShape.mark75, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 31), (blockIndex 76), ByShape.mark31, ByShape.mark76, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 31), (blockIndex 77), ByShape.mark31, ByShape.mark77, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 31), (blockIndex 78), ByShape.mark31, ByShape.mark78, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 31), (blockIndex 79), ByShape.mark31, ByShape.mark79, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 31), (blockIndex 80), ByShape.mark31, ByShape.mark80, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19675,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 31), (blockIndex 81), ByShape.mark31, ByShape.mark81, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19677,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 31), (blockIndex 82), ByShape.mark31, ByShape.mark82, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 31), (blockIndex 83), ByShape.mark31, ByShape.mark83, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 31), (blockIndex 84), ByShape.mark31, ByShape.mark84, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19671,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 31), (blockIndex 85), ByShape.mark31, ByShape.mark85, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 31), (blockIndex 86), ByShape.mark31, ByShape.mark86, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19672,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 31), (blockIndex 87), ByShape.mark31, ByShape.mark87, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 31), (blockIndex 88), ByShape.mark31, ByShape.mark88, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 31), (blockIndex 89), ByShape.mark31, ByShape.mark89, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 90), ByShape.mark31, ByShape.mark90, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18513,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 31), (blockIndex 91), ByShape.mark31, ByShape.mark91, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 92), ByShape.mark31, ByShape.mark92, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18527,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28492,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 31), (blockIndex 93), ByShape.mark31, ByShape.mark93, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06490,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 94), ByShape.mark31, ByShape.mark94, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18524,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28491,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 31), (blockIndex 95), ByShape.mark31, ByShape.mark95, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06497,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 96), ByShape.mark31, ByShape.mark96, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18528,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28493,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 31), (blockIndex 97), ByShape.mark31, ByShape.mark97, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06462,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6496
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6528


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 98), ByShape.mark31, ByShape.mark98, ByShape.template489, [
      (EN.Certificate.SharedKeys.v18521,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
      (EN.Certificate.SharedKeys.v28488,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 31), (blockIndex 99), ByShape.mark31, ByShape.mark99, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06469,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 100), ByShape.mark31, ByShape.mark100, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18522,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28490,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 31), (blockIndex 101), ByShape.mark31, ByShape.mark101, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06504,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 102), ByShape.mark31, ByShape.mark102, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18525,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28496,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 31), (blockIndex 103), ByShape.mark31, ByShape.mark103, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18526,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28494,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 31), (blockIndex 104), ByShape.mark31, ByShape.mark104, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19551,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29138,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 31), (blockIndex 105), ByShape.mark31, ByShape.mark105, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19564,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 31), (blockIndex 106), ByShape.mark31, ByShape.mark106, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19563,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 31), (blockIndex 107), ByShape.mark31, ByShape.mark107, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19566,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 31), (blockIndex 108), ByShape.mark31, ByShape.mark108, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19565,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 31), (blockIndex 109), ByShape.mark31, ByShape.mark109, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19560,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 31), (blockIndex 110), ByShape.mark31, ByShape.mark110, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19561,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 31), (blockIndex 111), ByShape.mark31, ByShape.mark111, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19567,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 31), (blockIndex 112), ByShape.mark31, ByShape.mark112, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19568,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 31), (blockIndex 113), ByShape.mark31, ByShape.mark113, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 31), (blockIndex 114), ByShape.mark31, ByShape.mark114, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 31), (blockIndex 115), ByShape.mark31, ByShape.mark115, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 31), (blockIndex 116), ByShape.mark31, ByShape.mark116, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 31), (blockIndex 117), ByShape.mark31, ByShape.mark117, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 31), (blockIndex 118), ByShape.mark31, ByShape.mark118, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 31), (blockIndex 119), ByShape.mark31, ByShape.mark119, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 31), (blockIndex 120), ByShape.mark31, ByShape.mark120, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 31), (blockIndex 121), ByShape.mark31, ByShape.mark121, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 31), (blockIndex 122), ByShape.mark31, ByShape.mark122, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 31), (blockIndex 123), ByShape.mark31, ByShape.mark123, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 31), (blockIndex 124), ByShape.mark31, ByShape.mark124, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 31), (blockIndex 125), ByShape.mark31, ByShape.mark125, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 31), (blockIndex 126), ByShape.mark31, ByShape.mark126, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 31), (blockIndex 127), ByShape.mark31, ByShape.mark127, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 31), (blockIndex 128), ByShape.mark31, ByShape.mark128, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 31), (blockIndex 129), ByShape.mark31, ByShape.mark129, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6528
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6560


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 130), ByShape.mark31, ByShape.mark130, ByShape.template492, [
      (EN.Certificate.SharedKeys.v19776,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
      (EN.Certificate.SharedKeys.v29301,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 31), (blockIndex 131), ByShape.mark31, ByShape.mark131, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 31), (blockIndex 132), ByShape.mark31, ByShape.mark132, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 31), (blockIndex 133), ByShape.mark31, ByShape.mark133, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 31), (blockIndex 134), ByShape.mark31, ByShape.mark134, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 31), (blockIndex 135), ByShape.mark31, ByShape.mark135, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 31), (blockIndex 136), ByShape.mark31, ByShape.mark136, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 31), (blockIndex 137), ByShape.mark31, ByShape.mark137, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 31), (blockIndex 138), ByShape.mark31, ByShape.mark138, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31427,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 31), (blockIndex 139), ByShape.mark31, ByShape.mark139, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 31), (blockIndex 140), ByShape.mark31, ByShape.mark140, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31425,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 31), (blockIndex 141), ByShape.mark31, ByShape.mark141, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 31), (blockIndex 142), ByShape.mark31, ByShape.mark142, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 31), (blockIndex 143), ByShape.mark31, ByShape.mark143, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 31), (blockIndex 144), ByShape.mark31, ByShape.mark144, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 31), (blockIndex 145), ByShape.mark31, ByShape.mark145, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v31784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 31), (blockIndex 146), ByShape.mark31, ByShape.mark146, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 31), (blockIndex 147), ByShape.mark31, ByShape.mark147, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 31), (blockIndex 148), ByShape.mark31, ByShape.mark148, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 31), (blockIndex 149), ByShape.mark31, ByShape.mark149, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v31788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 31), (blockIndex 150), ByShape.mark31, ByShape.mark150, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 31), (blockIndex 151), ByShape.mark31, ByShape.mark151, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31475,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 31), (blockIndex 152), ByShape.mark31, ByShape.mark152, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31487,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 31), (blockIndex 153), ByShape.mark31, ByShape.mark153, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31488,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 31), (blockIndex 154), ByShape.mark31, ByShape.mark154, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31489,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 31), (blockIndex 155), ByShape.mark31, ByShape.mark155, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31485,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 31), (blockIndex 156), ByShape.mark31, ByShape.mark156, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31486,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 31), (blockIndex 157), ByShape.mark31, ByShape.mark157, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31475,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 31), (blockIndex 158), ByShape.mark31, ByShape.mark158, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31490,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 31), (blockIndex 159), ByShape.mark31, ByShape.mark159, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31487,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 31), (blockIndex 160), ByShape.mark31, ByShape.mark160, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31488,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 31), (blockIndex 161), ByShape.mark31, ByShape.mark161, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6560
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6592


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 162), ByShape.mark31, ByShape.mark162, ByShape.template496, [
      (EN.Certificate.SharedKeys.v23383,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
      (EN.Certificate.SharedKeys.v31863,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 31), (blockIndex 163), ByShape.mark31, ByShape.mark163, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 31), (blockIndex 164), ByShape.mark31, ByShape.mark164, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 31), (blockIndex 165), ByShape.mark31, ByShape.mark165, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 31), (blockIndex 166), ByShape.mark31, ByShape.mark166, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 31), (blockIndex 167), ByShape.mark31, ByShape.mark167, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 31), (blockIndex 168), ByShape.mark31, ByShape.mark168, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 31), (blockIndex 169), ByShape.mark31, ByShape.mark169, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 31), (blockIndex 170), ByShape.mark31, ByShape.mark170, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 31), (blockIndex 171), ByShape.mark31, ByShape.mark171, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 31), (blockIndex 172), ByShape.mark31, ByShape.mark172, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 173), ByShape.mark31, ByShape.mark173, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 31), (blockIndex 174), ByShape.mark31, ByShape.mark174, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06482,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 175), ByShape.mark31, ByShape.mark175, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 31), (blockIndex 176), ByShape.mark31, ByShape.mark176, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06489,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 177), ByShape.mark31, ByShape.mark177, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 31), (blockIndex 178), ByShape.mark31, ByShape.mark178, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06496,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 179), ByShape.mark31, ByShape.mark179, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32227,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 31), (blockIndex 180), ByShape.mark31, ByShape.mark180, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06461,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 181), ByShape.mark31, ByShape.mark181, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 31), (blockIndex 182), ByShape.mark31, ByShape.mark182, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06468,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 183), ByShape.mark31, ByShape.mark183, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32221,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 31), (blockIndex 184), ByShape.mark31, ByShape.mark184, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06503,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 31), (blockIndex 185), ByShape.mark31, ByShape.mark185, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 31), (blockIndex 186), ByShape.mark31, ByShape.mark186, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 31), (blockIndex 187), ByShape.mark31, ByShape.mark187, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 31), (blockIndex 188), ByShape.mark31, ByShape.mark188, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 31), (blockIndex 189), ByShape.mark31, ByShape.mark189, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24249,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 31), (blockIndex 190), ByShape.mark31, ByShape.mark190, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24247,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 31), (blockIndex 191), ByShape.mark31, ByShape.mark191, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24248,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 31), (blockIndex 192), ByShape.mark31, ByShape.mark192, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24243,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32719,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 31), (blockIndex 193), ByShape.mark31, ByShape.mark193, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24244,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6592
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6624


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 194), ByShape.mark31, ByShape.mark194, ByShape.template499, [
      (EN.Certificate.SharedKeys.v24250,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
      (EN.Certificate.SharedKeys.v32728,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 31), (blockIndex 195), ByShape.mark31, ByShape.mark195, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24251,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 31), (blockIndex 196), ByShape.mark31, ByShape.mark196, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 31), (blockIndex 197), ByShape.mark31, ByShape.mark197, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 31), (blockIndex 198), ByShape.mark31, ByShape.mark198, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 31), (blockIndex 199), ByShape.mark31, ByShape.mark199, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 31), (blockIndex 200), ByShape.mark31, ByShape.mark200, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 31), (blockIndex 201), ByShape.mark31, ByShape.mark201, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 31), (blockIndex 202), ByShape.mark31, ByShape.mark202, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 31), (blockIndex 203), ByShape.mark31, ByShape.mark203, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 31), (blockIndex 204), ByShape.mark31, ByShape.mark204, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 31), (blockIndex 205), ByShape.mark31, ByShape.mark205, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 31), (blockIndex 206), ByShape.mark31, ByShape.mark206, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 31), (blockIndex 207), ByShape.mark31, ByShape.mark207, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 31), (blockIndex 208), ByShape.mark31, ByShape.mark208, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 31), (blockIndex 209), ByShape.mark31, ByShape.mark209, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v32800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 31), (blockIndex 210), ByShape.mark31, ByShape.mark210, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 31), (blockIndex 211), ByShape.mark31, ByShape.mark211, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 31), (blockIndex 212), ByShape.mark31, ByShape.mark212, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v32776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 31), (blockIndex 213), ByShape.mark31, ByShape.mark213, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 31), (blockIndex 214), ByShape.mark31, ByShape.mark214, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 31), (blockIndex 215), ByShape.mark31, ByShape.mark215, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 31), (blockIndex 216), ByShape.mark31, ByShape.mark216, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 31), (blockIndex 217), ByShape.mark31, ByShape.mark217, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 31), (blockIndex 218), ByShape.mark31, ByShape.mark218, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 31), (blockIndex 219), ByShape.mark31, ByShape.mark219, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 31), (blockIndex 220), ByShape.mark31, ByShape.mark220, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 31), (blockIndex 221), ByShape.mark31, ByShape.mark221, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 31), (blockIndex 222), ByShape.mark31, ByShape.mark222, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 31), (blockIndex 223), ByShape.mark31, ByShape.mark223, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 31), (blockIndex 224), ByShape.mark31, ByShape.mark224, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33832,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 31), (blockIndex 225), ByShape.mark31, ByShape.mark225, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26666,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6624
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6656


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 226), ByShape.mark31, ByShape.mark226, ByShape.template503, [
      (EN.Certificate.SharedKeys.v26669,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
      (EN.Certificate.SharedKeys.v33850,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 31), (blockIndex 227), ByShape.mark31, ByShape.mark227, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 31), (blockIndex 228), ByShape.mark31, ByShape.mark228, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 31), (blockIndex 229), ByShape.mark31, ByShape.mark229, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26663,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 31), (blockIndex 230), ByShape.mark31, ByShape.mark230, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 31), (blockIndex 231), ByShape.mark31, ByShape.mark231, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26671,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 31), (blockIndex 232), ByShape.mark31, ByShape.mark232, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 31), (blockIndex 233), ByShape.mark31, ByShape.mark233, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26672,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 31), (blockIndex 234), ByShape.mark31, ByShape.mark234, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33240,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 31), (blockIndex 235), ByShape.mark31, ByShape.mark235, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 31), (blockIndex 236), ByShape.mark31, ByShape.mark236, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 31), (blockIndex 237), ByShape.mark31, ByShape.mark237, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 31), (blockIndex 238), ByShape.mark31, ByShape.mark238, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25920,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33250,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 31), (blockIndex 239), ByShape.mark31, ByShape.mark239, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33251,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 31), (blockIndex 240), ByShape.mark31, ByShape.mark240, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 31), (blockIndex 241), ByShape.mark31, ByShape.mark241, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 31), (blockIndex 242), ByShape.mark31, ByShape.mark242, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33253,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 31), (blockIndex 243), ByShape.mark31, ByShape.mark243, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33254,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 31), (blockIndex 244), ByShape.mark31, ByShape.mark244, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 31), (blockIndex 245), ByShape.mark31, ByShape.mark245, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 31), (blockIndex 246), ByShape.mark31, ByShape.mark246, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 31), (blockIndex 247), ByShape.mark31, ByShape.mark247, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 31), (blockIndex 248), ByShape.mark31, ByShape.mark248, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 31), (blockIndex 249), ByShape.mark31, ByShape.mark249, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 31), (blockIndex 250), ByShape.mark31, ByShape.mark250, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26919,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 31), (blockIndex 251), ByShape.mark31, ByShape.mark251, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 31), (blockIndex 252), ByShape.mark31, ByShape.mark252, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 31), (blockIndex 253), ByShape.mark31, ByShape.mark253, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 31), (blockIndex 254), ByShape.mark31, ByShape.mark254, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 31), (blockIndex 255), ByShape.mark31, ByShape.mark255, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 31), (blockIndex 256), ByShape.mark31, ByShape.mark256, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 31), (blockIndex 257), ByShape.mark31, ByShape.mark257, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33391,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6656
end
end
end
