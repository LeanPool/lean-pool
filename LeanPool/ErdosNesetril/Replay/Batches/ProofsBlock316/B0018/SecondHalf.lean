/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock316.B0018.FirstHalf

public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage000325
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block316
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block316.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block316.ActionData
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock316MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
section
section
section
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5152


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 129), ByShape.mark68, ByShape.mark129, ByShape.template304, [
      (EN.Certificate.SharedKeys.v22009,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
      (EN.Certificate.SharedKeys.v24385,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 68), (blockIndex 130), ByShape.mark68, ByShape.mark130, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22010,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 68), (blockIndex 131), ByShape.mark68, ByShape.mark131, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 68), (blockIndex 133), ByShape.mark68, ByShape.mark133, ByShape.template305, [
       (EN.Certificate.SharedKeys.v21762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v24543,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 68), (blockIndex 135), ByShape.mark68, ByShape.mark135, ByShape.template305, [
       (EN.Certificate.SharedKeys.v21763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v24544,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 68), (blockIndex 136), ByShape.mark68, ByShape.mark136, ByShape.template306, [
       (EN.Certificate.SharedKeys.v04758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 68), (blockIndex 137), ByShape.mark68, ByShape.mark137, ByShape.template305, [
       (EN.Certificate.SharedKeys.v21756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v24545,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 68), (blockIndex 138), ByShape.mark68, ByShape.mark138, ByShape.template306, [
       (EN.Certificate.SharedKeys.v04796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 68), (blockIndex 139), ByShape.mark68, ByShape.mark139, ByShape.template305, [
       (EN.Certificate.SharedKeys.v21756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v24545,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 68), (blockIndex 140), ByShape.mark68, ByShape.mark140, ByShape.template306, [
       (EN.Certificate.SharedKeys.v04810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 68), (blockIndex 141), ByShape.mark68, ByShape.mark141, ByShape.template305, [
       (EN.Certificate.SharedKeys.v21764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v24548,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 68), (blockIndex 142), ByShape.mark68, ByShape.mark142, ByShape.template305, [
       (EN.Certificate.SharedKeys.v21760,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v24547,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 68), (blockIndex 143), ByShape.mark68, ByShape.mark143, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24139,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove333),
       (EN.Certificate.SharedKeys.v24570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 68), (blockIndex 144), ByShape.mark68, ByShape.mark144, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24141,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove333),
       (EN.Certificate.SharedKeys.v24571,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 68), (blockIndex 145), ByShape.mark68, ByShape.mark145, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24134,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove333),
       (EN.Certificate.SharedKeys.v24572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 68), (blockIndex 146), ByShape.mark68, ByShape.mark146, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24140,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove335),
       (EN.Certificate.SharedKeys.v24573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 68), (blockIndex 147), ByShape.mark68, ByShape.mark147, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24140,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove334),
       (EN.Certificate.SharedKeys.v24563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 68), (blockIndex 148), ByShape.mark68, ByShape.mark148, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24142,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove333),
       (EN.Certificate.SharedKeys.v24577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 68), (blockIndex 149), ByShape.mark68, ByShape.mark149, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove333),
       (EN.Certificate.SharedKeys.v24575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 68), (blockIndex 150), ByShape.mark68, ByShape.mark150, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24480,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24886,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 68), (blockIndex 151), ByShape.mark68, ByShape.mark151, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24483,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24888,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 68), (blockIndex 152), ByShape.mark68, ByShape.mark152, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24481,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24887,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 68), (blockIndex 153), ByShape.mark68, ByShape.mark153, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24482,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24889,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 68), (blockIndex 154), ByShape.mark68, ByShape.mark154, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24893,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 68), (blockIndex 155), ByShape.mark68, ByShape.mark155, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24484,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24890,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 68), (blockIndex 156), ByShape.mark68, ByShape.mark156, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24486,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24892,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 68), (blockIndex 157), ByShape.mark68, ByShape.mark157, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24516,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24941,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 68), (blockIndex 158), ByShape.mark68, ByShape.mark158, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24520,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24943,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 68), (blockIndex 159), ByShape.mark68, ByShape.mark159, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24518,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24942,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 68), (blockIndex 160), ByShape.mark68, ByShape.mark160, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24519,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24944,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 68), (blockIndex 161), ByShape.mark68, ByShape.mark161, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24517,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24932,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 68), (blockIndex 162), ByShape.mark68, ByShape.mark162, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24522,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24948,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5152
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5184


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 163), ByShape.mark68, ByShape.mark163, ByShape.template309, [
      (EN.Certificate.SharedKeys.v24521,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
      (EN.Certificate.SharedKeys.v24945,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 68), (blockIndex 164), ByShape.mark68, ByShape.mark164, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24523,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24947,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 68), (blockIndex 165), ByShape.mark68, ByShape.mark165, ByShape.template310, [
       (EN.Certificate.SharedKeys.v24501,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove364),
       (EN.Certificate.SharedKeys.v24903,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 68), (blockIndex 166), ByShape.mark68, ByShape.mark166, ByShape.template310, [
       (EN.Certificate.SharedKeys.v24483,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove364),
       (EN.Certificate.SharedKeys.v24888,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 68), (blockIndex 167), ByShape.mark68, ByShape.mark167, ByShape.template310, [
       (EN.Certificate.SharedKeys.v24490,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove364),
       (EN.Certificate.SharedKeys.v24896,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 68), (blockIndex 168), ByShape.mark68, ByShape.mark168, ByShape.template310, [
       (EN.Certificate.SharedKeys.v24496,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove364),
       (EN.Certificate.SharedKeys.v24904,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 68), (blockIndex 169), ByShape.mark68, ByShape.mark169, ByShape.template310, [
       (EN.Certificate.SharedKeys.v24503,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove364),
       (EN.Certificate.SharedKeys.v24908,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 68), (blockIndex 170), ByShape.mark68, ByShape.mark170, ByShape.template310, [
       (EN.Certificate.SharedKeys.v24502,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove364),
       (EN.Certificate.SharedKeys.v24905,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 68), (blockIndex 171), ByShape.mark68, ByShape.mark171, ByShape.template310, [
       (EN.Certificate.SharedKeys.v24504,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove364),
       (EN.Certificate.SharedKeys.v24907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 68), (blockIndex 172), ByShape.mark68, ByShape.mark172, ByShape.template311, [
       (EN.Certificate.SharedKeys.v24530,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v24958,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 68), (blockIndex 173), ByShape.mark68, ByShape.mark173, ByShape.template311, [
       (EN.Certificate.SharedKeys.v24520,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove367),
       (EN.Certificate.SharedKeys.v24943,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 68), (blockIndex 174), ByShape.mark68, ByShape.mark174, ByShape.template311, [
       (EN.Certificate.SharedKeys.v24526,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v24951,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 68), (blockIndex 175), ByShape.mark68, ByShape.mark175, ByShape.template311, [
       (EN.Certificate.SharedKeys.v24531,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove367),
       (EN.Certificate.SharedKeys.v24959,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 68), (blockIndex 176), ByShape.mark68, ByShape.mark176, ByShape.template311, [
       (EN.Certificate.SharedKeys.v24519,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v24934,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 68), (blockIndex 177), ByShape.mark68, ByShape.mark177, ByShape.template311, [
       (EN.Certificate.SharedKeys.v24534,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v24963,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 68), (blockIndex 178), ByShape.mark68, ByShape.mark178, ByShape.template311, [
       (EN.Certificate.SharedKeys.v24532,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v24960,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 68), (blockIndex 179), ByShape.mark68, ByShape.mark179, ByShape.template311, [
       (EN.Certificate.SharedKeys.v24533,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v24962,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 68), (blockIndex 180), ByShape.mark68, ByShape.mark180, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25062,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25428,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 68), (blockIndex 181), ByShape.mark68, ByShape.mark181, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25063,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25429,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 68), (blockIndex 182), ByShape.mark68, ByShape.mark182, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25056,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25430,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 68), (blockIndex 183), ByShape.mark68, ByShape.mark183, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25064,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25431,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 68), (blockIndex 184), ByShape.mark68, ByShape.mark184, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25069,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 68), (blockIndex 185), ByShape.mark68, ByShape.mark185, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25065,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25433,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 68), (blockIndex 186), ByShape.mark68, ByShape.mark186, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25066,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25434,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 68), (blockIndex 187), ByShape.mark68, ByShape.mark187, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25067,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25435,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 68), (blockIndex 188), ByShape.mark68, ByShape.mark188, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25101,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25457,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 68), (blockIndex 189), ByShape.mark68, ByShape.mark189, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25102,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25458,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 68), (blockIndex 190), ByShape.mark68, ByShape.mark190, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25095,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 68), (blockIndex 191), ByShape.mark68, ByShape.mark191, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25103,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25460,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 68), (blockIndex 192), ByShape.mark68, ByShape.mark192, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25088,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25452,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 68), (blockIndex 193), ByShape.mark68, ByShape.mark193, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25108,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25466,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 68), (blockIndex 194), ByShape.mark68, ByShape.mark194, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25462,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5184
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5216


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 195), ByShape.mark68, ByShape.mark195, ByShape.template313, [
      (EN.Certificate.SharedKeys.v25105,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
      (EN.Certificate.SharedKeys.v25463,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 68), (blockIndex 196), ByShape.mark68, ByShape.mark196, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25106,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25464,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 68), (blockIndex 197), ByShape.mark68, ByShape.mark197, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25155,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 68), (blockIndex 198), ByShape.mark68, ByShape.mark198, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22105,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25157,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 68), (blockIndex 199), ByShape.mark68, ByShape.mark199, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22084,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25156,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 68), (blockIndex 200), ByShape.mark68, ByShape.mark200, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22099,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25158,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 68), (blockIndex 201), ByShape.mark68, ByShape.mark201, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22106,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25162,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 68), (blockIndex 202), ByShape.mark68, ByShape.mark202, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22090,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25159,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 68), (blockIndex 203), ByShape.mark68, ByShape.mark203, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22102,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 68), (blockIndex 204), ByShape.mark68, ByShape.mark204, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24201,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25201,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 68), (blockIndex 205), ByShape.mark68, ByShape.mark205, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24202,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25203,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 68), (blockIndex 206), ByShape.mark68, ByShape.mark206, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24179,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25202,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 68), (blockIndex 207), ByShape.mark68, ByShape.mark207, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24203,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 68), (blockIndex 208), ByShape.mark68, ByShape.mark208, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24197,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 68), (blockIndex 209), ByShape.mark68, ByShape.mark209, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24205,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 68), (blockIndex 210), ByShape.mark68, ByShape.mark210, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24186,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25205,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 68), (blockIndex 211), ByShape.mark68, ByShape.mark211, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 68), (blockIndex 212), ByShape.mark68, ByShape.mark212, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24765,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 68), (blockIndex 213), ByShape.mark68, ByShape.mark213, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 68), (blockIndex 214), ByShape.mark68, ByShape.mark214, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 68), (blockIndex 215), ByShape.mark68, ByShape.mark215, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24767,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25365,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 68), (blockIndex 216), ByShape.mark68, ByShape.mark216, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24772,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25370,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 68), (blockIndex 217), ByShape.mark68, ByShape.mark217, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 68), (blockIndex 218), ByShape.mark68, ByShape.mark218, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24768,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 68), (blockIndex 219), ByShape.mark68, ByShape.mark219, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24770,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25369,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 68), (blockIndex 220), ByShape.mark68, ByShape.mark220, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24820,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25398,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 68), (blockIndex 221), ByShape.mark68, ByShape.mark221, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24821,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25400,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 68), (blockIndex 222), ByShape.mark68, ByShape.mark222, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25399,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 68), (blockIndex 223), ByShape.mark68, ByShape.mark223, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24822,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25401,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 68), (blockIndex 224), ByShape.mark68, ByShape.mark224, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 68), (blockIndex 225), ByShape.mark68, ByShape.mark225, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24827,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25406,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 68), (blockIndex 226), ByShape.mark68, ByShape.mark226, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24824,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25402,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5216
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5248


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 227), ByShape.mark68, ByShape.mark227, ByShape.template317, [
      (EN.Certificate.SharedKeys.v24823,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
      (EN.Certificate.SharedKeys.v25403,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 68), (blockIndex 228), ByShape.mark68, ByShape.mark228, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24825,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 68), (blockIndex 229), ByShape.mark68, ByShape.mark229, ByShape.template318, [
       (EN.Certificate.SharedKeys.v24773,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove493),
       (EN.Certificate.SharedKeys.v25380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 68), (blockIndex 230), ByShape.mark68, ByShape.mark230, ByShape.template318, [
       (EN.Certificate.SharedKeys.v24766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove493),
       (EN.Certificate.SharedKeys.v25364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 68), (blockIndex 231), ByShape.mark68, ByShape.mark231, ByShape.template318, [
       (EN.Certificate.SharedKeys.v24758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove493),
       (EN.Certificate.SharedKeys.v25373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 68), (blockIndex 232), ByShape.mark68, ByShape.mark232, ByShape.template318, [
       (EN.Certificate.SharedKeys.v24774,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove493),
       (EN.Certificate.SharedKeys.v25381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 68), (blockIndex 233), ByShape.mark68, ByShape.mark233, ByShape.template318, [
       (EN.Certificate.SharedKeys.v24779,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove493),
       (EN.Certificate.SharedKeys.v25384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 68), (blockIndex 234), ByShape.mark68, ByShape.mark234, ByShape.template318, [
       (EN.Certificate.SharedKeys.v24776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove493),
       (EN.Certificate.SharedKeys.v25376,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 68), (blockIndex 235), ByShape.mark68, ByShape.mark235, ByShape.template318, [
       (EN.Certificate.SharedKeys.v24775,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove493),
       (EN.Certificate.SharedKeys.v25368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 68), (blockIndex 236), ByShape.mark68, ByShape.mark236, ByShape.template318, [
       (EN.Certificate.SharedKeys.v24777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove493),
       (EN.Certificate.SharedKeys.v25383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 68), (blockIndex 237), ByShape.mark68, ByShape.mark237, ByShape.template319, [
       (EN.Certificate.SharedKeys.v24828,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v25416,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 238), ByShape.mark68, ByShape.mark238, ByShape.template319, [
       (EN.Certificate.SharedKeys.v24821,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v25400,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 239), ByShape.mark68, ByShape.mark239, ByShape.template319, [
       (EN.Certificate.SharedKeys.v24813,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v25409,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 240), ByShape.mark68, ByShape.mark240, ByShape.template319, [
       (EN.Certificate.SharedKeys.v24829,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v25417,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 241), ByShape.mark68, ByShape.mark241, ByShape.template319, [
       (EN.Certificate.SharedKeys.v24804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v25395,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 242), ByShape.mark68, ByShape.mark242, ByShape.template319, [
       (EN.Certificate.SharedKeys.v24834,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v25420,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 243), ByShape.mark68, ByShape.mark243, ByShape.template319, [
       (EN.Certificate.SharedKeys.v24831,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v25412,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 68), (blockIndex 244), ByShape.mark68, ByShape.mark244, ByShape.template319, [
       (EN.Certificate.SharedKeys.v24830,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v25404,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 68), (blockIndex 245), ByShape.mark68, ByShape.mark245, ByShape.template319, [
       (EN.Certificate.SharedKeys.v24832,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v25419,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 246), ByShape.mark68, ByShape.mark246, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25318,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25517,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 68), (blockIndex 247), ByShape.mark68, ByShape.mark247, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25319,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25518,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 68), (blockIndex 248), ByShape.mark68, ByShape.mark248, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25311,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25513,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 68), (blockIndex 249), ByShape.mark68, ByShape.mark249, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25320,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25519,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 68), (blockIndex 250), ByShape.mark68, ByShape.mark250, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25325,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25521,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 68), (blockIndex 251), ByShape.mark68, ByShape.mark251, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25321,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25494,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 68), (blockIndex 252), ByShape.mark68, ByShape.mark252, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25322,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25495,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1010)]⟩,
     ⟨(blockIndex 68), (blockIndex 253), ByShape.mark68, ByShape.mark253, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25314,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v25485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 68), (blockIndex 254), ByShape.mark68, ByShape.mark254, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25323,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25508,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 68), (blockIndex 255), ByShape.mark68, ByShape.mark255, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 68), (blockIndex 256), ByShape.mark68, ByShape.mark256, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 68), (blockIndex 257), ByShape.mark68, ByShape.mark257, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25340,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25571,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 68), (blockIndex 258), ByShape.mark68, ByShape.mark258, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5248
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5280


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 259), ByShape.mark68, ByShape.mark259, ByShape.template321, [
      (EN.Certificate.SharedKeys.v25335,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
      (EN.Certificate.SharedKeys.v25534,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 68), (blockIndex 260), ByShape.mark68, ByShape.mark260, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25354,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 68), (blockIndex 261), ByShape.mark68, ByShape.mark261, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25552,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 68), (blockIndex 262), ByShape.mark68, ByShape.mark262, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25351,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25553,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 68), (blockIndex 263), ByShape.mark68, ByShape.mark263, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25343,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v25543,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 68), (blockIndex 264), ByShape.mark68, ByShape.mark264, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25566,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 71), (blockIndex 71), ByShape.mark71, ByShape.mark71, ByShape.template270, [
       (EN.Certificate.SharedKeys.v00946,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 71), (blockIndex 72), ByShape.mark71, ByShape.mark72, ByShape.template271, [
       (EN.Certificate.SharedKeys.v04755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 71), (blockIndex 73), ByShape.mark71, ByShape.mark73, ByShape.template270, [
       (EN.Certificate.SharedKeys.v00959,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 71), (blockIndex 74), ByShape.mark71, ByShape.mark74, ByShape.template271, [
       (EN.Certificate.SharedKeys.v04768,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 71), (blockIndex 75), ByShape.mark71, ByShape.mark75, ByShape.template270, [
       (EN.Certificate.SharedKeys.v00974,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 71), (blockIndex 76), ByShape.mark71, ByShape.mark76, ByShape.template271, [
       (EN.Certificate.SharedKeys.v04780,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 71), (blockIndex 77), ByShape.mark71, ByShape.mark77, ByShape.template271, [
       (EN.Certificate.SharedKeys.v04774,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 71), (blockIndex 78), ByShape.mark71, ByShape.mark78, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04861,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 71), (blockIndex 80), ByShape.mark71, ByShape.mark80, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04856,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 71), (blockIndex 81), ByShape.mark71, ByShape.mark81, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04872,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 71), (blockIndex 82), ByShape.mark71, ByShape.mark82, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 71), (blockIndex 83), ByShape.mark71, ByShape.mark83, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 71), (blockIndex 84), ByShape.mark71, ByShape.mark84, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 71), (blockIndex 85), ByShape.mark71, ByShape.mark85, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05500,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 71), (blockIndex 86), ByShape.mark71, ByShape.mark86, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05549,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 71), (blockIndex 87), ByShape.mark71, ByShape.mark87, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05542,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 71), (blockIndex 88), ByShape.mark71, ByShape.mark88, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05556,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 71), (blockIndex 89), ByShape.mark71, ByShape.mark89, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 71), (blockIndex 90), ByShape.mark71, ByShape.mark90, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 71), (blockIndex 91), ByShape.mark71, ByShape.mark91, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 71), (blockIndex 92), ByShape.mark71, ByShape.mark92, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 71), (blockIndex 93), ByShape.mark71, ByShape.mark93, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05749,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 71), (blockIndex 94), ByShape.mark71, ByShape.mark94, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 71), (blockIndex 95), ByShape.mark71, ByShape.mark95, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 71), (blockIndex 96), ByShape.mark71, ByShape.mark96, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 71), (blockIndex 97), ByShape.mark71, ByShape.mark97, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5280
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5312


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 98), ByShape.mark71, ByShape.mark98, ByShape.template274, [
      (EN.Certificate.SharedKeys.v05762,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 71), (blockIndex 99), ByShape.mark71, ByShape.mark99, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 71), (blockIndex 115), ByShape.mark71, ByShape.mark115, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06670,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 71), (blockIndex 117), ByShape.mark71, ByShape.mark117, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 71), (blockIndex 118), ByShape.mark71, ByShape.mark118, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06718,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 71), (blockIndex 119), ByShape.mark71, ByShape.mark119, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06737,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 71), (blockIndex 120), ByShape.mark71, ByShape.mark120, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06724,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 71), (blockIndex 122), ByShape.mark71, ByShape.mark122, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06731,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 71), (blockIndex 123), ByShape.mark71, ByShape.mark123, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 71), (blockIndex 125), ByShape.mark71, ByShape.mark125, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06912,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 71), (blockIndex 126), ByShape.mark71, ByShape.mark126, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06918,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 71), (blockIndex 127), ByShape.mark71, ByShape.mark127, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 71), (blockIndex 128), ByShape.mark71, ByShape.mark128, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06937,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 71), (blockIndex 129), ByShape.mark71, ByShape.mark129, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06924,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 71), (blockIndex 131), ByShape.mark71, ByShape.mark131, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06931,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 71), (blockIndex 136), ByShape.mark71, ByShape.mark136, ByShape.template279, [
       (EN.Certificate.SharedKeys.v00945,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 71), (blockIndex 137), ByShape.mark71, ByShape.mark137, ByShape.template280, [
       (EN.Certificate.SharedKeys.v04817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 71), (blockIndex 138), ByShape.mark71, ByShape.mark138, ByShape.template279, [
       (EN.Certificate.SharedKeys.v00960,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 71), (blockIndex 139), ByShape.mark71, ByShape.mark139, ByShape.template280, [
       (EN.Certificate.SharedKeys.v04765,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 71), (blockIndex 140), ByShape.mark71, ByShape.mark140, ByShape.template279, [
       (EN.Certificate.SharedKeys.v00973,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 71), (blockIndex 141), ByShape.mark71, ByShape.mark141, ByShape.template280, [
       (EN.Certificate.SharedKeys.v04829,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 71), (blockIndex 142), ByShape.mark71, ByShape.mark142, ByShape.template280, [
       (EN.Certificate.SharedKeys.v04823,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 71), (blockIndex 143), ByShape.mark71, ByShape.mark143, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 71), (blockIndex 145), ByShape.mark71, ByShape.mark145, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04887,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 71), (blockIndex 146), ByShape.mark71, ByShape.mark146, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 71), (blockIndex 147), ByShape.mark71, ByShape.mark147, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 71), (blockIndex 148), ByShape.mark71, ByShape.mark148, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04891,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 71), (blockIndex 149), ByShape.mark71, ByShape.mark149, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04891,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 71), (blockIndex 150), ByShape.mark71, ByShape.mark150, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05512,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 71), (blockIndex 151), ByShape.mark71, ByShape.mark151, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 71), (blockIndex 152), ByShape.mark71, ByShape.mark152, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 71), (blockIndex 153), ByShape.mark71, ByShape.mark153, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05554,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5312
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5344


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 154), ByShape.mark71, ByShape.mark154, ByShape.template282, [
      (EN.Certificate.SharedKeys.v05631,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 71), (blockIndex 155), ByShape.mark71, ByShape.mark155, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05624,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 71), (blockIndex 156), ByShape.mark71, ByShape.mark156, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05638,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 71), (blockIndex 157), ByShape.mark71, ByShape.mark157, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 71), (blockIndex 158), ByShape.mark71, ByShape.mark158, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05753,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 71), (blockIndex 159), ByShape.mark71, ByShape.mark159, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05781,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 71), (blockIndex 160), ByShape.mark71, ByShape.mark160, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05753,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 71), (blockIndex 161), ByShape.mark71, ByShape.mark161, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 71), (blockIndex 162), ByShape.mark71, ByShape.mark162, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05791,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 71), (blockIndex 163), ByShape.mark71, ByShape.mark163, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05786,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 71), (blockIndex 164), ByShape.mark71, ByShape.mark164, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05791,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 71), (blockIndex 180), ByShape.mark71, ByShape.mark180, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06676,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 71), (blockIndex 182), ByShape.mark71, ByShape.mark182, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 71), (blockIndex 183), ByShape.mark71, ByShape.mark183, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 71), (blockIndex 184), ByShape.mark71, ByShape.mark184, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 71), (blockIndex 185), ByShape.mark71, ByShape.mark185, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06748,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 71), (blockIndex 187), ByShape.mark71, ByShape.mark187, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 71), (blockIndex 188), ByShape.mark71, ByShape.mark188, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06876,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 71), (blockIndex 190), ByShape.mark71, ByShape.mark190, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06942,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 71), (blockIndex 191), ByShape.mark71, ByShape.mark191, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06917,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 71), (blockIndex 192), ByShape.mark71, ByShape.mark192, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06831,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 71), (blockIndex 193), ByShape.mark71, ByShape.mark193, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06961,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 71), (blockIndex 194), ByShape.mark71, ByShape.mark194, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06948,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 71), (blockIndex 196), ByShape.mark71, ByShape.mark196, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06955,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 71), (blockIndex 197), ByShape.mark71, ByShape.mark197, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07228,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 71), (blockIndex 199), ByShape.mark71, ByShape.mark199, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07248,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 71), (blockIndex 200), ByShape.mark71, ByShape.mark200, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07253,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 71), (blockIndex 201), ByShape.mark71, ByShape.mark201, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07271,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 71), (blockIndex 202), ByShape.mark71, ByShape.mark202, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07259,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 71), (blockIndex 203), ByShape.mark71, ByShape.mark203, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07265,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 71), (blockIndex 204), ByShape.mark71, ByShape.mark204, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07338,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 71), (blockIndex 206), ByShape.mark71, ByShape.mark206, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5344
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5376


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 207), ByShape.mark71, ByShape.mark207, ByShape.template289, [
      (EN.Certificate.SharedKeys.v07363,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 71), (blockIndex 208), ByShape.mark71, ByShape.mark208, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 71), (blockIndex 209), ByShape.mark71, ByShape.mark209, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 71), (blockIndex 210), ByShape.mark71, ByShape.mark210, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07369,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 71), (blockIndex 211), ByShape.mark71, ByShape.mark211, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07375,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 71), (blockIndex 212), ByShape.mark71, ByShape.mark212, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07725,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 71), (blockIndex 213), ByShape.mark71, ByShape.mark213, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 71), (blockIndex 214), ByShape.mark71, ByShape.mark214, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07783,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 71), (blockIndex 215), ByShape.mark71, ByShape.mark215, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07789,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 71), (blockIndex 216), ByShape.mark71, ByShape.mark216, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 71), (blockIndex 217), ByShape.mark71, ByShape.mark217, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 71), (blockIndex 218), ByShape.mark71, ByShape.mark218, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 71), (blockIndex 219), ByShape.mark71, ByShape.mark219, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 71), (blockIndex 220), ByShape.mark71, ByShape.mark220, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07925,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 71), (blockIndex 221), ByShape.mark71, ByShape.mark221, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07957,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 71), (blockIndex 222), ByShape.mark71, ByShape.mark222, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07983,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 71), (blockIndex 223), ByShape.mark71, ByShape.mark223, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 71), (blockIndex 224), ByShape.mark71, ByShape.mark224, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07887,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 71), (blockIndex 225), ByShape.mark71, ByShape.mark225, ByShape.template291, [
       (EN.Certificate.SharedKeys.v08017,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 71), (blockIndex 226), ByShape.mark71, ByShape.mark226, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 71), (blockIndex 227), ByShape.mark71, ByShape.mark227, ByShape.template291, [
       (EN.Certificate.SharedKeys.v08003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 71), (blockIndex 228), ByShape.mark71, ByShape.mark228, ByShape.template291, [
       (EN.Certificate.SharedKeys.v08010,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 71), (blockIndex 246), ByShape.mark71, ByShape.mark246, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 71), (blockIndex 248), ByShape.mark71, ByShape.mark248, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08109,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 71), (blockIndex 249), ByShape.mark71, ByShape.mark249, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08114,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 71), (blockIndex 250), ByShape.mark71, ByShape.mark250, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08129,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 71), (blockIndex 251), ByShape.mark71, ByShape.mark251, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08096,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove92)]⟩,
     ⟨(blockIndex 71), (blockIndex 253), ByShape.mark71, ByShape.mark253, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08120,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 71), (blockIndex 254), ByShape.mark71, ByShape.mark254, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08124,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove93)]⟩,
     ⟨(blockIndex 71), (blockIndex 255), ByShape.mark71, ByShape.mark255, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08170,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 71), (blockIndex 257), ByShape.mark71, ByShape.mark257, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08199,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 71), (blockIndex 258), ByShape.mark71, ByShape.mark258, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5376
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5408


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 259), ByShape.mark71, ByShape.mark259, ByShape.template295, [
      (EN.Certificate.SharedKeys.v08149,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 71), (blockIndex 260), ByShape.mark71, ByShape.mark260, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08219,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 71), (blockIndex 261), ByShape.mark71, ByShape.mark261, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08186,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove98)]⟩,
     ⟨(blockIndex 71), (blockIndex 263), ByShape.mark71, ByShape.mark263, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08210,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 71), (blockIndex 264), ByShape.mark71, ByShape.mark264, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08214,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove99)]⟩,
     ⟨(blockIndex 72), (blockIndex 72), ByShape.mark72, ByShape.mark72, ByShape.template296, [
       (EN.Certificate.SharedKeys.v16398,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v21692,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 72), (blockIndex 73), ByShape.mark72, ByShape.mark73, ByShape.template297, [
       (EN.Certificate.SharedKeys.v04768,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 72), (blockIndex 74), ByShape.mark72, ByShape.mark74, ByShape.template296, [
       (EN.Certificate.SharedKeys.v16401,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v21693,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 72), (blockIndex 75), ByShape.mark72, ByShape.mark75, ByShape.template297, [
       (EN.Certificate.SharedKeys.v04780,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 72), (blockIndex 76), ByShape.mark72, ByShape.mark76, ByShape.template296, [
       (EN.Certificate.SharedKeys.v16402,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v21694,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 72), (blockIndex 77), ByShape.mark72, ByShape.mark77, ByShape.template296, [
       (EN.Certificate.SharedKeys.v16399,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v21695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 72), (blockIndex 78), ByShape.mark72, ByShape.mark78, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16745,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 72), (blockIndex 80), ByShape.mark72, ByShape.mark80, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16744,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 72), (blockIndex 81), ByShape.mark72, ByShape.mark81, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16747,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 72), (blockIndex 82), ByShape.mark72, ByShape.mark82, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21716,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 72), (blockIndex 83), ByShape.mark72, ByShape.mark83, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16750,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21718,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 72), (blockIndex 84), ByShape.mark72, ByShape.mark84, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16748,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21719,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 72), (blockIndex 85), ByShape.mark72, ByShape.mark85, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18020,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 72), (blockIndex 86), ByShape.mark72, ByShape.mark86, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18021,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22191,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 72), (blockIndex 87), ByShape.mark72, ByShape.mark87, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22190,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 72), (blockIndex 88), ByShape.mark72, ByShape.mark88, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18022,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 72), (blockIndex 89), ByShape.mark72, ByShape.mark89, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18026,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22194,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 72), (blockIndex 90), ByShape.mark72, ByShape.mark90, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18025,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 72), (blockIndex 91), ByShape.mark72, ByShape.mark91, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18023,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22195,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 72), (blockIndex 92), ByShape.mark72, ByShape.mark92, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18156,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22273,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 72), (blockIndex 93), ByShape.mark72, ByShape.mark93, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18158,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22291,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 72), (blockIndex 94), ByShape.mark72, ByShape.mark94, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18155,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22290,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 72), (blockIndex 95), ByShape.mark72, ByShape.mark95, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18159,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22292,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 72), (blockIndex 96), ByShape.mark72, ByShape.mark96, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18157,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22282,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 72), (blockIndex 97), ByShape.mark72, ByShape.mark97, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22294,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 72), (blockIndex 98), ByShape.mark72, ByShape.mark98, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18162,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22293,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 72), (blockIndex 99), ByShape.mark72, ByShape.mark99, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22295,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5408
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5440


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 115), ByShape.mark72, ByShape.mark115, ByShape.template303, [
      (EN.Certificate.SharedKeys.v21928,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
      (EN.Certificate.SharedKeys.v24326,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 72), (blockIndex 117), ByShape.mark72, ByShape.mark117, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21927,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24325,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 72), (blockIndex 118), ByShape.mark72, ByShape.mark118, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21929,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24327,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 72), (blockIndex 119), ByShape.mark72, ByShape.mark119, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21933,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24332,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 72), (blockIndex 120), ByShape.mark72, ByShape.mark120, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21932,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 72), (blockIndex 122), ByShape.mark72, ByShape.mark122, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21930,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24328,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 72), (blockIndex 123), ByShape.mark72, ByShape.mark123, ByShape.template304, [
       (EN.Certificate.SharedKeys.v21991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24374,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 72), (blockIndex 125), ByShape.mark72, ByShape.mark125, ByShape.template304, [
       (EN.Certificate.SharedKeys.v21989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 72), (blockIndex 126), ByShape.mark72, ByShape.mark126, ByShape.template304, [
       (EN.Certificate.SharedKeys.v21992,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24375,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 72), (blockIndex 127), ByShape.mark72, ByShape.mark127, ByShape.template304, [
       (EN.Certificate.SharedKeys.v21990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24365,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 72), (blockIndex 128), ByShape.mark72, ByShape.mark128, ByShape.template304, [
       (EN.Certificate.SharedKeys.v21996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 72), (blockIndex 129), ByShape.mark72, ByShape.mark129, ByShape.template304, [
       (EN.Certificate.SharedKeys.v21995,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24377,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 72), (blockIndex 131), ByShape.mark72, ByShape.mark131, ByShape.template304, [
       (EN.Certificate.SharedKeys.v21993,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24376,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 72), (blockIndex 136), ByShape.mark72, ByShape.mark136, ByShape.template306, [
       (EN.Certificate.SharedKeys.v04752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 72), (blockIndex 137), ByShape.mark72, ByShape.mark137, ByShape.template305, [
       (EN.Certificate.SharedKeys.v21752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v24549,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 72), (blockIndex 139), ByShape.mark72, ByShape.mark139, ByShape.template305, [
       (EN.Certificate.SharedKeys.v21754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v24550,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 72), (blockIndex 140), ByShape.mark72, ByShape.mark140, ByShape.template306, [
       (EN.Certificate.SharedKeys.v04777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 72), (blockIndex 141), ByShape.mark72, ByShape.mark141, ByShape.template305, [
       (EN.Certificate.SharedKeys.v21757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v24554,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 72), (blockIndex 142), ByShape.mark72, ByShape.mark142, ByShape.template305, [
       (EN.Certificate.SharedKeys.v21755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v24552,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 72), (blockIndex 143), ByShape.mark72, ByShape.mark143, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24134,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove333),
       (EN.Certificate.SharedKeys.v24572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 72), (blockIndex 145), ByShape.mark72, ByShape.mark145, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24132,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove335),
       (EN.Certificate.SharedKeys.v24578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 72), (blockIndex 146), ByShape.mark72, ByShape.mark146, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24134,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove335),
       (EN.Certificate.SharedKeys.v24579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 72), (blockIndex 147), ByShape.mark72, ByShape.mark147, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24134,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v24564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 72), (blockIndex 148), ByShape.mark72, ByShape.mark148, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24135,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove333),
       (EN.Certificate.SharedKeys.v24583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 72), (blockIndex 149), ByShape.mark72, ByShape.mark149, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24135,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove335),
       (EN.Certificate.SharedKeys.v24581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 72), (blockIndex 150), ByShape.mark72, ByShape.mark150, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24481,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24887,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 72), (blockIndex 151), ByShape.mark72, ByShape.mark151, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24490,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24896,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 72), (blockIndex 152), ByShape.mark72, ByShape.mark152, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24488,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24895,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 72), (blockIndex 153), ByShape.mark72, ByShape.mark153, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24489,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24897,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 72), (blockIndex 154), ByShape.mark72, ByShape.mark154, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24901,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 72), (blockIndex 155), ByShape.mark72, ByShape.mark155, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24491,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24898,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 72), (blockIndex 156), ByShape.mark72, ByShape.mark156, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24900,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5440
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5472


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 157), ByShape.mark72, ByShape.mark157, ByShape.template309, [
      (EN.Certificate.SharedKeys.v24518,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
      (EN.Certificate.SharedKeys.v24942,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 72), (blockIndex 158), ByShape.mark72, ByShape.mark158, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24526,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove352),
       (EN.Certificate.SharedKeys.v24951,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 72), (blockIndex 159), ByShape.mark72, ByShape.mark159, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24525,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24950,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 72), (blockIndex 160), ByShape.mark72, ByShape.mark160, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24526,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24952,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 72), (blockIndex 161), ByShape.mark72, ByShape.mark161, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24518,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove352),
       (EN.Certificate.SharedKeys.v24933,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 72), (blockIndex 162), ByShape.mark72, ByShape.mark162, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24528,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24956,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 72), (blockIndex 163), ByShape.mark72, ByShape.mark163, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24527,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24953,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 72), (blockIndex 164), ByShape.mark72, ByShape.mark164, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24528,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove352),
       (EN.Certificate.SharedKeys.v24955,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 72), (blockIndex 180), ByShape.mark72, ByShape.mark180, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25056,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25430,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 72), (blockIndex 182), ByShape.mark72, ByShape.mark182, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25055,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 72), (blockIndex 183), ByShape.mark72, ByShape.mark183, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25057,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 72), (blockIndex 184), ByShape.mark72, ByShape.mark184, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25061,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 72), (blockIndex 185), ByShape.mark72, ByShape.mark185, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25058,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25432,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 72), (blockIndex 187), ByShape.mark72, ByShape.mark187, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25059,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25441,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 72), (blockIndex 188), ByShape.mark72, ByShape.mark188, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25095,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 72), (blockIndex 190), ByShape.mark72, ByShape.mark190, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25094,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25467,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 72), (blockIndex 191), ByShape.mark72, ByShape.mark191, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25096,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25468,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 72), (blockIndex 192), ByShape.mark72, ByShape.mark192, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25087,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25453,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 72), (blockIndex 193), ByShape.mark72, ByShape.mark193, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25100,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25472,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 72), (blockIndex 194), ByShape.mark72, ByShape.mark194, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25097,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25461,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 72), (blockIndex 196), ByShape.mark72, ByShape.mark196, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25098,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25470,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 72), (blockIndex 197), ByShape.mark72, ByShape.mark197, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22084,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25156,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 72), (blockIndex 199), ByShape.mark72, ByShape.mark199, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22079,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25164,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 72), (blockIndex 200), ByShape.mark72, ByShape.mark200, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22082,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25165,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 72), (blockIndex 201), ByShape.mark72, ByShape.mark201, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22085,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 72), (blockIndex 202), ByShape.mark72, ByShape.mark202, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 72), (blockIndex 203), ByShape.mark72, ByShape.mark203, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22083,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 72), (blockIndex 204), ByShape.mark72, ByShape.mark204, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24179,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25202,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 72), (blockIndex 206), ByShape.mark72, ByShape.mark206, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25210,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 72), (blockIndex 207), ByShape.mark72, ByShape.mark207, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25211,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 72), (blockIndex 208), ByShape.mark72, ByShape.mark208, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24178,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25194,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 72), (blockIndex 209), ByShape.mark72, ByShape.mark209, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25215,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5472
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5504


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 210), ByShape.mark72, ByShape.mark210, ByShape.template315, [
      (EN.Certificate.SharedKeys.v24176,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
      (EN.Certificate.SharedKeys.v25212,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 72), (blockIndex 211), ByShape.mark72, ByShape.mark211, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25214,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 72), (blockIndex 212), ByShape.mark72, ByShape.mark212, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 72), (blockIndex 213), ByShape.mark72, ByShape.mark213, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 72), (blockIndex 214), ByShape.mark72, ByShape.mark214, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25372,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 72), (blockIndex 215), ByShape.mark72, ByShape.mark215, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25374,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 72), (blockIndex 216), ByShape.mark72, ByShape.mark216, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25378,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 72), (blockIndex 217), ByShape.mark72, ByShape.mark217, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25375,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 72), (blockIndex 218), ByShape.mark72, ByShape.mark218, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24760,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 72), (blockIndex 219), ByShape.mark72, ByShape.mark219, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25377,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 72), (blockIndex 220), ByShape.mark72, ByShape.mark220, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25399,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 72), (blockIndex 221), ByShape.mark72, ByShape.mark221, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24813,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25409,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 72), (blockIndex 222), ByShape.mark72, ByShape.mark222, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24811,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25408,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 72), (blockIndex 223), ByShape.mark72, ByShape.mark223, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24814,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25410,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 72), (blockIndex 224), ByShape.mark72, ByShape.mark224, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24802,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25394,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 72), (blockIndex 225), ByShape.mark72, ByShape.mark225, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25414,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 72), (blockIndex 226), ByShape.mark72, ByShape.mark226, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24816,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25411,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 72), (blockIndex 227), ByShape.mark72, ByShape.mark227, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25402,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 72), (blockIndex 228), ByShape.mark72, ByShape.mark228, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25413,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 72), (blockIndex 246), ByShape.mark72, ByShape.mark246, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25311,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25513,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 72), (blockIndex 248), ByShape.mark72, ByShape.mark248, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25512,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 72), (blockIndex 249), ByShape.mark72, ByShape.mark249, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25312,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25514,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 72), (blockIndex 250), ByShape.mark72, ByShape.mark250, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25516,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 72), (blockIndex 251), ByShape.mark72, ByShape.mark251, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25314,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 72), (blockIndex 253), ByShape.mark72, ByShape.mark253, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25313,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25484,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 72), (blockIndex 254), ByShape.mark72, ByShape.mark254, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25315,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25507,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 72), (blockIndex 255), ByShape.mark72, ByShape.mark255, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25340,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25571,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 72), (blockIndex 257), ByShape.mark72, ByShape.mark257, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25339,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 72), (blockIndex 258), ByShape.mark72, ByShape.mark258, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25341,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 72), (blockIndex 259), ByShape.mark72, ByShape.mark259, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25334,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25533,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 72), (blockIndex 260), ByShape.mark72, ByShape.mark260, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25574,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 72), (blockIndex 261), ByShape.mark72, ByShape.mark261, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25343,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25551,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5504
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5536


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 263), ByShape.mark72, ByShape.mark263, ByShape.template321, [
      (EN.Certificate.SharedKeys.v25342,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
      (EN.Certificate.SharedKeys.v25542,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 72), (blockIndex 264), ByShape.mark72, ByShape.mark264, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25344,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25565,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 73), (blockIndex 73), ByShape.mark73, ByShape.mark73, ByShape.template270, [
       (EN.Certificate.SharedKeys.v00943,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 73), (blockIndex 74), ByShape.mark73, ByShape.mark74, ByShape.template271, [
       (EN.Certificate.SharedKeys.v04820,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 73), (blockIndex 75), ByShape.mark73, ByShape.mark75, ByShape.template270, [
       (EN.Certificate.SharedKeys.v00971,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 73), (blockIndex 76), ByShape.mark73, ByShape.mark76, ByShape.template271, [
       (EN.Certificate.SharedKeys.v04832,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 73), (blockIndex 77), ByShape.mark73, ByShape.mark77, ByShape.template271, [
       (EN.Certificate.SharedKeys.v04826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 73), (blockIndex 78), ByShape.mark73, ByShape.mark78, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04871,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 73), (blockIndex 80), ByShape.mark73, ByShape.mark80, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04872,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 73), (blockIndex 81), ByShape.mark73, ByShape.mark81, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04888,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 73), (blockIndex 82), ByShape.mark73, ByShape.mark82, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 73), (blockIndex 83), ByShape.mark73, ByShape.mark83, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04893,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 73), (blockIndex 84), ByShape.mark73, ByShape.mark84, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04892,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 73), (blockIndex 85), ByShape.mark73, ByShape.mark85, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05514,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 73), (blockIndex 86), ByShape.mark73, ByShape.mark86, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05591,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 73), (blockIndex 87), ByShape.mark73, ByShape.mark87, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05556,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 73), (blockIndex 88), ByShape.mark73, ByShape.mark88, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 73), (blockIndex 89), ByShape.mark73, ByShape.mark89, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05633,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 73), (blockIndex 90), ByShape.mark73, ByShape.mark90, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05626,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 73), (blockIndex 91), ByShape.mark73, ByShape.mark91, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05640,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 73), (blockIndex 92), ByShape.mark73, ByShape.mark92, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 73), (blockIndex 93), ByShape.mark73, ByShape.mark93, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 73), (blockIndex 94), ByShape.mark73, ByShape.mark94, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 73), (blockIndex 95), ByShape.mark73, ByShape.mark95, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05782,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 73), (blockIndex 96), ByShape.mark73, ByShape.mark96, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 73), (blockIndex 97), ByShape.mark73, ByShape.mark97, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 73), (blockIndex 98), ByShape.mark73, ByShape.mark98, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05787,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 73), (blockIndex 99), ByShape.mark73, ByShape.mark99, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05792,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 73), (blockIndex 115), ByShape.mark73, ByShape.mark115, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06677,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 73), (blockIndex 117), ByShape.mark73, ByShape.mark117, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06718,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 73), (blockIndex 118), ByShape.mark73, ByShape.mark118, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 73), (blockIndex 119), ByShape.mark73, ByShape.mark119, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5536
end
end
end

/- ENReplay.Batches.ProofsBlock316.B0024 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5568


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 120), ByShape.mark73, ByShape.mark120, ByShape.template277, [
      (EN.Certificate.SharedKeys.v06749,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 73), (blockIndex 122), ByShape.mark73, ByShape.mark122, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 73), (blockIndex 123), ByShape.mark73, ByShape.mark123, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06877,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 73), (blockIndex 125), ByShape.mark73, ByShape.mark125, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06918,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 73), (blockIndex 126), ByShape.mark73, ByShape.mark126, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06943,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 73), (blockIndex 127), ByShape.mark73, ByShape.mark127, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06832,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 73), (blockIndex 128), ByShape.mark73, ByShape.mark128, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06962,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 73), (blockIndex 129), ByShape.mark73, ByShape.mark129, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06949,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 73), (blockIndex 131), ByShape.mark73, ByShape.mark131, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06956,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 73), (blockIndex 136), ByShape.mark73, ByShape.mark136, ByShape.template279, [
       (EN.Certificate.SharedKeys.v00960,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 73), (blockIndex 137), ByShape.mark73, ByShape.mark137, ByShape.template280, [
       (EN.Certificate.SharedKeys.v04765,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 73), (blockIndex 140), ByShape.mark73, ByShape.mark140, ByShape.template279, [
       (EN.Certificate.SharedKeys.v00973,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 73), (blockIndex 141), ByShape.mark73, ByShape.mark141, ByShape.template280, [
       (EN.Certificate.SharedKeys.v04777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 73), (blockIndex 142), ByShape.mark73, ByShape.mark142, ByShape.template280, [
       (EN.Certificate.SharedKeys.v04771,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 73), (blockIndex 143), ByShape.mark73, ByShape.mark143, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04859,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 73), (blockIndex 145), ByShape.mark73, ByShape.mark145, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 73), (blockIndex 146), ByShape.mark73, ByShape.mark146, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04853,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 73), (blockIndex 147), ByShape.mark73, ByShape.mark147, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04864,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 73), (blockIndex 148), ByShape.mark73, ByShape.mark148, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 73), (blockIndex 149), ByShape.mark73, ByShape.mark149, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 73), (blockIndex 150), ByShape.mark73, ByShape.mark150, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 73), (blockIndex 151), ByShape.mark73, ByShape.mark151, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05547,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 73), (blockIndex 152), ByShape.mark73, ByShape.mark152, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05554,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 73), (blockIndex 153), ByShape.mark73, ByShape.mark153, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05540,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 73), (blockIndex 154), ByShape.mark73, ByShape.mark154, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 73), (blockIndex 155), ByShape.mark73, ByShape.mark155, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05561,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 73), (blockIndex 156), ByShape.mark73, ByShape.mark156, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 73), (blockIndex 157), ByShape.mark73, ByShape.mark157, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 73), (blockIndex 158), ByShape.mark73, ByShape.mark158, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05748,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 73), (blockIndex 159), ByShape.mark73, ByShape.mark159, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05753,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 73), (blockIndex 160), ByShape.mark73, ByShape.mark160, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05741,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 73), (blockIndex 161), ByShape.mark73, ByShape.mark161, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05706,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove67)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5568
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5600


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 162), ByShape.mark73, ByShape.mark162, ByShape.template283, [
      (EN.Certificate.SharedKeys.v05767,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 73), (blockIndex 163), ByShape.mark73, ByShape.mark163, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05760,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 73), (blockIndex 164), ByShape.mark73, ByShape.mark164, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05774,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 73), (blockIndex 180), ByShape.mark73, ByShape.mark180, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06669,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 73), (blockIndex 182), ByShape.mark73, ByShape.mark182, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 73), (blockIndex 183), ByShape.mark73, ByShape.mark183, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 73), (blockIndex 184), ByShape.mark73, ByShape.mark184, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06736,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 73), (blockIndex 185), ByShape.mark73, ByShape.mark185, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06723,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 73), (blockIndex 187), ByShape.mark73, ByShape.mark187, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06730,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 73), (blockIndex 188), ByShape.mark73, ByShape.mark188, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 73), (blockIndex 190), ByShape.mark73, ByShape.mark190, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06917,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 73), (blockIndex 191), ByShape.mark73, ByShape.mark191, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 73), (blockIndex 192), ByShape.mark73, ByShape.mark192, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06825,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 73), (blockIndex 193), ByShape.mark73, ByShape.mark193, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06936,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 73), (blockIndex 194), ByShape.mark73, ByShape.mark194, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06923,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 73), (blockIndex 196), ByShape.mark73, ByShape.mark196, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06930,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 73), (blockIndex 197), ByShape.mark73, ByShape.mark197, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07227,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 73), (blockIndex 199), ByShape.mark73, ByShape.mark199, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07253,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 73), (blockIndex 200), ByShape.mark73, ByShape.mark200, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07247,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 73), (blockIndex 201), ByShape.mark73, ByShape.mark201, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07270,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 73), (blockIndex 202), ByShape.mark73, ByShape.mark202, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07264,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 73), (blockIndex 203), ByShape.mark73, ByShape.mark203, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07258,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 73), (blockIndex 204), ByShape.mark73, ByShape.mark204, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07337,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 73), (blockIndex 206), ByShape.mark73, ByShape.mark206, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 73), (blockIndex 207), ByShape.mark73, ByShape.mark207, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 73), (blockIndex 208), ByShape.mark73, ByShape.mark208, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07309,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 73), (blockIndex 209), ByShape.mark73, ByShape.mark209, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 73), (blockIndex 210), ByShape.mark73, ByShape.mark210, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07374,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 73), (blockIndex 211), ByShape.mark73, ByShape.mark211, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 73), (blockIndex 212), ByShape.mark73, ByShape.mark212, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07724,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 73), (blockIndex 213), ByShape.mark73, ByShape.mark213, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 73), (blockIndex 214), ByShape.mark73, ByShape.mark214, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07789,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5600
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5632


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 215), ByShape.mark73, ByShape.mark215, ByShape.template290, [
      (EN.Certificate.SharedKeys.v07782,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 73), (blockIndex 216), ByShape.mark73, ByShape.mark216, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07816,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 73), (blockIndex 217), ByShape.mark73, ByShape.mark217, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 73), (blockIndex 218), ByShape.mark73, ByShape.mark218, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 73), (blockIndex 219), ByShape.mark73, ByShape.mark219, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07802,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 73), (blockIndex 220), ByShape.mark73, ByShape.mark220, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07924,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 73), (blockIndex 221), ByShape.mark73, ByShape.mark221, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07956,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 73), (blockIndex 222), ByShape.mark73, ByShape.mark222, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 73), (blockIndex 223), ByShape.mark73, ByShape.mark223, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07982,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 73), (blockIndex 224), ByShape.mark73, ByShape.mark224, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07886,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 73), (blockIndex 225), ByShape.mark73, ByShape.mark225, ByShape.template291, [
       (EN.Certificate.SharedKeys.v08016,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 73), (blockIndex 226), ByShape.mark73, ByShape.mark226, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07995,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 73), (blockIndex 227), ByShape.mark73, ByShape.mark227, ByShape.template291, [
       (EN.Certificate.SharedKeys.v08009,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 73), (blockIndex 228), ByShape.mark73, ByShape.mark228, ByShape.template291, [
       (EN.Certificate.SharedKeys.v08002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 73), (blockIndex 246), ByShape.mark73, ByShape.mark246, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08079,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 73), (blockIndex 248), ByShape.mark73, ByShape.mark248, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08114,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 73), (blockIndex 249), ByShape.mark73, ByShape.mark249, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08108,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 73), (blockIndex 250), ByShape.mark73, ByShape.mark250, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08128,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 73), (blockIndex 251), ByShape.mark73, ByShape.mark251, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08095,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove93)]⟩,
     ⟨(blockIndex 73), (blockIndex 253), ByShape.mark73, ByShape.mark253, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08124,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 73), (blockIndex 254), ByShape.mark73, ByShape.mark254, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08119,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 73), (blockIndex 255), ByShape.mark73, ByShape.mark255, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 73), (blockIndex 257), ByShape.mark73, ByShape.mark257, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 73), (blockIndex 258), ByShape.mark73, ByShape.mark258, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08198,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 73), (blockIndex 259), ByShape.mark73, ByShape.mark259, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08148,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 73), (blockIndex 260), ByShape.mark73, ByShape.mark260, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08218,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 73), (blockIndex 261), ByShape.mark73, ByShape.mark261, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08185,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove99)]⟩,
     ⟨(blockIndex 73), (blockIndex 263), ByShape.mark73, ByShape.mark263, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08214,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 73), (blockIndex 264), ByShape.mark73, ByShape.mark264, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08209,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 74), (blockIndex 74), ByShape.mark74, ByShape.mark74, ByShape.template296, [
       (EN.Certificate.SharedKeys.v16412,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v21697,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 74), (blockIndex 75), ByShape.mark74, ByShape.mark75, ByShape.template297, [
       (EN.Certificate.SharedKeys.v04832,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 74), (blockIndex 76), ByShape.mark74, ByShape.mark76, ByShape.template296, [
       (EN.Certificate.SharedKeys.v16413,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v21698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove728)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5632
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5664


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 77), ByShape.mark74, ByShape.mark77, ByShape.template296, [
      (EN.Certificate.SharedKeys.v16406,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove238),
      (EN.Certificate.SharedKeys.v21699,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 74), (blockIndex 78), ByShape.mark74, ByShape.mark78, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 74), (blockIndex 80), ByShape.mark74, ByShape.mark80, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16747,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 74), (blockIndex 81), ByShape.mark74, ByShape.mark81, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 74), (blockIndex 82), ByShape.mark74, ByShape.mark82, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove731)]⟩,
     ⟨(blockIndex 74), (blockIndex 83), ByShape.mark74, ByShape.mark83, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21723,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 74), (blockIndex 84), ByShape.mark74, ByShape.mark84, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21724,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 74), (blockIndex 85), ByShape.mark74, ByShape.mark85, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18029,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22184,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 74), (blockIndex 86), ByShape.mark74, ByShape.mark86, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22199,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 74), (blockIndex 87), ByShape.mark74, ByShape.mark87, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18022,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 74), (blockIndex 88), ByShape.mark74, ByShape.mark88, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18040,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22205,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 74), (blockIndex 89), ByShape.mark74, ByShape.mark89, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 74), (blockIndex 90), ByShape.mark74, ByShape.mark90, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18043,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 74), (blockIndex 91), ByShape.mark74, ByShape.mark91, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 74), (blockIndex 92), ByShape.mark74, ByShape.mark92, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22275,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 74), (blockIndex 93), ByShape.mark74, ByShape.mark93, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22299,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 74), (blockIndex 94), ByShape.mark74, ByShape.mark94, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18159,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22292,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 74), (blockIndex 95), ByShape.mark74, ByShape.mark95, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18185,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22305,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 74), (blockIndex 96), ByShape.mark74, ByShape.mark96, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22284,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 74), (blockIndex 97), ByShape.mark74, ByShape.mark97, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18189,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22307,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 74), (blockIndex 98), ByShape.mark74, ByShape.mark98, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18188,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22306,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 74), (blockIndex 99), ByShape.mark74, ByShape.mark99, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18186,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22308,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 74), (blockIndex 115), ByShape.mark74, ByShape.mark115, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21936,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24335,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 74), (blockIndex 117), ByShape.mark74, ByShape.mark117, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21929,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24327,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 74), (blockIndex 118), ByShape.mark74, ByShape.mark118, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21942,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24342,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 74), (blockIndex 119), ByShape.mark74, ByShape.mark119, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21946,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 74), (blockIndex 120), ByShape.mark74, ByShape.mark120, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21945,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24344,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 74), (blockIndex 122), ByShape.mark74, ByShape.mark122, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21943,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24343,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 74), (blockIndex 123), ByShape.mark74, ByShape.mark123, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22006,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 74), (blockIndex 125), ByShape.mark74, ByShape.mark125, ByShape.template304, [
       (EN.Certificate.SharedKeys.v21992,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24375,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 74), (blockIndex 126), ByShape.mark74, ByShape.mark126, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24390,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 74), (blockIndex 127), ByShape.mark74, ByShape.mark127, ByShape.template304, [
       (EN.Certificate.SharedKeys.v21999,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5664
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5696


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 128), ByShape.mark74, ByShape.mark128, ByShape.template304, [
      (EN.Certificate.SharedKeys.v22016,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
      (EN.Certificate.SharedKeys.v24395,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 74), (blockIndex 129), ByShape.mark74, ByShape.mark129, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22015,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24392,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 74), (blockIndex 131), ByShape.mark74, ByShape.mark131, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22013,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24391,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 74), (blockIndex 137), ByShape.mark74, ByShape.mark137, ByShape.template305, [
       (EN.Certificate.SharedKeys.v21754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v24550,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 74), (blockIndex 140), ByShape.mark74, ByShape.mark140, ByShape.template306, [
       (EN.Certificate.SharedKeys.v04829,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 74), (blockIndex 141), ByShape.mark74, ByShape.mark141, ByShape.template305, [
       (EN.Certificate.SharedKeys.v21757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v24554,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 74), (blockIndex 142), ByShape.mark74, ByShape.mark142, ByShape.template305, [
       (EN.Certificate.SharedKeys.v21753,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v24553,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 74), (blockIndex 143), ByShape.mark74, ByShape.mark143, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24140,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove335),
       (EN.Certificate.SharedKeys.v24573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 74), (blockIndex 145), ByShape.mark74, ByShape.mark145, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24134,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove335),
       (EN.Certificate.SharedKeys.v24579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 74), (blockIndex 146), ByShape.mark74, ByShape.mark146, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24139,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove335),
       (EN.Certificate.SharedKeys.v24584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 74), (blockIndex 147), ByShape.mark74, ByShape.mark147, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24141,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove335),
       (EN.Certificate.SharedKeys.v24565,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 74), (blockIndex 148), ByShape.mark74, ByShape.mark148, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove335),
       (EN.Certificate.SharedKeys.v24588,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 74), (blockIndex 149), ByShape.mark74, ByShape.mark149, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24142,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove335),
       (EN.Certificate.SharedKeys.v24586,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 74), (blockIndex 150), ByShape.mark74, ByShape.mark150, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24482,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24889,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 74), (blockIndex 151), ByShape.mark74, ByShape.mark151, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24496,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24904,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 74), (blockIndex 152), ByShape.mark74, ByShape.mark152, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24489,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24897,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 74), (blockIndex 153), ByShape.mark74, ByShape.mark153, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24495,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24910,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 74), (blockIndex 154), ByShape.mark74, ByShape.mark154, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24914,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 74), (blockIndex 155), ByShape.mark74, ByShape.mark155, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24497,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 74), (blockIndex 156), ByShape.mark74, ByShape.mark156, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24499,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24913,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 74), (blockIndex 157), ByShape.mark74, ByShape.mark157, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24519,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24944,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 74), (blockIndex 158), ByShape.mark74, ByShape.mark158, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24531,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24959,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 74), (blockIndex 159), ByShape.mark74, ByShape.mark159, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24526,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24952,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 74), (blockIndex 160), ByShape.mark74, ByShape.mark160, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24530,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24965,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 74), (blockIndex 161), ByShape.mark74, ByShape.mark161, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24520,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove352),
       (EN.Certificate.SharedKeys.v24935,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 74), (blockIndex 162), ByShape.mark74, ByShape.mark162, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24533,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24969,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 74), (blockIndex 163), ByShape.mark74, ByShape.mark163, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24532,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24966,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 74), (blockIndex 164), ByShape.mark74, ByShape.mark164, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24534,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24968,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 74), (blockIndex 180), ByShape.mark74, ByShape.mark180, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25064,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25431,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 74), (blockIndex 182), ByShape.mark74, ByShape.mark182, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25057,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 74), (blockIndex 183), ByShape.mark74, ByShape.mark183, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25070,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25444,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 74), (blockIndex 184), ByShape.mark74, ByShape.mark184, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25074,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5696
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5728


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 185), ByShape.mark74, ByShape.mark185, ByShape.template312, [
      (EN.Certificate.SharedKeys.v25071,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
      (EN.Certificate.SharedKeys.v25435,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 74), (blockIndex 187), ByShape.mark74, ByShape.mark187, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25072,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25445,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 74), (blockIndex 188), ByShape.mark74, ByShape.mark188, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25103,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25460,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 74), (blockIndex 190), ByShape.mark74, ByShape.mark190, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25096,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25468,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 74), (blockIndex 191), ByShape.mark74, ByShape.mark191, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25109,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25473,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 74), (blockIndex 192), ByShape.mark74, ByShape.mark192, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25089,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 74), (blockIndex 193), ByShape.mark74, ByShape.mark193, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25113,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25476,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 74), (blockIndex 194), ByShape.mark74, ByShape.mark194, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25110,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25464,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 74), (blockIndex 196), ByShape.mark74, ByShape.mark196, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25111,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25474,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 74), (blockIndex 197), ByShape.mark74, ByShape.mark197, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22099,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25158,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 74), (blockIndex 199), ByShape.mark74, ByShape.mark199, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22082,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25165,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 74), (blockIndex 200), ByShape.mark74, ByShape.mark200, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22097,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25171,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 74), (blockIndex 201), ByShape.mark74, ByShape.mark201, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22100,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 74), (blockIndex 202), ByShape.mark74, ByShape.mark202, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22088,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25172,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 74), (blockIndex 203), ByShape.mark74, ByShape.mark203, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22098,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 74), (blockIndex 204), ByShape.mark74, ByShape.mark204, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24203,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 74), (blockIndex 206), ByShape.mark74, ByShape.mark206, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25211,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 74), (blockIndex 207), ByShape.mark74, ByShape.mark207, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25217,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 74), (blockIndex 208), ByShape.mark74, ByShape.mark208, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24198,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25195,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 74), (blockIndex 209), ByShape.mark74, ByShape.mark209, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25221,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 74), (blockIndex 210), ByShape.mark74, ByShape.mark210, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25218,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 74), (blockIndex 211), ByShape.mark74, ByShape.mark211, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 74), (blockIndex 212), ByShape.mark74, ByShape.mark212, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24767,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25365,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 74), (blockIndex 213), ByShape.mark74, ByShape.mark213, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24774,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 74), (blockIndex 214), ByShape.mark74, ByShape.mark214, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25374,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 74), (blockIndex 215), ByShape.mark74, ByShape.mark215, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24780,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 74), (blockIndex 216), ByShape.mark74, ByShape.mark216, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25388,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 74), (blockIndex 217), ByShape.mark74, ByShape.mark217, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24782,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25377,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 74), (blockIndex 218), ByShape.mark74, ByShape.mark218, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24781,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25369,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 74), (blockIndex 219), ByShape.mark74, ByShape.mark219, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24783,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25387,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 74), (blockIndex 220), ByShape.mark74, ByShape.mark220, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24822,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25401,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 74), (blockIndex 221), ByShape.mark74, ByShape.mark221, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24829,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25417,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5728
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5760


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 222), ByShape.mark74, ByShape.mark222, ByShape.template317, [
      (EN.Certificate.SharedKeys.v24814,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
      (EN.Certificate.SharedKeys.v25410,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 74), (blockIndex 223), ByShape.mark74, ByShape.mark223, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24835,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25422,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 74), (blockIndex 224), ByShape.mark74, ByShape.mark224, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25396,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 74), (blockIndex 225), ByShape.mark74, ByShape.mark225, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24840,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25424,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 74), (blockIndex 226), ByShape.mark74, ByShape.mark226, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24837,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25413,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 74), (blockIndex 227), ByShape.mark74, ByShape.mark227, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24836,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 74), (blockIndex 228), ByShape.mark74, ByShape.mark228, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25423,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 74), (blockIndex 246), ByShape.mark74, ByShape.mark246, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25320,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25519,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 74), (blockIndex 248), ByShape.mark74, ByShape.mark248, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25312,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25514,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 74), (blockIndex 249), ByShape.mark74, ByShape.mark249, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25326,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25522,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 74), (blockIndex 250), ByShape.mark74, ByShape.mark250, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25524,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 74), (blockIndex 251), ByShape.mark74, ByShape.mark251, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25323,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v25496,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 74), (blockIndex 253), ByShape.mark74, ByShape.mark253, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25315,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v25486,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 74), (blockIndex 254), ByShape.mark74, ByShape.mark254, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25327,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25509,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 74), (blockIndex 255), ByShape.mark74, ByShape.mark255, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 74), (blockIndex 257), ByShape.mark74, ByShape.mark257, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25341,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 74), (blockIndex 258), ByShape.mark74, ByShape.mark258, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25355,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25580,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 74), (blockIndex 259), ByShape.mark74, ByShape.mark259, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25336,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25535,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 74), (blockIndex 260), ByShape.mark74, ByShape.mark260, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 74), (blockIndex 261), ByShape.mark74, ByShape.mark261, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v25554,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 74), (blockIndex 263), ByShape.mark74, ByShape.mark263, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25344,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v25544,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 74), (blockIndex 264), ByShape.mark74, ByShape.mark264, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25356,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25567,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 75), (blockIndex 75), ByShape.mark75, ByShape.mark75, ByShape.template270, [
       (EN.Certificate.SharedKeys.v00987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 75), (blockIndex 76), ByShape.mark75, ByShape.mark76, ByShape.template271, [
       (EN.Certificate.SharedKeys.v04850,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 75), (blockIndex 77), ByShape.mark75, ByShape.mark77, ByShape.template271, [
       (EN.Certificate.SharedKeys.v04844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 75), (blockIndex 78), ByShape.mark75, ByShape.mark78, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04877,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 75), (blockIndex 80), ByShape.mark75, ByShape.mark80, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 75), (blockIndex 81), ByShape.mark75, ByShape.mark81, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04893,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 75), (blockIndex 82), ByShape.mark75, ByShape.mark82, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04882,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 75), (blockIndex 83), ByShape.mark75, ByShape.mark83, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04898,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 75), (blockIndex 84), ByShape.mark75, ByShape.mark84, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04902,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 75), (blockIndex 85), ByShape.mark75, ByShape.mark85, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05528,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5760
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5792


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 86), ByShape.mark75, ByShape.mark86, ByShape.template273, [
      (EN.Certificate.SharedKeys.v05605,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 75), (blockIndex 87), ByShape.mark75, ByShape.mark87, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 75), (blockIndex 88), ByShape.mark75, ByShape.mark88, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05633,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 75), (blockIndex 89), ByShape.mark75, ByShape.mark89, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05668,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 75), (blockIndex 90), ByShape.mark75, ByShape.mark90, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05654,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 75), (blockIndex 91), ByShape.mark75, ByShape.mark91, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05675,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 75), (blockIndex 92), ByShape.mark75, ByShape.mark92, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05729,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 75), (blockIndex 93), ByShape.mark75, ByShape.mark93, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05775,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 75), (blockIndex 94), ByShape.mark75, ByShape.mark94, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 75), (blockIndex 95), ByShape.mark75, ByShape.mark95, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 75), (blockIndex 96), ByShape.mark75, ByShape.mark96, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05735,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 75), (blockIndex 97), ByShape.mark75, ByShape.mark97, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 75), (blockIndex 98), ByShape.mark75, ByShape.mark98, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 75), (blockIndex 99), ByShape.mark75, ByShape.mark99, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 75), (blockIndex 115), ByShape.mark75, ByShape.mark115, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06705,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 75), (blockIndex 117), ByShape.mark75, ByShape.mark117, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06737,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 75), (blockIndex 118), ByShape.mark75, ByShape.mark118, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 75), (blockIndex 119), ByShape.mark75, ByShape.mark119, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06807,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 75), (blockIndex 120), ByShape.mark75, ByShape.mark120, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06788,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 75), (blockIndex 122), ByShape.mark75, ByShape.mark122, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06801,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 75), (blockIndex 123), ByShape.mark75, ByShape.mark123, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06905,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 75), (blockIndex 125), ByShape.mark75, ByShape.mark125, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06937,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 75), (blockIndex 126), ByShape.mark75, ByShape.mark126, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06962,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 75), (blockIndex 127), ByShape.mark75, ByShape.mark127, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 75), (blockIndex 128), ByShape.mark75, ByShape.mark128, ByShape.template278, [
       (EN.Certificate.SharedKeys.v07007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 75), (blockIndex 129), ByShape.mark75, ByShape.mark129, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 75), (blockIndex 131), ByShape.mark75, ByShape.mark131, ByShape.template278, [
       (EN.Certificate.SharedKeys.v07001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 75), (blockIndex 140), ByShape.mark75, ByShape.mark140, ByShape.template279, [
       (EN.Certificate.SharedKeys.v00988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 75), (blockIndex 141), ByShape.mark75, ByShape.mark141, ByShape.template280, [
       (EN.Certificate.SharedKeys.v04847,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 75), (blockIndex 142), ByShape.mark75, ByShape.mark142, ByShape.template280, [
       (EN.Certificate.SharedKeys.v04841,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 75), (blockIndex 143), ByShape.mark75, ByShape.mark143, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 75), (blockIndex 145), ByShape.mark75, ByShape.mark145, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04891,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove58)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5792
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5824


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 146), ByShape.mark75, ByShape.mark146, ByShape.template281, [
      (EN.Certificate.SharedKeys.v04881,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 75), (blockIndex 147), ByShape.mark75, ByShape.mark147, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 75), (blockIndex 148), ByShape.mark75, ByShape.mark148, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04896,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 75), (blockIndex 149), ByShape.mark75, ByShape.mark149, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04901,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 75), (blockIndex 150), ByShape.mark75, ByShape.mark150, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05526,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 75), (blockIndex 151), ByShape.mark75, ByShape.mark151, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 75), (blockIndex 152), ByShape.mark75, ByShape.mark152, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05631,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 75), (blockIndex 153), ByShape.mark75, ByShape.mark153, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 75), (blockIndex 154), ByShape.mark75, ByShape.mark154, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05666,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 75), (blockIndex 155), ByShape.mark75, ByShape.mark155, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 75), (blockIndex 156), ByShape.mark75, ByShape.mark156, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05673,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 75), (blockIndex 157), ByShape.mark75, ByShape.mark157, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05727,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 75), (blockIndex 158), ByShape.mark75, ByShape.mark158, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05774,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 75), (blockIndex 159), ByShape.mark75, ByShape.mark159, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05791,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 75), (blockIndex 160), ByShape.mark75, ByShape.mark160, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05767,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 75), (blockIndex 161), ByShape.mark75, ByShape.mark161, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05734,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 75), (blockIndex 162), ByShape.mark75, ByShape.mark162, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 75), (blockIndex 163), ByShape.mark75, ByShape.mark163, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 75), (blockIndex 164), ByShape.mark75, ByShape.mark164, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 75), (blockIndex 180), ByShape.mark75, ByShape.mark180, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 75), (blockIndex 182), ByShape.mark75, ByShape.mark182, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 75), (blockIndex 183), ByShape.mark75, ByShape.mark183, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06736,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 75), (blockIndex 184), ByShape.mark75, ByShape.mark184, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06806,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 75), (blockIndex 185), ByShape.mark75, ByShape.mark185, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06787,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 75), (blockIndex 187), ByShape.mark75, ByShape.mark187, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06800,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 75), (blockIndex 188), ByShape.mark75, ByShape.mark188, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06904,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 75), (blockIndex 190), ByShape.mark75, ByShape.mark190, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06961,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 75), (blockIndex 191), ByShape.mark75, ByShape.mark191, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06936,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 75), (blockIndex 192), ByShape.mark75, ByShape.mark192, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06850,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 75), (blockIndex 193), ByShape.mark75, ByShape.mark193, ByShape.template287, [
       (EN.Certificate.SharedKeys.v07006,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 75), (blockIndex 194), ByShape.mark75, ByShape.mark194, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 75), (blockIndex 196), ByShape.mark75, ByShape.mark196, ByShape.template287, [
       (EN.Certificate.SharedKeys.v07000,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5824
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5856


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 197), ByShape.mark75, ByShape.mark197, ByShape.template288, [
      (EN.Certificate.SharedKeys.v07241,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 75), (blockIndex 199), ByShape.mark75, ByShape.mark199, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07271,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 75), (blockIndex 200), ByShape.mark75, ByShape.mark200, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07270,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 75), (blockIndex 201), ByShape.mark75, ByShape.mark201, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07293,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 75), (blockIndex 202), ByShape.mark75, ByShape.mark202, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07288,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 75), (blockIndex 203), ByShape.mark75, ByShape.mark203, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07287,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 75), (blockIndex 204), ByShape.mark75, ByShape.mark204, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07351,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 75), (blockIndex 206), ByShape.mark75, ByShape.mark206, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 75), (blockIndex 207), ByShape.mark75, ByShape.mark207, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 75), (blockIndex 208), ByShape.mark75, ByShape.mark208, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07321,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 75), (blockIndex 209), ByShape.mark75, ByShape.mark209, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07403,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 75), (blockIndex 210), ByShape.mark75, ByShape.mark210, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07398,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 75), (blockIndex 211), ByShape.mark75, ByShape.mark211, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 75), (blockIndex 212), ByShape.mark75, ByShape.mark212, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07744,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 75), (blockIndex 213), ByShape.mark75, ByShape.mark213, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 75), (blockIndex 214), ByShape.mark75, ByShape.mark214, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 75), (blockIndex 215), ByShape.mark75, ByShape.mark215, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07816,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 75), (blockIndex 216), ByShape.mark75, ByShape.mark216, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07862,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 75), (blockIndex 217), ByShape.mark75, ByShape.mark217, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07836,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 75), (blockIndex 218), ByShape.mark75, ByShape.mark218, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07856,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 75), (blockIndex 219), ByShape.mark75, ByShape.mark219, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07855,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 75), (blockIndex 220), ByShape.mark75, ByShape.mark220, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07944,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 75), (blockIndex 221), ByShape.mark75, ByShape.mark221, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07976,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 75), (blockIndex 222), ByShape.mark75, ByShape.mark222, ByShape.template291, [
       (EN.Certificate.SharedKeys.v08017,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 75), (blockIndex 223), ByShape.mark75, ByShape.mark223, ByShape.template291, [
       (EN.Certificate.SharedKeys.v08016,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 75), (blockIndex 224), ByShape.mark75, ByShape.mark224, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07906,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 75), (blockIndex 225), ByShape.mark75, ByShape.mark225, ByShape.template291, [
       (EN.Certificate.SharedKeys.v08062,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 75), (blockIndex 226), ByShape.mark75, ByShape.mark226, ByShape.template291, [
       (EN.Certificate.SharedKeys.v08036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 75), (blockIndex 227), ByShape.mark75, ByShape.mark227, ByShape.template291, [
       (EN.Certificate.SharedKeys.v08056,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 75), (blockIndex 228), ByShape.mark75, ByShape.mark228, ByShape.template291, [
       (EN.Certificate.SharedKeys.v08055,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 75), (blockIndex 246), ByShape.mark75, ByShape.mark246, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08102,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 75), (blockIndex 248), ByShape.mark75, ByShape.mark248, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08129,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5856
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5888


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 249), ByShape.mark75, ByShape.mark249, ByShape.template294, [
      (EN.Certificate.SharedKeys.v08128,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 75), (blockIndex 250), ByShape.mark75, ByShape.mark250, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08134,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 75), (blockIndex 251), ByShape.mark75, ByShape.mark251, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08102,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove93)]⟩,
     ⟨(blockIndex 75), (blockIndex 253), ByShape.mark75, ByShape.mark253, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08129,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove92)]⟩,
     ⟨(blockIndex 75), (blockIndex 254), ByShape.mark75, ByShape.mark254, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08128,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove93)]⟩,
     ⟨(blockIndex 75), (blockIndex 255), ByShape.mark75, ByShape.mark255, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 75), (blockIndex 257), ByShape.mark75, ByShape.mark257, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08219,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 75), (blockIndex 258), ByShape.mark75, ByShape.mark258, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08218,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 75), (blockIndex 259), ByShape.mark75, ByShape.mark259, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08154,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 75), (blockIndex 260), ByShape.mark75, ByShape.mark260, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08224,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 75), (blockIndex 261), ByShape.mark75, ByShape.mark261, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove99)]⟩,
     ⟨(blockIndex 75), (blockIndex 263), ByShape.mark75, ByShape.mark263, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08219,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove98)]⟩,
     ⟨(blockIndex 75), (blockIndex 264), ByShape.mark75, ByShape.mark264, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08218,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove99)]⟩,
     ⟨(blockIndex 76), (blockIndex 76), ByShape.mark76, ByShape.mark76, ByShape.template296, [
       (EN.Certificate.SharedKeys.v16414,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v21701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 76), (blockIndex 77), ByShape.mark76, ByShape.mark77, ByShape.template296, [
       (EN.Certificate.SharedKeys.v16407,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v21702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 76), (blockIndex 78), ByShape.mark76, ByShape.mark78, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 76), (blockIndex 80), ByShape.mark76, ByShape.mark80, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16750,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21718,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 76), (blockIndex 81), ByShape.mark76, ByShape.mark81, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21723,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 76), (blockIndex 82), ByShape.mark76, ByShape.mark82, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21718,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove731)]⟩,
     ⟨(blockIndex 76), (blockIndex 83), ByShape.mark76, ByShape.mark83, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16772,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21726,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 76), (blockIndex 84), ByShape.mark76, ByShape.mark84, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21727,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 76), (blockIndex 85), ByShape.mark76, ByShape.mark85, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22186,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 76), (blockIndex 86), ByShape.mark76, ByShape.mark86, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18039,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22201,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 76), (blockIndex 87), ByShape.mark76, ByShape.mark87, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18026,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22194,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 76), (blockIndex 88), ByShape.mark76, ByShape.mark88, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 76), (blockIndex 89), ByShape.mark76, ByShape.mark89, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22216,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 76), (blockIndex 90), ByShape.mark76, ByShape.mark90, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18053,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22212,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 76), (blockIndex 91), ByShape.mark76, ByShape.mark91, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18048,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22217,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 76), (blockIndex 92), ByShape.mark76, ByShape.mark92, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18171,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22277,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 76), (blockIndex 93), ByShape.mark76, ByShape.mark93, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18184,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22301,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 76), (blockIndex 94), ByShape.mark76, ByShape.mark94, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22294,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 76), (blockIndex 95), ByShape.mark76, ByShape.mark95, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18189,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22307,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5888
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5920


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 96), ByShape.mark76, ByShape.mark96, ByShape.template300, [
      (EN.Certificate.SharedKeys.v18178,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
      (EN.Certificate.SharedKeys.v22286,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 76), (blockIndex 97), ByShape.mark76, ByShape.mark97, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18199,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22316,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 76), (blockIndex 98), ByShape.mark76, ByShape.mark98, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18198,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22312,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 76), (blockIndex 99), ByShape.mark76, ByShape.mark99, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 76), (blockIndex 115), ByShape.mark76, ByShape.mark115, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21941,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24341,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 76), (blockIndex 117), ByShape.mark76, ByShape.mark117, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21933,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24332,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 76), (blockIndex 118), ByShape.mark76, ByShape.mark118, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21946,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 76), (blockIndex 119), ByShape.mark76, ByShape.mark119, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21957,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 76), (blockIndex 120), ByShape.mark76, ByShape.mark120, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21956,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 76), (blockIndex 122), ByShape.mark76, ByShape.mark122, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21950,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 76), (blockIndex 123), ByShape.mark76, ByShape.mark123, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22011,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24389,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 76), (blockIndex 125), ByShape.mark76, ByShape.mark125, ByShape.template304, [
       (EN.Certificate.SharedKeys.v21996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 76), (blockIndex 126), ByShape.mark76, ByShape.mark126, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22016,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24395,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 76), (blockIndex 127), ByShape.mark76, ByShape.mark127, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24372,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 76), (blockIndex 128), ByShape.mark76, ByShape.mark128, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22027,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24411,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 76), (blockIndex 129), ByShape.mark76, ByShape.mark129, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22026,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 76), (blockIndex 131), ByShape.mark76, ByShape.mark131, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22020,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24400,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 76), (blockIndex 141), ByShape.mark76, ByShape.mark141, ByShape.template305, [
       (EN.Certificate.SharedKeys.v21765,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v24561,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 76), (blockIndex 142), ByShape.mark76, ByShape.mark142, ByShape.template305, [
       (EN.Certificate.SharedKeys.v21761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v24560,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 76), (blockIndex 143), ByShape.mark76, ByShape.mark143, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24142,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove333),
       (EN.Certificate.SharedKeys.v24577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 76), (blockIndex 145), ByShape.mark76, ByShape.mark145, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24135,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove333),
       (EN.Certificate.SharedKeys.v24583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 76), (blockIndex 146), ByShape.mark76, ByShape.mark146, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove335),
       (EN.Certificate.SharedKeys.v24588,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 76), (blockIndex 147), ByShape.mark76, ByShape.mark147, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v24569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 76), (blockIndex 148), ByShape.mark76, ByShape.mark148, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24144,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove333),
       (EN.Certificate.SharedKeys.v24598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 76), (blockIndex 149), ByShape.mark76, ByShape.mark149, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24145,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove335),
       (EN.Certificate.SharedKeys.v24595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 76), (blockIndex 150), ByShape.mark76, ByShape.mark150, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24893,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 76), (blockIndex 151), ByShape.mark76, ByShape.mark151, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24503,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24908,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 76), (blockIndex 152), ByShape.mark76, ByShape.mark152, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24901,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 76), (blockIndex 153), ByShape.mark76, ByShape.mark153, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24914,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 76), (blockIndex 154), ByShape.mark76, ByShape.mark154, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24510,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24928,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 76), (blockIndex 155), ByShape.mark76, ByShape.mark155, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24507,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24919,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 76), (blockIndex 156), ByShape.mark76, ByShape.mark156, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24511,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24926,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5920
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5952


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 157), ByShape.mark76, ByShape.mark157, ByShape.template309, [
      (EN.Certificate.SharedKeys.v24522,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
      (EN.Certificate.SharedKeys.v24948,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 76), (blockIndex 158), ByShape.mark76, ByShape.mark158, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24534,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove352),
       (EN.Certificate.SharedKeys.v24963,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 76), (blockIndex 159), ByShape.mark76, ByShape.mark159, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24528,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24956,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 76), (blockIndex 160), ByShape.mark76, ByShape.mark160, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24533,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24969,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 76), (blockIndex 161), ByShape.mark76, ByShape.mark161, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24523,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove352),
       (EN.Certificate.SharedKeys.v24939,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 76), (blockIndex 162), ByShape.mark76, ByShape.mark162, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24539,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24983,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 76), (blockIndex 163), ByShape.mark76, ByShape.mark163, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24537,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24974,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 76), (blockIndex 164), ByShape.mark76, ByShape.mark164, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24540,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 76), (blockIndex 180), ByShape.mark76, ByShape.mark180, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25069,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 76), (blockIndex 182), ByShape.mark76, ByShape.mark182, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25061,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 76), (blockIndex 183), ByShape.mark76, ByShape.mark183, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25074,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 76), (blockIndex 184), ByShape.mark76, ByShape.mark184, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25085,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25450,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 76), (blockIndex 185), ByShape.mark76, ByShape.mark185, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25079,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 76), (blockIndex 187), ByShape.mark76, ByShape.mark187, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25082,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 76), (blockIndex 188), ByShape.mark76, ByShape.mark188, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25108,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25466,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 76), (blockIndex 190), ByShape.mark76, ByShape.mark190, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25100,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25472,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 76), (blockIndex 191), ByShape.mark76, ByShape.mark191, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25113,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25476,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 76), (blockIndex 192), ByShape.mark76, ByShape.mark192, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25093,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25456,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 76), (blockIndex 193), ByShape.mark76, ByShape.mark193, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25124,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25479,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 76), (blockIndex 194), ByShape.mark76, ByShape.mark194, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25118,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25466,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 76), (blockIndex 196), ByShape.mark76, ByShape.mark196, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25121,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25476,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 76), (blockIndex 197), ByShape.mark76, ByShape.mark197, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22106,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25162,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 76), (blockIndex 199), ByShape.mark76, ByShape.mark199, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22085,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 76), (blockIndex 200), ByShape.mark76, ByShape.mark200, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22100,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 76), (blockIndex 201), ByShape.mark76, ByShape.mark201, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22107,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25189,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 76), (blockIndex 202), ByShape.mark76, ByShape.mark202, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22091,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 76), (blockIndex 203), ByShape.mark76, ByShape.mark203, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22103,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 76), (blockIndex 204), ByShape.mark76, ByShape.mark204, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24205,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 76), (blockIndex 206), ByShape.mark76, ByShape.mark206, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25215,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 76), (blockIndex 207), ByShape.mark76, ByShape.mark207, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25221,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 76), (blockIndex 208), ByShape.mark76, ByShape.mark208, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24200,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25199,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 76), (blockIndex 209), ByShape.mark76, ByShape.mark209, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24211,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25235,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5952
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5984


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 210), ByShape.mark76, ByShape.mark210, ByShape.template315, [
      (EN.Certificate.SharedKeys.v24189,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
      (EN.Certificate.SharedKeys.v25226,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 76), (blockIndex 211), ByShape.mark76, ByShape.mark211, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24210,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25233,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 76), (blockIndex 212), ByShape.mark76, ByShape.mark212, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24772,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25370,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 76), (blockIndex 213), ByShape.mark76, ByShape.mark213, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24779,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 76), (blockIndex 214), ByShape.mark76, ByShape.mark214, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25378,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 76), (blockIndex 215), ByShape.mark76, ByShape.mark215, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25388,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 76), (blockIndex 216), ByShape.mark76, ByShape.mark216, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24800,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25390,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 76), (blockIndex 217), ByShape.mark76, ByShape.mark217, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24794,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 76), (blockIndex 218), ByShape.mark76, ByShape.mark218, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25371,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 76), (blockIndex 219), ByShape.mark76, ByShape.mark219, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25389,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 76), (blockIndex 220), ByShape.mark76, ByShape.mark220, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24827,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25406,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 76), (blockIndex 221), ByShape.mark76, ByShape.mark221, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24834,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25420,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 76), (blockIndex 222), ByShape.mark76, ByShape.mark222, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25414,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 76), (blockIndex 223), ByShape.mark76, ByShape.mark223, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24840,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25424,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 76), (blockIndex 224), ByShape.mark76, ByShape.mark224, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 76), (blockIndex 225), ByShape.mark76, ByShape.mark225, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24855,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25426,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 76), (blockIndex 226), ByShape.mark76, ByShape.mark226, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24849,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25415,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 76), (blockIndex 227), ByShape.mark76, ByShape.mark227, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24845,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25407,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 76), (blockIndex 228), ByShape.mark76, ByShape.mark228, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24852,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25425,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 76), (blockIndex 246), ByShape.mark76, ByShape.mark246, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25325,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25521,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 76), (blockIndex 248), ByShape.mark76, ByShape.mark248, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25516,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 76), (blockIndex 249), ByShape.mark76, ByShape.mark249, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25524,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 76), (blockIndex 250), ByShape.mark76, ByShape.mark250, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25332,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25527,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 76), (blockIndex 251), ByShape.mark76, ByShape.mark251, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25325,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v25498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 76), (blockIndex 253), ByShape.mark76, ByShape.mark253, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v25488,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 76), (blockIndex 254), ByShape.mark76, ByShape.mark254, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v25511,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 76), (blockIndex 255), ByShape.mark76, ByShape.mark255, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25354,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 76), (blockIndex 257), ByShape.mark76, ByShape.mark257, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25574,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 76), (blockIndex 258), ByShape.mark76, ByShape.mark258, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 76), (blockIndex 259), ByShape.mark76, ByShape.mark259, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25338,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25537,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 76), (blockIndex 260), ByShape.mark76, ByShape.mark260, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25361,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 76), (blockIndex 261), ByShape.mark76, ByShape.mark261, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25354,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v25556,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5984
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6016


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 263), ByShape.mark76, ByShape.mark263, ByShape.template321, [
      (EN.Certificate.SharedKeys.v25346,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove509),
      (EN.Certificate.SharedKeys.v25546,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 76), (blockIndex 264), ByShape.mark76, ByShape.mark264, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v25569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 77), (blockIndex 77), ByShape.mark77, ByShape.mark77, ByShape.template296, [
       (EN.Certificate.SharedKeys.v16404,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v21705,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 77), (blockIndex 78), ByShape.mark77, ByShape.mark78, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 77), (blockIndex 80), ByShape.mark77, ByShape.mark80, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16749,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21720,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 77), (blockIndex 81), ByShape.mark77, ByShape.mark81, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16765,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21725,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 77), (blockIndex 82), ByShape.mark77, ByShape.mark82, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21721,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove731)]⟩,
     ⟨(blockIndex 77), (blockIndex 83), ByShape.mark77, ByShape.mark83, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16771,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21728,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 77), (blockIndex 84), ByShape.mark77, ByShape.mark84, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16768,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21730,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 77), (blockIndex 85), ByShape.mark77, ByShape.mark85, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18031,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22189,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 77), (blockIndex 86), ByShape.mark77, ByShape.mark86, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18037,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 77), (blockIndex 87), ByShape.mark77, ByShape.mark87, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18024,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22197,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 77), (blockIndex 88), ByShape.mark77, ByShape.mark88, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18042,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22210,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 77), (blockIndex 89), ByShape.mark77, ByShape.mark89, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18051,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22219,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 77), (blockIndex 90), ByShape.mark77, ByShape.mark90, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18050,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22215,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 77), (blockIndex 91), ByShape.mark77, ByShape.mark91, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18046,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22222,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 77), (blockIndex 92), ByShape.mark77, ByShape.mark92, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22280,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 77), (blockIndex 93), ByShape.mark77, ByShape.mark93, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22304,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 77), (blockIndex 94), ByShape.mark77, ByShape.mark94, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22297,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 77), (blockIndex 95), ByShape.mark77, ByShape.mark95, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 77), (blockIndex 96), ByShape.mark77, ByShape.mark96, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18176,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22289,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 77), (blockIndex 97), ByShape.mark77, ByShape.mark97, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18196,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22319,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 77), (blockIndex 98), ByShape.mark77, ByShape.mark98, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18195,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22315,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 77), (blockIndex 99), ByShape.mark77, ByShape.mark99, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18191,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22322,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 77), (blockIndex 115), ByShape.mark77, ByShape.mark115, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21938,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24340,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 77), (blockIndex 117), ByShape.mark77, ByShape.mark117, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21931,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24331,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 77), (blockIndex 118), ByShape.mark77, ByShape.mark118, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21944,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 77), (blockIndex 119), ByShape.mark77, ByShape.mark119, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21953,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 77), (blockIndex 120), ByShape.mark77, ByShape.mark120, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21952,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24356,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 77), (blockIndex 122), ByShape.mark77, ByShape.mark122, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21948,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24351,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 77), (blockIndex 123), ByShape.mark77, ByShape.mark123, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22008,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24388,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 77), (blockIndex 125), ByShape.mark77, ByShape.mark125, ByShape.template304, [
       (EN.Certificate.SharedKeys.v21994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6016
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6048


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 126), ByShape.mark77, ByShape.mark126, ByShape.template304, [
      (EN.Certificate.SharedKeys.v22014,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
      (EN.Certificate.SharedKeys.v24394,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 77), (blockIndex 127), ByShape.mark77, ByShape.mark127, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24371,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 77), (blockIndex 128), ByShape.mark77, ByShape.mark128, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22023,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24410,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 77), (blockIndex 129), ByShape.mark77, ByShape.mark129, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22022,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24404,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 77), (blockIndex 131), ByShape.mark77, ByShape.mark131, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22018,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24399,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 77), (blockIndex 142), ByShape.mark77, ByShape.mark142, ByShape.template305, [
       (EN.Certificate.SharedKeys.v21759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove331),
       (EN.Certificate.SharedKeys.v24559,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 77), (blockIndex 143), ByShape.mark77, ByShape.mark143, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove333),
       (EN.Certificate.SharedKeys.v24576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 77), (blockIndex 145), ByShape.mark77, ByShape.mark145, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24133,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove335),
       (EN.Certificate.SharedKeys.v24582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 77), (blockIndex 146), ByShape.mark77, ByShape.mark146, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove335),
       (EN.Certificate.SharedKeys.v24587,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 77), (blockIndex 147), ByShape.mark77, ByShape.mark147, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove336),
       (EN.Certificate.SharedKeys.v24568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 77), (blockIndex 148), ByShape.mark77, ByShape.mark148, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24138,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove333),
       (EN.Certificate.SharedKeys.v24597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 77), (blockIndex 149), ByShape.mark77, ByShape.mark149, ByShape.template307, [
       (EN.Certificate.SharedKeys.v24138,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove335),
       (EN.Certificate.SharedKeys.v24594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 77), (blockIndex 150), ByShape.mark77, ByShape.mark150, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24487,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24894,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 77), (blockIndex 151), ByShape.mark77, ByShape.mark151, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24505,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24909,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 77), (blockIndex 152), ByShape.mark77, ByShape.mark152, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24494,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24902,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 77), (blockIndex 153), ByShape.mark77, ByShape.mark153, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24500,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24915,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 77), (blockIndex 154), ByShape.mark77, ByShape.mark154, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24512,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24929,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 77), (blockIndex 155), ByShape.mark77, ByShape.mark155, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24509,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24920,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 77), (blockIndex 156), ByShape.mark77, ByShape.mark156, ByShape.template308, [
       (EN.Certificate.SharedKeys.v24514,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove348),
       (EN.Certificate.SharedKeys.v24927,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 77), (blockIndex 157), ByShape.mark77, ByShape.mark157, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24524,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24949,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 77), (blockIndex 158), ByShape.mark77, ByShape.mark158, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24535,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove352),
       (EN.Certificate.SharedKeys.v24964,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 77), (blockIndex 159), ByShape.mark77, ByShape.mark159, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24529,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24957,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 77), (blockIndex 160), ByShape.mark77, ByShape.mark160, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24535,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24970,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 77), (blockIndex 161), ByShape.mark77, ByShape.mark161, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24524,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove352),
       (EN.Certificate.SharedKeys.v24940,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 77), (blockIndex 162), ByShape.mark77, ByShape.mark162, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24541,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24984,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 77), (blockIndex 163), ByShape.mark77, ByShape.mark163, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24538,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove351),
       (EN.Certificate.SharedKeys.v24975,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 77), (blockIndex 164), ByShape.mark77, ByShape.mark164, ByShape.template309, [
       (EN.Certificate.SharedKeys.v24541,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove352),
       (EN.Certificate.SharedKeys.v24982,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove825)]⟩,
     ⟨(blockIndex 77), (blockIndex 180), ByShape.mark77, ByShape.mark180, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25068,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25436,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 77), (blockIndex 182), ByShape.mark77, ByShape.mark182, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25060,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25442,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 77), (blockIndex 183), ByShape.mark77, ByShape.mark183, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25073,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25446,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 77), (blockIndex 184), ByShape.mark77, ByShape.mark184, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25084,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25449,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 77), (blockIndex 185), ByShape.mark77, ByShape.mark185, ByShape.template312, [
       (EN.Certificate.SharedKeys.v25078,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v25436,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove850)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6048
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6080


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 187), ByShape.mark77, ByShape.mark187, ByShape.template312, [
      (EN.Certificate.SharedKeys.v25081,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove375),
      (EN.Certificate.SharedKeys.v25446,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 77), (blockIndex 188), ByShape.mark77, ByShape.mark188, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25107,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25465,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 77), (blockIndex 190), ByShape.mark77, ByShape.mark190, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25099,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25471,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 77), (blockIndex 191), ByShape.mark77, ByShape.mark191, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25112,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25475,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 77), (blockIndex 192), ByShape.mark77, ByShape.mark192, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25092,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25455,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 77), (blockIndex 193), ByShape.mark77, ByShape.mark193, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25123,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25478,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 77), (blockIndex 194), ByShape.mark77, ByShape.mark194, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25117,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25465,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 77), (blockIndex 196), ByShape.mark77, ByShape.mark196, ByShape.template313, [
       (EN.Certificate.SharedKeys.v25120,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v25475,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 77), (blockIndex 197), ByShape.mark77, ByShape.mark197, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22095,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 77), (blockIndex 199), ByShape.mark77, ByShape.mark199, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22081,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25170,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 77), (blockIndex 200), ByShape.mark77, ByShape.mark200, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22093,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25176,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 77), (blockIndex 201), ByShape.mark77, ByShape.mark201, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22096,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25190,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 77), (blockIndex 202), ByShape.mark77, ByShape.mark202, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22087,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 77), (blockIndex 203), ByShape.mark77, ByShape.mark203, ByShape.template314, [
       (EN.Certificate.SharedKeys.v22094,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v25188,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 77), (blockIndex 204), ByShape.mark77, ByShape.mark204, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25209,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 77), (blockIndex 206), ByShape.mark77, ByShape.mark206, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24177,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25216,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 77), (blockIndex 207), ByShape.mark77, ByShape.mark207, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25222,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 77), (blockIndex 208), ByShape.mark77, ByShape.mark208, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24191,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25200,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 77), (blockIndex 209), ByShape.mark77, ByShape.mark209, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24195,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25236,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 77), (blockIndex 210), ByShape.mark77, ByShape.mark210, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24184,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25227,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 77), (blockIndex 211), ByShape.mark77, ByShape.mark211, ByShape.template315, [
       (EN.Certificate.SharedKeys.v24194,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v25234,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove966)]⟩,
     ⟨(blockIndex 77), (blockIndex 212), ByShape.mark77, ByShape.mark212, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24771,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25371,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 77), (blockIndex 213), ByShape.mark77, ByShape.mark213, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24778,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25385,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 77), (blockIndex 214), ByShape.mark77, ByShape.mark214, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 77), (blockIndex 215), ByShape.mark77, ByShape.mark215, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24784,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25389,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 77), (blockIndex 216), ByShape.mark77, ByShape.mark216, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24799,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25391,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 77), (blockIndex 217), ByShape.mark77, ByShape.mark217, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25378,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 77), (blockIndex 218), ByShape.mark77, ByShape.mark218, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24789,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25370,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 77), (blockIndex 219), ByShape.mark77, ByShape.mark219, ByShape.template316, [
       (EN.Certificate.SharedKeys.v24796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v25388,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 77), (blockIndex 220), ByShape.mark77, ByShape.mark220, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25407,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 77), (blockIndex 221), ByShape.mark77, ByShape.mark221, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24833,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25421,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 77), (blockIndex 222), ByShape.mark77, ByShape.mark222, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25415,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6080
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6112


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 223), ByShape.mark77, ByShape.mark223, ByShape.template317, [
      (EN.Certificate.SharedKeys.v24839,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
      (EN.Certificate.SharedKeys.v25425,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 77), (blockIndex 224), ByShape.mark77, ByShape.mark224, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 77), (blockIndex 225), ByShape.mark77, ByShape.mark225, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24854,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25427,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 77), (blockIndex 226), ByShape.mark77, ByShape.mark226, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25414,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 77), (blockIndex 227), ByShape.mark77, ByShape.mark227, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25406,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 77), (blockIndex 228), ByShape.mark77, ByShape.mark228, ByShape.template317, [
       (EN.Certificate.SharedKeys.v24851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v25424,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 77), (blockIndex 246), ByShape.mark77, ByShape.mark246, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25324,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25520,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 77), (blockIndex 248), ByShape.mark77, ByShape.mark248, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25316,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25515,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 77), (blockIndex 249), ByShape.mark77, ByShape.mark249, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25328,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25523,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 77), (blockIndex 250), ByShape.mark77, ByShape.mark250, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25331,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v25526,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 77), (blockIndex 251), ByShape.mark77, ByShape.mark251, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25324,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v25497,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 77), (blockIndex 253), ByShape.mark77, ByShape.mark253, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25316,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v25487,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 77), (blockIndex 254), ByShape.mark77, ByShape.mark254, ByShape.template320, [
       (EN.Certificate.SharedKeys.v25328,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v25510,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 77), (blockIndex 255), ByShape.mark77, ByShape.mark255, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25353,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 77), (blockIndex 257), ByShape.mark77, ByShape.mark257, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 77), (blockIndex 258), ByShape.mark77, ByShape.mark258, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 77), (blockIndex 259), ByShape.mark77, ByShape.mark259, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25337,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25536,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 77), (blockIndex 260), ByShape.mark77, ByShape.mark260, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v25584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 77), (blockIndex 261), ByShape.mark77, ByShape.mark261, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25353,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v25555,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 77), (blockIndex 263), ByShape.mark77, ByShape.mark263, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v25545,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 77), (blockIndex 264), ByShape.mark77, ByShape.mark264, ByShape.template321, [
       (EN.Certificate.SharedKeys.v25357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove509),
       (EN.Certificate.SharedKeys.v25568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 78), (blockIndex 78), ByShape.mark78, ByShape.mark78, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16840,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v21733,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 78), (blockIndex 79), ByShape.mark78, ByShape.mark79, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16841,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v21735,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 78), (blockIndex 80), ByShape.mark78, ByShape.mark80, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16835,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v21734,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 78), (blockIndex 81), ByShape.mark78, ByShape.mark81, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v21736,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 78), (blockIndex 82), ByShape.mark78, ByShape.mark82, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v21734,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 78), (blockIndex 83), ByShape.mark78, ByShape.mark83, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16845,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v21737,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 78), (blockIndex 84), ByShape.mark78, ByShape.mark84, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v21738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove733)]⟩,
     ⟨(blockIndex 78), (blockIndex 85), ByShape.mark78, ByShape.mark85, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18252,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 78), (blockIndex 86), ByShape.mark78, ByShape.mark86, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18255,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 78), (blockIndex 87), ByShape.mark78, ByShape.mark87, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18253,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 78), (blockIndex 88), ByShape.mark78, ByShape.mark88, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18256,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6112
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6144


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 89), ByShape.mark78, ByShape.mark89, ByShape.template323, [
      (EN.Certificate.SharedKeys.v18258,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
      (EN.Certificate.SharedKeys.v22362,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 78), (blockIndex 90), ByShape.mark78, ByShape.mark90, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18257,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22361,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 78), (blockIndex 91), ByShape.mark78, ByShape.mark91, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18259,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 78), (blockIndex 92), ByShape.mark78, ByShape.mark92, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18343,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22435,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 78), (blockIndex 93), ByShape.mark78, ByShape.mark93, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 78), (blockIndex 94), ByShape.mark78, ByShape.mark94, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18344,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 78), (blockIndex 95), ByShape.mark78, ByShape.mark95, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 78), (blockIndex 96), ByShape.mark78, ByShape.mark96, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22436,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 78), (blockIndex 97), ByShape.mark78, ByShape.mark97, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22441,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 78), (blockIndex 98), ByShape.mark78, ByShape.mark98, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22440,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 78), (blockIndex 99), ByShape.mark78, ByShape.mark99, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18351,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22442,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 78), (blockIndex 100), ByShape.mark78, ByShape.mark100, ByShape.template325, [
       (EN.Certificate.SharedKeys.v18261,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v22374,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 78), (blockIndex 101), ByShape.mark78, ByShape.mark101, ByShape.template325, [
       (EN.Certificate.SharedKeys.v18255,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v22359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 78), (blockIndex 102), ByShape.mark78, ByShape.mark102, ByShape.template325, [
       (EN.Certificate.SharedKeys.v18254,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v22367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 78), (blockIndex 103), ByShape.mark78, ByShape.mark103, ByShape.template325, [
       (EN.Certificate.SharedKeys.v18263,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v22375,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 78), (blockIndex 104), ByShape.mark78, ByShape.mark104, ByShape.template325, [
       (EN.Certificate.SharedKeys.v18267,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v22377,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 78), (blockIndex 105), ByShape.mark78, ByShape.mark105, ByShape.template325, [
       (EN.Certificate.SharedKeys.v18266,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v22376,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 78), (blockIndex 106), ByShape.mark78, ByShape.mark106, ByShape.template325, [
       (EN.Certificate.SharedKeys.v18264,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v22378,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 78), (blockIndex 107), ByShape.mark78, ByShape.mark107, ByShape.template326, [
       (EN.Certificate.SharedKeys.v18358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove257),
       (EN.Certificate.SharedKeys.v22461,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 78), (blockIndex 108), ByShape.mark78, ByShape.mark108, ByShape.template326, [
       (EN.Certificate.SharedKeys.v18347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove258),
       (EN.Certificate.SharedKeys.v22438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 78), (blockIndex 109), ByShape.mark78, ByShape.mark109, ByShape.template326, [
       (EN.Certificate.SharedKeys.v18346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove257),
       (EN.Certificate.SharedKeys.v22454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 78), (blockIndex 110), ByShape.mark78, ByShape.mark110, ByShape.template326, [
       (EN.Certificate.SharedKeys.v18360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove257),
       (EN.Certificate.SharedKeys.v22462,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 78), (blockIndex 111), ByShape.mark78, ByShape.mark111, ByShape.template326, [
       (EN.Certificate.SharedKeys.v18354,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove257),
       (EN.Certificate.SharedKeys.v22446,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 78), (blockIndex 112), ByShape.mark78, ByShape.mark112, ByShape.template326, [
       (EN.Certificate.SharedKeys.v18364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove257),
       (EN.Certificate.SharedKeys.v22464,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 78), (blockIndex 113), ByShape.mark78, ByShape.mark113, ByShape.template326, [
       (EN.Certificate.SharedKeys.v18363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove257),
       (EN.Certificate.SharedKeys.v22463,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 78), (blockIndex 114), ByShape.mark78, ByShape.mark114, ByShape.template326, [
       (EN.Certificate.SharedKeys.v18361,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove257),
       (EN.Certificate.SharedKeys.v22465,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 78), (blockIndex 115), ByShape.mark78, ByShape.mark115, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22365,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24412,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 78), (blockIndex 116), ByShape.mark78, ByShape.mark116, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24414,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 78), (blockIndex 117), ByShape.mark78, ByShape.mark117, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24413,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 78), (blockIndex 118), ByShape.mark78, ByShape.mark118, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24415,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 78), (blockIndex 119), ByShape.mark78, ByShape.mark119, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24419,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 78), (blockIndex 120), ByShape.mark78, ByShape.mark120, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22371,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24416,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove758)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6144
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6176


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 121), ByShape.mark78, ByShape.mark121, ByShape.template327, [
      (EN.Certificate.SharedKeys.v22372,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
      (EN.Certificate.SharedKeys.v24418,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 78), (blockIndex 122), ByShape.mark78, ByShape.mark122, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22369,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24417,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 78), (blockIndex 123), ByShape.mark78, ByShape.mark123, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22452,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24436,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 78), (blockIndex 124), ByShape.mark78, ByShape.mark124, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22453,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 78), (blockIndex 125), ByShape.mark78, ByShape.mark125, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 78), (blockIndex 126), ByShape.mark78, ByShape.mark126, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22455,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 78), (blockIndex 127), ByShape.mark78, ByShape.mark127, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22445,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24432,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 78), (blockIndex 128), ByShape.mark78, ByShape.mark128, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22460,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 78), (blockIndex 129), ByShape.mark78, ByShape.mark129, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22458,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24440,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 78), (blockIndex 130), ByShape.mark78, ByShape.mark130, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24442,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 78), (blockIndex 131), ByShape.mark78, ByShape.mark131, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22456,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24441,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 78), (blockIndex 143), ByShape.mark78, ByShape.mark143, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24455,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v24608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 78), (blockIndex 144), ByShape.mark78, ByShape.mark144, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24457,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v24609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 78), (blockIndex 145), ByShape.mark78, ByShape.mark145, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24456,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove337),
       (EN.Certificate.SharedKeys.v24610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 78), (blockIndex 146), ByShape.mark78, ByShape.mark146, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24456,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v24610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 78), (blockIndex 147), ByShape.mark78, ByShape.mark147, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24456,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove339),
       (EN.Certificate.SharedKeys.v24601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 78), (blockIndex 148), ByShape.mark78, ByShape.mark148, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24458,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v24613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 78), (blockIndex 149), ByShape.mark78, ByShape.mark149, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v24612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 78), (blockIndex 150), ByShape.mark78, ByShape.mark150, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24562,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v24986,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 78), (blockIndex 151), ByShape.mark78, ByShape.mark151, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24565,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v24989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 78), (blockIndex 152), ByShape.mark78, ByShape.mark152, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v24988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 78), (blockIndex 153), ByShape.mark78, ByShape.mark153, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v24990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 78), (blockIndex 154), ByShape.mark78, ByShape.mark154, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24567,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v24994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 78), (blockIndex 155), ByShape.mark78, ByShape.mark155, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24566,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v24991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 78), (blockIndex 156), ByShape.mark78, ByShape.mark156, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v24993,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 78), (blockIndex 157), ByShape.mark78, ByShape.mark157, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24599,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25024,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 78), (blockIndex 158), ByShape.mark78, ByShape.mark158, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25027,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 78), (blockIndex 159), ByShape.mark78, ByShape.mark159, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25026,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 78), (blockIndex 160), ByShape.mark78, ByShape.mark160, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25028,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 78), (blockIndex 161), ByShape.mark78, ByShape.mark161, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25018,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 78), (blockIndex 162), ByShape.mark78, ByShape.mark162, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25032,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 78), (blockIndex 163), ByShape.mark78, ByShape.mark163, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25029,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6176
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6208


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 164), ByShape.mark78, ByShape.mark164, ByShape.template331, [
      (EN.Certificate.SharedKeys.v24606,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
      (EN.Certificate.SharedKeys.v25031,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 78), (blockIndex 165), ByShape.mark78, ByShape.mark165, ByShape.template332, [
       (EN.Certificate.SharedKeys.v24584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove365),
       (EN.Certificate.SharedKeys.v24996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 78), (blockIndex 166), ByShape.mark78, ByShape.mark166, ByShape.template332, [
       (EN.Certificate.SharedKeys.v24565,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove365),
       (EN.Certificate.SharedKeys.v24989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 78), (blockIndex 167), ByShape.mark78, ByShape.mark167, ByShape.template332, [
       (EN.Certificate.SharedKeys.v24573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove365),
       (EN.Certificate.SharedKeys.v24997,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 78), (blockIndex 168), ByShape.mark78, ByShape.mark168, ByShape.template332, [
       (EN.Certificate.SharedKeys.v24579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove365),
       (EN.Certificate.SharedKeys.v24998,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 78), (blockIndex 169), ByShape.mark78, ByShape.mark169, ByShape.template332, [
       (EN.Certificate.SharedKeys.v24586,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove365),
       (EN.Certificate.SharedKeys.v25003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 78), (blockIndex 170), ByShape.mark78, ByShape.mark170, ByShape.template332, [
       (EN.Certificate.SharedKeys.v24585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove365),
       (EN.Certificate.SharedKeys.v25000,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 78), (blockIndex 171), ByShape.mark78, ByShape.mark171, ByShape.template332, [
       (EN.Certificate.SharedKeys.v24587,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove365),
       (EN.Certificate.SharedKeys.v25001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 78), (blockIndex 172), ByShape.mark78, ByShape.mark172, ByShape.template333, [
       (EN.Certificate.SharedKeys.v24614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove368),
       (EN.Certificate.SharedKeys.v25034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove842)]⟩,
     ⟨(blockIndex 78), (blockIndex 173), ByShape.mark78, ByShape.mark173, ByShape.template333, [
       (EN.Certificate.SharedKeys.v24603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove369),
       (EN.Certificate.SharedKeys.v25027,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 78), (blockIndex 174), ByShape.mark78, ByShape.mark174, ByShape.template333, [
       (EN.Certificate.SharedKeys.v24610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove368),
       (EN.Certificate.SharedKeys.v25035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 78), (blockIndex 175), ByShape.mark78, ByShape.mark175, ByShape.template333, [
       (EN.Certificate.SharedKeys.v24615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove369),
       (EN.Certificate.SharedKeys.v25036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove842)]⟩,
     ⟨(blockIndex 78), (blockIndex 176), ByShape.mark78, ByShape.mark176, ByShape.template333, [
       (EN.Certificate.SharedKeys.v24602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove368),
       (EN.Certificate.SharedKeys.v25019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove842)]⟩,
     ⟨(blockIndex 78), (blockIndex 177), ByShape.mark78, ByShape.mark177, ByShape.template333, [
       (EN.Certificate.SharedKeys.v24618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove368),
       (EN.Certificate.SharedKeys.v25041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove842)]⟩,
     ⟨(blockIndex 78), (blockIndex 178), ByShape.mark78, ByShape.mark178, ByShape.template333, [
       (EN.Certificate.SharedKeys.v24616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove368),
       (EN.Certificate.SharedKeys.v25038,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove842)]⟩,
     ⟨(blockIndex 78), (blockIndex 179), ByShape.mark78, ByShape.mark179, ByShape.template333, [
       (EN.Certificate.SharedKeys.v24617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove368),
       (EN.Certificate.SharedKeys.v25039,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove842)]⟩,
     ⟨(blockIndex 78), (blockIndex 180), ByShape.mark78, ByShape.mark180, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25246,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25489,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 78), (blockIndex 181), ByShape.mark78, ByShape.mark181, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25247,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25490,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 78), (blockIndex 182), ByShape.mark78, ByShape.mark182, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25491,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 78), (blockIndex 183), ByShape.mark78, ByShape.mark183, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25248,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 78), (blockIndex 184), ByShape.mark78, ByShape.mark184, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25253,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 78), (blockIndex 185), ByShape.mark78, ByShape.mark185, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25249,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25494,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 78), (blockIndex 186), ByShape.mark78, ByShape.mark186, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25250,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25495,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 78), (blockIndex 187), ByShape.mark78, ByShape.mark187, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25251,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25496,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 78), (blockIndex 188), ByShape.mark78, ByShape.mark188, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25286,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25547,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 78), (blockIndex 189), ByShape.mark78, ByShape.mark189, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25287,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25548,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 78), (blockIndex 190), ByShape.mark78, ByShape.mark190, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25279,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25549,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 78), (blockIndex 191), ByShape.mark78, ByShape.mark191, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25288,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25550,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 78), (blockIndex 192), ByShape.mark78, ByShape.mark192, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25272,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25530,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 78), (blockIndex 193), ByShape.mark78, ByShape.mark193, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25293,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25556,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 78), (blockIndex 194), ByShape.mark78, ByShape.mark194, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25289,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25552,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 78), (blockIndex 195), ByShape.mark78, ByShape.mark195, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25290,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25553,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6208
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6240


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 196), ByShape.mark78, ByShape.mark196, ByShape.template335, [
      (EN.Certificate.SharedKeys.v25291,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
      (EN.Certificate.SharedKeys.v25554,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 78), (blockIndex 197), ByShape.mark78, ByShape.mark197, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25238,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 78), (blockIndex 198), ByShape.mark78, ByShape.mark198, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24571,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25240,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 78), (blockIndex 199), ByShape.mark78, ByShape.mark199, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 78), (blockIndex 200), ByShape.mark78, ByShape.mark200, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25241,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 78), (blockIndex 201), ByShape.mark78, ByShape.mark201, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25244,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 78), (blockIndex 202), ByShape.mark78, ByShape.mark202, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24574,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25242,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 78), (blockIndex 203), ByShape.mark78, ByShape.mark203, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25243,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 78), (blockIndex 204), ByShape.mark78, ByShape.mark204, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25278,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 78), (blockIndex 205), ByShape.mark78, ByShape.mark205, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25280,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 78), (blockIndex 206), ByShape.mark78, ByShape.mark206, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25279,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 78), (blockIndex 207), ByShape.mark78, ByShape.mark207, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25281,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 78), (blockIndex 208), ByShape.mark78, ByShape.mark208, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v25271,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 78), (blockIndex 209), ByShape.mark78, ByShape.mark209, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25284,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 78), (blockIndex 210), ByShape.mark78, ByShape.mark210, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25282,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 78), (blockIndex 211), ByShape.mark78, ByShape.mark211, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v25283,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 78), (blockIndex 212), ByShape.mark78, ByShape.mark212, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24986,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25480,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 78), (blockIndex 213), ByShape.mark78, ByShape.mark213, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25482,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 78), (blockIndex 214), ByShape.mark78, ByShape.mark214, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25481,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 78), (blockIndex 215), ByShape.mark78, ByShape.mark215, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25483,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 78), (blockIndex 216), ByShape.mark78, ByShape.mark216, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25487,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 78), (blockIndex 217), ByShape.mark78, ByShape.mark217, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25484,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 78), (blockIndex 218), ByShape.mark78, ByShape.mark218, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24992,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 78), (blockIndex 219), ByShape.mark78, ByShape.mark219, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24993,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25486,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 78), (blockIndex 220), ByShape.mark78, ByShape.mark220, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25024,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25538,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 78), (blockIndex 221), ByShape.mark78, ByShape.mark221, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25027,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25540,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 78), (blockIndex 222), ByShape.mark78, ByShape.mark222, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25025,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25539,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 78), (blockIndex 223), ByShape.mark78, ByShape.mark223, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25028,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25541,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 78), (blockIndex 224), ByShape.mark78, ByShape.mark224, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25018,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25529,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 78), (blockIndex 225), ByShape.mark78, ByShape.mark225, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25032,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25545,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 78), (blockIndex 226), ByShape.mark78, ByShape.mark226, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25029,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25542,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 78), (blockIndex 227), ByShape.mark78, ByShape.mark227, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25030,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25543,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6240
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6272


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 228), ByShape.mark78, ByShape.mark228, ByShape.template339, [
      (EN.Certificate.SharedKeys.v25031,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
      (EN.Certificate.SharedKeys.v25544,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 78), (blockIndex 229), ByShape.mark78, ByShape.mark229, ByShape.template340, [
       (EN.Certificate.SharedKeys.v24996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v25499,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 78), (blockIndex 230), ByShape.mark78, ByShape.mark230, ByShape.template340, [
       (EN.Certificate.SharedKeys.v24989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v25482,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 78), (blockIndex 231), ByShape.mark78, ByShape.mark231, ByShape.template340, [
       (EN.Certificate.SharedKeys.v24988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v25491,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 78), (blockIndex 232), ByShape.mark78, ByShape.mark232, ByShape.template340, [
       (EN.Certificate.SharedKeys.v24998,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v25500,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 78), (blockIndex 233), ByShape.mark78, ByShape.mark233, ByShape.template340, [
       (EN.Certificate.SharedKeys.v25003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v25504,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 78), (blockIndex 234), ByShape.mark78, ByShape.mark234, ByShape.template340, [
       (EN.Certificate.SharedKeys.v25000,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v25501,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 78), (blockIndex 235), ByShape.mark78, ByShape.mark235, ByShape.template340, [
       (EN.Certificate.SharedKeys.v24999,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v25502,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 78), (blockIndex 236), ByShape.mark78, ByShape.mark236, ByShape.template340, [
       (EN.Certificate.SharedKeys.v25001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v25503,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 78), (blockIndex 237), ByShape.mark78, ByShape.mark237, ByShape.template341, [
       (EN.Certificate.SharedKeys.v25034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v25557,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 78), (blockIndex 238), ByShape.mark78, ByShape.mark238, ByShape.template341, [
       (EN.Certificate.SharedKeys.v25027,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove498),
       (EN.Certificate.SharedKeys.v25540,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 78), (blockIndex 239), ByShape.mark78, ByShape.mark239, ByShape.template341, [
       (EN.Certificate.SharedKeys.v25026,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v25549,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 78), (blockIndex 240), ByShape.mark78, ByShape.mark240, ByShape.template341, [
       (EN.Certificate.SharedKeys.v25036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v25558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 78), (blockIndex 241), ByShape.mark78, ByShape.mark241, ByShape.template341, [
       (EN.Certificate.SharedKeys.v25019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v25531,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 78), (blockIndex 242), ByShape.mark78, ByShape.mark242, ByShape.template341, [
       (EN.Certificate.SharedKeys.v25041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v25562,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 78), (blockIndex 243), ByShape.mark78, ByShape.mark243, ByShape.template341, [
       (EN.Certificate.SharedKeys.v25038,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v25559,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 78), (blockIndex 244), ByShape.mark78, ByShape.mark244, ByShape.template341, [
       (EN.Certificate.SharedKeys.v25037,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v25560,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 78), (blockIndex 245), ByShape.mark78, ByShape.mark245, ByShape.template341, [
       (EN.Certificate.SharedKeys.v25039,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v25561,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1002)]⟩,
     ⟨(blockIndex 78), (blockIndex 246), ByShape.mark78, ByShape.mark246, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25489,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25586,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 78), (blockIndex 247), ByShape.mark78, ByShape.mark247, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25490,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25588,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 78), (blockIndex 248), ByShape.mark78, ByShape.mark248, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25481,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25587,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 78), (blockIndex 249), ByShape.mark78, ByShape.mark249, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 78), (blockIndex 250), ByShape.mark78, ByShape.mark250, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 78), (blockIndex 251), ByShape.mark78, ByShape.mark251, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25494,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25590,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 78), (blockIndex 252), ByShape.mark78, ByShape.mark252, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25495,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25592,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 78), (blockIndex 253), ByShape.mark78, ByShape.mark253, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25591,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 78), (blockIndex 254), ByShape.mark78, ByShape.mark254, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25496,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 78), (blockIndex 255), ByShape.mark78, ByShape.mark255, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25547,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 78), (blockIndex 256), ByShape.mark78, ByShape.mark256, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25548,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 78), (blockIndex 257), ByShape.mark78, ByShape.mark257, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25539,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 78), (blockIndex 258), ByShape.mark78, ByShape.mark258, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25550,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 78), (blockIndex 259), ByShape.mark78, ByShape.mark259, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25530,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1019)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6272
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6304


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 260), ByShape.mark78, ByShape.mark260, ByShape.template343, [
      (EN.Certificate.SharedKeys.v25556,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
      (EN.Certificate.SharedKeys.v25613,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 78), (blockIndex 261), ByShape.mark78, ByShape.mark261, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25552,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 78), (blockIndex 262), ByShape.mark78, ByShape.mark262, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25553,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 78), (blockIndex 263), ByShape.mark78, ByShape.mark263, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25551,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 78), (blockIndex 264), ByShape.mark78, ByShape.mark264, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25554,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 80), (blockIndex 80), ByShape.mark80, ByShape.mark80, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16834,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v21739,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 80), (blockIndex 81), ByShape.mark80, ByShape.mark81, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16837,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v21741,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 80), (blockIndex 82), ByShape.mark80, ByShape.mark82, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16836,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v21740,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove733)]⟩,
     ⟨(blockIndex 80), (blockIndex 83), ByShape.mark80, ByShape.mark83, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16839,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v21742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 80), (blockIndex 84), ByShape.mark80, ByShape.mark84, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v21743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove733)]⟩,
     ⟨(blockIndex 80), (blockIndex 85), ByShape.mark80, ByShape.mark85, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18253,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 80), (blockIndex 86), ByShape.mark80, ByShape.mark86, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18254,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 80), (blockIndex 87), ByShape.mark80, ByShape.mark87, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18252,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22365,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 80), (blockIndex 88), ByShape.mark80, ByShape.mark88, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18256,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 80), (blockIndex 89), ByShape.mark80, ByShape.mark89, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18260,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22370,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 80), (blockIndex 90), ByShape.mark80, ByShape.mark90, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18259,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22369,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 80), (blockIndex 91), ByShape.mark80, ByShape.mark91, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18257,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22371,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 80), (blockIndex 92), ByShape.mark80, ByShape.mark92, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18344,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 80), (blockIndex 93), ByShape.mark80, ByShape.mark93, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 80), (blockIndex 94), ByShape.mark80, ByShape.mark94, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18343,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22452,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 80), (blockIndex 95), ByShape.mark80, ByShape.mark95, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22455,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 80), (blockIndex 96), ByShape.mark80, ByShape.mark96, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22445,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 80), (blockIndex 97), ByShape.mark80, ByShape.mark97, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22457,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 80), (blockIndex 98), ByShape.mark80, ByShape.mark98, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18351,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22456,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 80), (blockIndex 99), ByShape.mark80, ByShape.mark99, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22458,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 80), (blockIndex 115), ByShape.mark80, ByShape.mark115, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24413,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 80), (blockIndex 117), ByShape.mark80, ByShape.mark117, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24412,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 80), (blockIndex 118), ByShape.mark80, ByShape.mark118, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24415,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 80), (blockIndex 119), ByShape.mark80, ByShape.mark119, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24420,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 80), (blockIndex 120), ByShape.mark80, ByShape.mark120, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24417,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 80), (blockIndex 122), ByShape.mark80, ByShape.mark122, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22361,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24416,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 80), (blockIndex 123), ByShape.mark80, ByShape.mark123, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6304
end
end
end
