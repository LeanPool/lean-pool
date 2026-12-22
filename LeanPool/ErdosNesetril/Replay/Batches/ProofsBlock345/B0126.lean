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
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock345MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock345.B0126 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives8992


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 134), ByShape.mark39, ByShape.mark134, ByShape.template55, [
      (EN.Certificate.SharedKeys.v23745,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
      (EN.Certificate.SharedKeys.v33607,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 39), (blockIndex 135), ByShape.mark39, ByShape.mark135, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 39), (blockIndex 136), ByShape.mark39, ByShape.mark136, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 39), (blockIndex 137), ByShape.mark39, ByShape.mark137, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 39), (blockIndex 138), ByShape.mark39, ByShape.mark138, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 39), (blockIndex 139), ByShape.mark39, ByShape.mark139, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 39), (blockIndex 140), ByShape.mark39, ByShape.mark140, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 39), (blockIndex 141), ByShape.mark39, ByShape.mark141, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 39), (blockIndex 142), ByShape.mark39, ByShape.mark142, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 39), (blockIndex 143), ByShape.mark39, ByShape.mark143, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 39), (blockIndex 144), ByShape.mark39, ByShape.mark144, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 39), (blockIndex 145), ByShape.mark39, ByShape.mark145, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 39), (blockIndex 146), ByShape.mark39, ByShape.mark146, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 39), (blockIndex 147), ByShape.mark39, ByShape.mark147, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 39), (blockIndex 148), ByShape.mark39, ByShape.mark148, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 39), (blockIndex 149), ByShape.mark39, ByShape.mark149, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 39), (blockIndex 150), ByShape.mark39, ByShape.mark150, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 39), (blockIndex 151), ByShape.mark39, ByShape.mark151, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 39), (blockIndex 152), ByShape.mark39, ByShape.mark152, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34118,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 39), (blockIndex 153), ByShape.mark39, ByShape.mark153, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34129,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 39), (blockIndex 154), ByShape.mark39, ByShape.mark154, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34131,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 39), (blockIndex 155), ByShape.mark39, ByShape.mark155, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 39), (blockIndex 156), ByShape.mark39, ByShape.mark156, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24001,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34135,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 39), (blockIndex 157), ByShape.mark39, ByShape.mark157, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24000,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34132,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 39), (blockIndex 158), ByShape.mark39, ByShape.mark158, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34139,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 39), (blockIndex 159), ByShape.mark39, ByShape.mark159, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24002,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34136,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 39), (blockIndex 160), ByShape.mark39, ByShape.mark160, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34137,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 39), (blockIndex 161), ByShape.mark39, ByShape.mark161, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 39), (blockIndex 162), ByShape.mark39, ByShape.mark162, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 39), (blockIndex 163), ByShape.mark39, ByShape.mark163, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 39), (blockIndex 164), ByShape.mark39, ByShape.mark164, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 39), (blockIndex 165), ByShape.mark39, ByShape.mark165, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v34302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives8992
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9024


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 166), ByShape.mark39, ByShape.mark166, ByShape.template58, [
      (EN.Certificate.SharedKeys.v24073,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
      (EN.Certificate.SharedKeys.v34329,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 39), (blockIndex 167), ByShape.mark39, ByShape.mark167, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 39), (blockIndex 168), ByShape.mark39, ByShape.mark168, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v34328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 39), (blockIndex 169), ByShape.mark39, ByShape.mark169, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 39), (blockIndex 170), ByShape.mark39, ByShape.mark170, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 39), (blockIndex 171), ByShape.mark39, ByShape.mark171, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v34333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 39), (blockIndex 172), ByShape.mark39, ByShape.mark172, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 39), (blockIndex 173), ByShape.mark39, ByShape.mark173, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35005,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 39), (blockIndex 174), ByShape.mark39, ByShape.mark174, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 39), (blockIndex 175), ByShape.mark39, ByShape.mark175, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 39), (blockIndex 176), ByShape.mark39, ByShape.mark176, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 39), (blockIndex 177), ByShape.mark39, ByShape.mark177, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24828,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 39), (blockIndex 178), ByShape.mark39, ByShape.mark178, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07957,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 39), (blockIndex 179), ByShape.mark39, ByShape.mark179, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 39), (blockIndex 180), ByShape.mark39, ByShape.mark180, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07963,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 39), (blockIndex 181), ByShape.mark39, ByShape.mark181, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 39), (blockIndex 182), ByShape.mark39, ByShape.mark182, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 39), (blockIndex 183), ByShape.mark39, ByShape.mark183, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 39), (blockIndex 184), ByShape.mark39, ByShape.mark184, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07976,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 39), (blockIndex 185), ByShape.mark39, ByShape.mark185, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 39), (blockIndex 186), ByShape.mark39, ByShape.mark186, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 39), (blockIndex 187), ByShape.mark39, ByShape.mark187, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 39), (blockIndex 188), ByShape.mark39, ByShape.mark188, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 39), (blockIndex 189), ByShape.mark39, ByShape.mark189, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35111,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 39), (blockIndex 190), ByShape.mark39, ByShape.mark190, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 39), (blockIndex 191), ByShape.mark39, ByShape.mark191, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 39), (blockIndex 192), ByShape.mark39, ByShape.mark192, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 39), (blockIndex 193), ByShape.mark39, ByShape.mark193, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 39), (blockIndex 194), ByShape.mark39, ByShape.mark194, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 39), (blockIndex 195), ByShape.mark39, ByShape.mark195, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 39), (blockIndex 196), ByShape.mark39, ByShape.mark196, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25395,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 39), (blockIndex 197), ByShape.mark39, ByShape.mark197, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25400,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9024
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9056


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 198), ByShape.mark39, ByShape.mark198, ByShape.template62, [
      (EN.Certificate.SharedKeys.v25416,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
      (EN.Certificate.SharedKeys.v35309,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 39), (blockIndex 199), ByShape.mark39, ByShape.mark199, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 39), (blockIndex 200), ByShape.mark39, ByShape.mark200, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 39), (blockIndex 201), ByShape.mark39, ByShape.mark201, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 39), (blockIndex 202), ByShape.mark39, ByShape.mark202, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 39), (blockIndex 203), ByShape.mark39, ByShape.mark203, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 39), (blockIndex 204), ByShape.mark39, ByShape.mark204, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 39), (blockIndex 205), ByShape.mark39, ByShape.mark205, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25531,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35397,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 39), (blockIndex 206), ByShape.mark39, ByShape.mark206, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25540,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 39), (blockIndex 207), ByShape.mark39, ByShape.mark207, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25557,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 39), (blockIndex 208), ByShape.mark39, ByShape.mark208, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25549,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 39), (blockIndex 209), ByShape.mark39, ByShape.mark209, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25549,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v35406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 39), (blockIndex 210), ByShape.mark39, ByShape.mark210, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25559,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 39), (blockIndex 211), ByShape.mark39, ByShape.mark211, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25560,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35425,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 39), (blockIndex 212), ByShape.mark39, ByShape.mark212, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25560,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v35423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 39), (blockIndex 213), ByShape.mark39, ByShape.mark213, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25562,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35427,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 39), (blockIndex 214), ByShape.mark39, ByShape.mark214, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25563,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35426,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 39), (blockIndex 215), ByShape.mark39, ByShape.mark215, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 39), (blockIndex 216), ByShape.mark39, ByShape.mark216, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 39), (blockIndex 217), ByShape.mark39, ByShape.mark217, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 39), (blockIndex 218), ByShape.mark39, ByShape.mark218, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 39), (blockIndex 219), ByShape.mark39, ByShape.mark219, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 39), (blockIndex 220), ByShape.mark39, ByShape.mark220, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 39), (blockIndex 221), ByShape.mark39, ByShape.mark221, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 39), (blockIndex 222), ByShape.mark39, ByShape.mark222, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 39), (blockIndex 223), ByShape.mark39, ByShape.mark223, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27912,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 39), (blockIndex 224), ByShape.mark39, ByShape.mark224, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35828,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 39), (blockIndex 225), ByShape.mark39, ByShape.mark225, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 39), (blockIndex 226), ByShape.mark39, ByShape.mark226, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 39), (blockIndex 227), ByShape.mark39, ByShape.mark227, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 39), (blockIndex 228), ByShape.mark39, ByShape.mark228, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35828,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 39), (blockIndex 229), ByShape.mark39, ByShape.mark229, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9056
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9088


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 230), ByShape.mark39, ByShape.mark230, ByShape.template65, [
      (EN.Certificate.SharedKeys.v28056,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
      (EN.Certificate.SharedKeys.v35844,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 39), (blockIndex 231), ByShape.mark39, ByShape.mark231, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 39), (blockIndex 232), ByShape.mark39, ByShape.mark232, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 39), (blockIndex 233), ByShape.mark39, ByShape.mark233, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 39), (blockIndex 234), ByShape.mark39, ByShape.mark234, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 39), (blockIndex 235), ByShape.mark39, ByShape.mark235, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 39), (blockIndex 236), ByShape.mark39, ByShape.mark236, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 39), (blockIndex 237), ByShape.mark39, ByShape.mark237, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 39), (blockIndex 238), ByShape.mark39, ByShape.mark238, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 39), (blockIndex 239), ByShape.mark39, ByShape.mark239, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 39), (blockIndex 240), ByShape.mark39, ByShape.mark240, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 39), (blockIndex 241), ByShape.mark39, ByShape.mark241, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 39), (blockIndex 242), ByShape.mark39, ByShape.mark242, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 39), (blockIndex 243), ByShape.mark39, ByShape.mark243, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 39), (blockIndex 244), ByShape.mark39, ByShape.mark244, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 39), (blockIndex 245), ByShape.mark39, ByShape.mark245, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 39), (blockIndex 246), ByShape.mark39, ByShape.mark246, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 39), (blockIndex 247), ByShape.mark39, ByShape.mark247, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 39), (blockIndex 248), ByShape.mark39, ByShape.mark248, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 39), (blockIndex 249), ByShape.mark39, ByShape.mark249, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 39), (blockIndex 250), ByShape.mark39, ByShape.mark250, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 39), (blockIndex 251), ByShape.mark39, ByShape.mark251, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 39), (blockIndex 252), ByShape.mark39, ByShape.mark252, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 39), (blockIndex 253), ByShape.mark39, ByShape.mark253, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 39), (blockIndex 254), ByShape.mark39, ByShape.mark254, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 39), (blockIndex 255), ByShape.mark39, ByShape.mark255, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 39), (blockIndex 256), ByShape.mark39, ByShape.mark256, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 39), (blockIndex 257), ByShape.mark39, ByShape.mark257, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 39), (blockIndex 258), ByShape.mark39, ByShape.mark258, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 39), (blockIndex 259), ByShape.mark39, ByShape.mark259, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 39), (blockIndex 260), ByShape.mark39, ByShape.mark260, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 39), (blockIndex 261), ByShape.mark39, ByShape.mark261, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9088
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9120


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 262), ByShape.mark39, ByShape.mark262, ByShape.template68, [
      (EN.Certificate.SharedKeys.v29772,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
      (EN.Certificate.SharedKeys.v36179,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 39), (blockIndex 263), ByShape.mark39, ByShape.mark263, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 39), (blockIndex 264), ByShape.mark39, ByShape.mark264, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 39), (blockIndex 265), ByShape.mark39, ByShape.mark265, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36227,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 39), (blockIndex 266), ByShape.mark39, ByShape.mark266, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 39), (blockIndex 267), ByShape.mark39, ByShape.mark267, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 39), (blockIndex 268), ByShape.mark39, ByShape.mark268, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 39), (blockIndex 269), ByShape.mark39, ByShape.mark269, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 39), (blockIndex 270), ByShape.mark39, ByShape.mark270, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 39), (blockIndex 271), ByShape.mark39, ByShape.mark271, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 39), (blockIndex 272), ByShape.mark39, ByShape.mark272, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 39), (blockIndex 273), ByShape.mark39, ByShape.mark273, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 39), (blockIndex 274), ByShape.mark39, ByShape.mark274, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 39), (blockIndex 275), ByShape.mark39, ByShape.mark275, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 39), (blockIndex 276), ByShape.mark39, ByShape.mark276, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 39), (blockIndex 277), ByShape.mark39, ByShape.mark277, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 39), (blockIndex 278), ByShape.mark39, ByShape.mark278, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 39), (blockIndex 279), ByShape.mark39, ByShape.mark279, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 39), (blockIndex 280), ByShape.mark39, ByShape.mark280, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 39), (blockIndex 281), ByShape.mark39, ByShape.mark281, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 39), (blockIndex 282), ByShape.mark39, ByShape.mark282, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 39), (blockIndex 283), ByShape.mark39, ByShape.mark283, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 39), (blockIndex 284), ByShape.mark39, ByShape.mark284, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 39), (blockIndex 285), ByShape.mark39, ByShape.mark285, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 39), (blockIndex 286), ByShape.mark39, ByShape.mark286, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 39), (blockIndex 287), ByShape.mark39, ByShape.mark287, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 39), (blockIndex 288), ByShape.mark39, ByShape.mark288, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 39), (blockIndex 289), ByShape.mark39, ByShape.mark289, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 39), (blockIndex 290), ByShape.mark39, ByShape.mark290, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 39), (blockIndex 291), ByShape.mark39, ByShape.mark291, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 39), (blockIndex 292), ByShape.mark39, ByShape.mark292, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 39), (blockIndex 293), ByShape.mark39, ByShape.mark293, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9120
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9152


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 294), ByShape.mark39, ByShape.mark294, ByShape.template39, [
      (EN.Certificate.SharedKeys.v30179,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
      (EN.Certificate.SharedKeys.v36361,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 39), (blockIndex 295), ByShape.mark39, ByShape.mark295, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 39), (blockIndex 296), ByShape.mark39, ByShape.mark296, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36465,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 39), (blockIndex 297), ByShape.mark39, ByShape.mark297, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36473,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 39), (blockIndex 298), ByShape.mark39, ByShape.mark298, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36474,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 39), (blockIndex 299), ByShape.mark39, ByShape.mark299, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 39), (blockIndex 300), ByShape.mark39, ByShape.mark300, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 39), (blockIndex 301), ByShape.mark39, ByShape.mark301, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36480,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 39), (blockIndex 302), ByShape.mark39, ByShape.mark302, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36475,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 39), (blockIndex 303), ByShape.mark39, ByShape.mark303, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36476,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 39), (blockIndex 304), ByShape.mark39, ByShape.mark304, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36477,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 39), (blockIndex 305), ByShape.mark39, ByShape.mark305, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36528,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 39), (blockIndex 306), ByShape.mark39, ByShape.mark306, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36537,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 39), (blockIndex 307), ByShape.mark39, ByShape.mark307, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 39), (blockIndex 308), ByShape.mark39, ByShape.mark308, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36546,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 39), (blockIndex 309), ByShape.mark39, ByShape.mark309, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36518,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 39), (blockIndex 310), ByShape.mark39, ByShape.mark310, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36550,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 39), (blockIndex 311), ByShape.mark39, ByShape.mark311, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36551,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 39), (blockIndex 312), ByShape.mark39, ByShape.mark312, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36552,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 39), (blockIndex 313), ByShape.mark39, ByShape.mark313, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36547,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 39), (blockIndex 314), ByShape.mark39, ByShape.mark314, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36548,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 39), (blockIndex 315), ByShape.mark39, ByShape.mark315, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36549,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 39), (blockIndex 316), ByShape.mark39, ByShape.mark316, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 39), (blockIndex 317), ByShape.mark39, ByShape.mark317, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34118,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 39), (blockIndex 318), ByShape.mark39, ByShape.mark318, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34129,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 39), (blockIndex 319), ByShape.mark39, ByShape.mark319, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34130,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 39), (blockIndex 320), ByShape.mark39, ByShape.mark320, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 39), (blockIndex 321), ByShape.mark39, ByShape.mark321, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34134,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 39), (blockIndex 322), ByShape.mark39, ByShape.mark322, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34132,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 39), (blockIndex 323), ByShape.mark39, ByShape.mark323, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34139,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 39), (blockIndex 324), ByShape.mark39, ByShape.mark324, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34136,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 39), (blockIndex 325), ByShape.mark39, ByShape.mark325, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34137,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9152
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9184


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 326), ByShape.mark39, ByShape.mark326, ByShape.template42, [
      (EN.Certificate.SharedKeys.v34138,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
      (EN.Certificate.SharedKeys.v36610,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 39), (blockIndex 327), ByShape.mark39, ByShape.mark327, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 39), (blockIndex 328), ByShape.mark39, ByShape.mark328, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 39), (blockIndex 329), ByShape.mark39, ByShape.mark329, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36657,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 39), (blockIndex 330), ByShape.mark39, ByShape.mark330, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 39), (blockIndex 331), ByShape.mark39, ByShape.mark331, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 39), (blockIndex 332), ByShape.mark39, ByShape.mark332, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 39), (blockIndex 333), ByShape.mark39, ByShape.mark333, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36662,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 39), (blockIndex 334), ByShape.mark39, ByShape.mark334, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩,
     ⟨(blockIndex 39), (blockIndex 335), ByShape.mark39, ByShape.mark335, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36663,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 39), (blockIndex 336), ByShape.mark39, ByShape.mark336, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩,
     ⟨(blockIndex 39), (blockIndex 337), ByShape.mark39, ByShape.mark337, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36659,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 39), (blockIndex 338), ByShape.mark39, ByShape.mark338, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36660,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 40), (blockIndex 40), ByShape.mark40, ByShape.mark40, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25564,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 40), (blockIndex 41), ByShape.mark40, ByShape.mark41, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove84),
       (EN.Certificate.SharedKeys.v25550,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 40), (blockIndex 42), ByShape.mark40, ByShape.mark42, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25565,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 40), (blockIndex 43), ByShape.mark40, ByShape.mark43, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25567,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 40), (blockIndex 44), ByShape.mark40, ByShape.mark44, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove84),
       (EN.Certificate.SharedKeys.v25566,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 40), (blockIndex 45), ByShape.mark40, ByShape.mark45, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25568,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 40), (blockIndex 46), ByShape.mark40, ByShape.mark46, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 47), ByShape.mark40, ByShape.mark47, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19493,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 40), (blockIndex 48), ByShape.mark40, ByShape.mark48, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 49), ByShape.mark40, ByShape.mark49, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19471,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 40), (blockIndex 50), ByShape.mark40, ByShape.mark50, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 51), ByShape.mark40, ByShape.mark51, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19498,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 40), (blockIndex 52), ByShape.mark40, ByShape.mark52, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 53), ByShape.mark40, ByShape.mark53, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19496,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 40), (blockIndex 54), ByShape.mark40, ByShape.mark54, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 55), ByShape.mark40, ByShape.mark55, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 40), (blockIndex 56), ByShape.mark40, ByShape.mark56, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08005,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 57), ByShape.mark40, ByShape.mark57, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19499,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 40), (blockIndex 58), ByShape.mark40, ByShape.mark58, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9184
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9216


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 59), ByShape.mark40, ByShape.mark59, ByShape.template46, [
      (EN.Certificate.SharedKeys.v19484,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
      (EN.Certificate.SharedKeys.v27902,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 40), (blockIndex 60), ByShape.mark40, ByShape.mark60, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19489,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 40), (blockIndex 61), ByShape.mark40, ByShape.mark61, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 40), (blockIndex 62), ByShape.mark40, ByShape.mark62, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 40), (blockIndex 63), ByShape.mark40, ByShape.mark63, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 40), (blockIndex 64), ByShape.mark40, ByShape.mark64, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 40), (blockIndex 65), ByShape.mark40, ByShape.mark65, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v28046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 40), (blockIndex 66), ByShape.mark40, ByShape.mark66, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 40), (blockIndex 67), ByShape.mark40, ByShape.mark67, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 40), (blockIndex 68), ByShape.mark40, ByShape.mark68, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 40), (blockIndex 69), ByShape.mark40, ByShape.mark69, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove104),
       (EN.Certificate.SharedKeys.v28056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 40), (blockIndex 70), ByShape.mark40, ByShape.mark70, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 40), (blockIndex 71), ByShape.mark40, ByShape.mark71, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 40), (blockIndex 72), ByShape.mark40, ByShape.mark72, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 40), (blockIndex 73), ByShape.mark40, ByShape.mark73, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20455,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 40), (blockIndex 74), ByShape.mark40, ByShape.mark74, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 40), (blockIndex 75), ByShape.mark40, ByShape.mark75, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 40), (blockIndex 76), ByShape.mark40, ByShape.mark76, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 40), (blockIndex 77), ByShape.mark40, ByShape.mark77, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20460,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 40), (blockIndex 78), ByShape.mark40, ByShape.mark78, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20459,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 40), (blockIndex 79), ByShape.mark40, ByShape.mark79, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 40), (blockIndex 80), ByShape.mark40, ByShape.mark80, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 40), (blockIndex 81), ByShape.mark40, ByShape.mark81, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 40), (blockIndex 82), ByShape.mark40, ByShape.mark82, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 40), (blockIndex 83), ByShape.mark40, ByShape.mark83, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 40), (blockIndex 84), ByShape.mark40, ByShape.mark84, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 40), (blockIndex 85), ByShape.mark40, ByShape.mark85, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 40), (blockIndex 86), ByShape.mark40, ByShape.mark86, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 40), (blockIndex 87), ByShape.mark40, ByShape.mark87, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 40), (blockIndex 88), ByShape.mark40, ByShape.mark88, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 40), (blockIndex 89), ByShape.mark40, ByShape.mark89, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 90), ByShape.mark40, ByShape.mark90, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9216
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9248


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 91), ByShape.mark40, ByShape.mark91, ByShape.template50, [
      (EN.Certificate.SharedKeys.v07926,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 92), ByShape.mark40, ByShape.mark92, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 40), (blockIndex 93), ByShape.mark40, ByShape.mark93, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 94), ByShape.mark40, ByShape.mark94, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 40), (blockIndex 95), ByShape.mark40, ByShape.mark95, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 96), ByShape.mark40, ByShape.mark96, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20085,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 40), (blockIndex 97), ByShape.mark40, ByShape.mark97, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 98), ByShape.mark40, ByShape.mark98, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 40), (blockIndex 99), ByShape.mark40, ByShape.mark99, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 100), ByShape.mark40, ByShape.mark100, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 40), (blockIndex 101), ByShape.mark40, ByShape.mark101, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 102), ByShape.mark40, ByShape.mark102, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 40), (blockIndex 103), ByShape.mark40, ByShape.mark103, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 40), (blockIndex 104), ByShape.mark40, ByShape.mark104, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 40), (blockIndex 105), ByShape.mark40, ByShape.mark105, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 40), (blockIndex 106), ByShape.mark40, ByShape.mark106, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 40), (blockIndex 107), ByShape.mark40, ByShape.mark107, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 40), (blockIndex 108), ByShape.mark40, ByShape.mark108, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 40), (blockIndex 109), ByShape.mark40, ByShape.mark109, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 40), (blockIndex 110), ByShape.mark40, ByShape.mark110, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 40), (blockIndex 111), ByShape.mark40, ByShape.mark111, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 40), (blockIndex 112), ByShape.mark40, ByShape.mark112, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 40), (blockIndex 113), ByShape.mark40, ByShape.mark113, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20508,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 40), (blockIndex 114), ByShape.mark40, ByShape.mark114, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20540,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 40), (blockIndex 115), ByShape.mark40, ByShape.mark115, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20536,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 40), (blockIndex 116), ByShape.mark40, ByShape.mark116, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 40), (blockIndex 117), ByShape.mark40, ByShape.mark117, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20516,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 40), (blockIndex 118), ByShape.mark40, ByShape.mark118, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20530,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 40), (blockIndex 119), ByShape.mark40, ByShape.mark119, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20523,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 40), (blockIndex 120), ByShape.mark40, ByShape.mark120, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 40), (blockIndex 121), ByShape.mark40, ByShape.mark121, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20546,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 40), (blockIndex 122), ByShape.mark40, ByShape.mark122, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9248
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9280


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 123), ByShape.mark40, ByShape.mark123, ByShape.template54, [
      (EN.Certificate.SharedKeys.v20735,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
      (EN.Certificate.SharedKeys.v30183,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 40), (blockIndex 124), ByShape.mark40, ByShape.mark124, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 40), (blockIndex 125), ByShape.mark40, ByShape.mark125, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20741,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 40), (blockIndex 126), ByShape.mark40, ByShape.mark126, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v30162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 40), (blockIndex 127), ByShape.mark40, ByShape.mark127, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 40), (blockIndex 128), ByShape.mark40, ByShape.mark128, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 40), (blockIndex 129), ByShape.mark40, ByShape.mark129, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v30201,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 40), (blockIndex 130), ByShape.mark40, ByShape.mark130, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 40), (blockIndex 131), ByShape.mark40, ByShape.mark131, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v30205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 40), (blockIndex 132), ByShape.mark40, ByShape.mark132, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 40), (blockIndex 133), ByShape.mark40, ByShape.mark133, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 40), (blockIndex 134), ByShape.mark40, ByShape.mark134, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 40), (blockIndex 135), ByShape.mark40, ByShape.mark135, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 40), (blockIndex 136), ByShape.mark40, ByShape.mark136, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 40), (blockIndex 137), ByShape.mark40, ByShape.mark137, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 40), (blockIndex 138), ByShape.mark40, ByShape.mark138, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 40), (blockIndex 139), ByShape.mark40, ByShape.mark139, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 40), (blockIndex 140), ByShape.mark40, ByShape.mark140, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 40), (blockIndex 141), ByShape.mark40, ByShape.mark141, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 40), (blockIndex 142), ByShape.mark40, ByShape.mark142, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 40), (blockIndex 143), ByShape.mark40, ByShape.mark143, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 40), (blockIndex 144), ByShape.mark40, ByShape.mark144, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 40), (blockIndex 145), ByShape.mark40, ByShape.mark145, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v33757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 40), (blockIndex 146), ByShape.mark40, ByShape.mark146, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 40), (blockIndex 147), ByShape.mark40, ByShape.mark147, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 40), (blockIndex 148), ByShape.mark40, ByShape.mark148, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 40), (blockIndex 149), ByShape.mark40, ByShape.mark149, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v33799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 40), (blockIndex 150), ByShape.mark40, ByShape.mark150, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 40), (blockIndex 151), ByShape.mark40, ByShape.mark151, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34108,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 40), (blockIndex 152), ByShape.mark40, ByShape.mark152, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34120,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 40), (blockIndex 153), ByShape.mark40, ByShape.mark153, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34131,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 40), (blockIndex 154), ByShape.mark40, ByShape.mark154, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24005,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9280
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9312


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 155), ByShape.mark40, ByShape.mark155, ByShape.template57, [
      (EN.Certificate.SharedKeys.v23994,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
      (EN.Certificate.SharedKeys.v34152,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 40), (blockIndex 156), ByShape.mark40, ByShape.mark156, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24007,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 40), (blockIndex 157), ByShape.mark40, ByShape.mark157, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24001,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 40), (blockIndex 158), ByShape.mark40, ByShape.mark158, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 40), (blockIndex 159), ByShape.mark40, ByShape.mark159, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 40), (blockIndex 160), ByShape.mark40, ByShape.mark160, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 40), (blockIndex 161), ByShape.mark40, ByShape.mark161, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 40), (blockIndex 162), ByShape.mark40, ByShape.mark162, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 40), (blockIndex 163), ByShape.mark40, ByShape.mark163, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 40), (blockIndex 164), ByShape.mark40, ByShape.mark164, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 40), (blockIndex 165), ByShape.mark40, ByShape.mark165, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v34304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 40), (blockIndex 166), ByShape.mark40, ByShape.mark166, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 40), (blockIndex 167), ByShape.mark40, ByShape.mark167, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 40), (blockIndex 168), ByShape.mark40, ByShape.mark168, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v34347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 40), (blockIndex 169), ByShape.mark40, ByShape.mark169, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 40), (blockIndex 170), ByShape.mark40, ByShape.mark170, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 40), (blockIndex 171), ByShape.mark40, ByShape.mark171, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v34352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 40), (blockIndex 172), ByShape.mark40, ByShape.mark172, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 173), ByShape.mark40, ByShape.mark173, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 40), (blockIndex 174), ByShape.mark40, ByShape.mark174, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 175), ByShape.mark40, ByShape.mark175, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 40), (blockIndex 176), ByShape.mark40, ByShape.mark176, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07957,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 177), ByShape.mark40, ByShape.mark177, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 40), (blockIndex 178), ByShape.mark40, ByShape.mark178, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 179), ByShape.mark40, ByShape.mark179, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 40), (blockIndex 180), ByShape.mark40, ByShape.mark180, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 181), ByShape.mark40, ByShape.mark181, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24816,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 40), (blockIndex 182), ByShape.mark40, ByShape.mark182, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 183), ByShape.mark40, ByShape.mark183, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 40), (blockIndex 184), ByShape.mark40, ByShape.mark184, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 40), (blockIndex 185), ByShape.mark40, ByShape.mark185, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 40), (blockIndex 186), ByShape.mark40, ByShape.mark186, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9312
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9344


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 187), ByShape.mark40, ByShape.mark187, ByShape.template61, [
      (EN.Certificate.SharedKeys.v25018,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
      (EN.Certificate.SharedKeys.v35091,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 40), (blockIndex 188), ByShape.mark40, ByShape.mark188, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 40), (blockIndex 189), ByShape.mark40, ByShape.mark189, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 40), (blockIndex 190), ByShape.mark40, ByShape.mark190, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 40), (blockIndex 191), ByShape.mark40, ByShape.mark191, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 40), (blockIndex 192), ByShape.mark40, ByShape.mark192, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 40), (blockIndex 193), ByShape.mark40, ByShape.mark193, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35120,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 40), (blockIndex 194), ByShape.mark40, ByShape.mark194, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 40), (blockIndex 195), ByShape.mark40, ByShape.mark195, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 40), (blockIndex 196), ByShape.mark40, ByShape.mark196, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 40), (blockIndex 197), ByShape.mark40, ByShape.mark197, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25399,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 40), (blockIndex 198), ByShape.mark40, ByShape.mark198, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 40), (blockIndex 199), ByShape.mark40, ByShape.mark199, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 40), (blockIndex 200), ByShape.mark40, ByShape.mark200, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 40), (blockIndex 201), ByShape.mark40, ByShape.mark201, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 40), (blockIndex 202), ByShape.mark40, ByShape.mark202, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 40), (blockIndex 203), ByShape.mark40, ByShape.mark203, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 40), (blockIndex 204), ByShape.mark40, ByShape.mark204, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 40), (blockIndex 205), ByShape.mark40, ByShape.mark205, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25530,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35398,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 40), (blockIndex 206), ByShape.mark40, ByShape.mark206, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25539,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 40), (blockIndex 207), ByShape.mark40, ByShape.mark207, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25549,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 40), (blockIndex 208), ByShape.mark40, ByShape.mark208, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25547,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35428,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 40), (blockIndex 209), ByShape.mark40, ByShape.mark209, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25548,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 40), (blockIndex 210), ByShape.mark40, ByShape.mark210, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25551,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 40), (blockIndex 211), ByShape.mark40, ByShape.mark211, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25552,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 40), (blockIndex 212), ByShape.mark40, ByShape.mark212, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25553,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35430,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 40), (blockIndex 213), ByShape.mark40, ByShape.mark213, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 40), (blockIndex 214), ByShape.mark40, ByShape.mark214, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25556,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35434,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 40), (blockIndex 215), ByShape.mark40, ByShape.mark215, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 40), (blockIndex 216), ByShape.mark40, ByShape.mark216, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 40), (blockIndex 217), ByShape.mark40, ByShape.mark217, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 40), (blockIndex 218), ByShape.mark40, ByShape.mark218, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9344
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9376


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 219), ByShape.mark40, ByShape.mark219, ByShape.template64, [
      (EN.Certificate.SharedKeys.v27892,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
      (EN.Certificate.SharedKeys.v35800,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 40), (blockIndex 220), ByShape.mark40, ByShape.mark220, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 40), (blockIndex 221), ByShape.mark40, ByShape.mark221, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 40), (blockIndex 222), ByShape.mark40, ByShape.mark222, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 40), (blockIndex 223), ByShape.mark40, ByShape.mark223, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 40), (blockIndex 224), ByShape.mark40, ByShape.mark224, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 40), (blockIndex 225), ByShape.mark40, ByShape.mark225, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 40), (blockIndex 226), ByShape.mark40, ByShape.mark226, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 40), (blockIndex 227), ByShape.mark40, ByShape.mark227, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 40), (blockIndex 228), ByShape.mark40, ByShape.mark228, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 40), (blockIndex 229), ByShape.mark40, ByShape.mark229, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 40), (blockIndex 230), ByShape.mark40, ByShape.mark230, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 40), (blockIndex 231), ByShape.mark40, ByShape.mark231, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 40), (blockIndex 232), ByShape.mark40, ByShape.mark232, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 40), (blockIndex 233), ByShape.mark40, ByShape.mark233, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 40), (blockIndex 234), ByShape.mark40, ByShape.mark234, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 40), (blockIndex 235), ByShape.mark40, ByShape.mark235, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 40), (blockIndex 236), ByShape.mark40, ByShape.mark236, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 40), (blockIndex 237), ByShape.mark40, ByShape.mark237, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 40), (blockIndex 238), ByShape.mark40, ByShape.mark238, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 40), (blockIndex 239), ByShape.mark40, ByShape.mark239, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 40), (blockIndex 240), ByShape.mark40, ByShape.mark240, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 40), (blockIndex 241), ByShape.mark40, ByShape.mark241, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 40), (blockIndex 242), ByShape.mark40, ByShape.mark242, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 40), (blockIndex 243), ByShape.mark40, ByShape.mark243, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 40), (blockIndex 244), ByShape.mark40, ByShape.mark244, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 40), (blockIndex 245), ByShape.mark40, ByShape.mark245, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36107,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 40), (blockIndex 246), ByShape.mark40, ByShape.mark246, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 40), (blockIndex 247), ByShape.mark40, ByShape.mark247, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36118,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 40), (blockIndex 248), ByShape.mark40, ByShape.mark248, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 40), (blockIndex 249), ByShape.mark40, ByShape.mark249, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 40), (blockIndex 250), ByShape.mark40, ByShape.mark250, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9376
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9408


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 251), ByShape.mark40, ByShape.mark251, ByShape.template67, [
      (EN.Certificate.SharedKeys.v29609,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
      (EN.Certificate.SharedKeys.v36120,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 40), (blockIndex 252), ByShape.mark40, ByShape.mark252, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 40), (blockIndex 253), ByShape.mark40, ByShape.mark253, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 40), (blockIndex 254), ByShape.mark40, ByShape.mark254, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 40), (blockIndex 255), ByShape.mark40, ByShape.mark255, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 40), (blockIndex 256), ByShape.mark40, ByShape.mark256, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 40), (blockIndex 257), ByShape.mark40, ByShape.mark257, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 40), (blockIndex 258), ByShape.mark40, ByShape.mark258, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 40), (blockIndex 259), ByShape.mark40, ByShape.mark259, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 40), (blockIndex 260), ByShape.mark40, ByShape.mark260, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 40), (blockIndex 261), ByShape.mark40, ByShape.mark261, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 40), (blockIndex 262), ByShape.mark40, ByShape.mark262, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 40), (blockIndex 263), ByShape.mark40, ByShape.mark263, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 40), (blockIndex 264), ByShape.mark40, ByShape.mark264, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 40), (blockIndex 265), ByShape.mark40, ByShape.mark265, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 40), (blockIndex 266), ByShape.mark40, ByShape.mark266, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 40), (blockIndex 267), ByShape.mark40, ByShape.mark267, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 40), (blockIndex 268), ByShape.mark40, ByShape.mark268, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 40), (blockIndex 269), ByShape.mark40, ByShape.mark269, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 40), (blockIndex 270), ByShape.mark40, ByShape.mark270, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 40), (blockIndex 271), ByShape.mark40, ByShape.mark271, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36239,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 40), (blockIndex 272), ByShape.mark40, ByShape.mark272, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 40), (blockIndex 273), ByShape.mark40, ByShape.mark273, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1125)]⟩,
     ⟨(blockIndex 40), (blockIndex 274), ByShape.mark40, ByShape.mark274, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 40), (blockIndex 275), ByShape.mark40, ByShape.mark275, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 40), (blockIndex 276), ByShape.mark40, ByShape.mark276, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 40), (blockIndex 277), ByShape.mark40, ByShape.mark277, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 40), (blockIndex 278), ByShape.mark40, ByShape.mark278, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 40), (blockIndex 279), ByShape.mark40, ByShape.mark279, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 40), (blockIndex 280), ByShape.mark40, ByShape.mark280, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 40), (blockIndex 281), ByShape.mark40, ByShape.mark281, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 40), (blockIndex 282), ByShape.mark40, ByShape.mark282, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9408
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9440


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 283), ByShape.mark40, ByShape.mark283, ByShape.template38, [
      (EN.Certificate.SharedKeys.v30056,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
      (EN.Certificate.SharedKeys.v36316,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 40), (blockIndex 284), ByShape.mark40, ByShape.mark284, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 40), (blockIndex 285), ByShape.mark40, ByShape.mark285, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 40), (blockIndex 286), ByShape.mark40, ByShape.mark286, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 40), (blockIndex 287), ByShape.mark40, ByShape.mark287, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 40), (blockIndex 288), ByShape.mark40, ByShape.mark288, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 40), (blockIndex 289), ByShape.mark40, ByShape.mark289, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 40), (blockIndex 290), ByShape.mark40, ByShape.mark290, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 40), (blockIndex 291), ByShape.mark40, ByShape.mark291, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 40), (blockIndex 292), ByShape.mark40, ByShape.mark292, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 40), (blockIndex 293), ByShape.mark40, ByShape.mark293, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 40), (blockIndex 294), ByShape.mark40, ByShape.mark294, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1136)]⟩,
     ⟨(blockIndex 40), (blockIndex 295), ByShape.mark40, ByShape.mark295, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 40), (blockIndex 296), ByShape.mark40, ByShape.mark296, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 40), (blockIndex 297), ByShape.mark40, ByShape.mark297, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36474,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 40), (blockIndex 298), ByShape.mark40, ByShape.mark298, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36481,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 40), (blockIndex 299), ByShape.mark40, ByShape.mark299, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36487,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 40), (blockIndex 300), ByShape.mark40, ByShape.mark300, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36488,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 40), (blockIndex 301), ByShape.mark40, ByShape.mark301, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36490,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 40), (blockIndex 302), ByShape.mark40, ByShape.mark302, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 40), (blockIndex 303), ByShape.mark40, ByShape.mark303, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 40), (blockIndex 304), ByShape.mark40, ByShape.mark304, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36485,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 40), (blockIndex 305), ByShape.mark40, ByShape.mark305, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 40), (blockIndex 306), ByShape.mark40, ByShape.mark306, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36538,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 40), (blockIndex 307), ByShape.mark40, ByShape.mark307, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36546,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 40), (blockIndex 308), ByShape.mark40, ByShape.mark308, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36553,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 40), (blockIndex 309), ByShape.mark40, ByShape.mark309, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36519,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 40), (blockIndex 310), ByShape.mark40, ByShape.mark310, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36559,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 40), (blockIndex 311), ByShape.mark40, ByShape.mark311, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36560,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 40), (blockIndex 312), ByShape.mark40, ByShape.mark312, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36562,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 40), (blockIndex 313), ByShape.mark40, ByShape.mark313, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 40), (blockIndex 314), ByShape.mark40, ByShape.mark314, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36556,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9440
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9472


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 315), ByShape.mark40, ByShape.mark315, ByShape.template41, [
      (EN.Certificate.SharedKeys.v33793,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
      (EN.Certificate.SharedKeys.v36557,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 40), (blockIndex 316), ByShape.mark40, ByShape.mark316, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34107,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 40), (blockIndex 317), ByShape.mark40, ByShape.mark317, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 40), (blockIndex 318), ByShape.mark40, ByShape.mark318, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34130,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 40), (blockIndex 319), ByShape.mark40, ByShape.mark319, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34140,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 40), (blockIndex 320), ByShape.mark40, ByShape.mark320, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34143,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 40), (blockIndex 321), ByShape.mark40, ByShape.mark321, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34144,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 40), (blockIndex 322), ByShape.mark40, ByShape.mark322, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 40), (blockIndex 323), ByShape.mark40, ByShape.mark323, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 40), (blockIndex 324), ByShape.mark40, ByShape.mark324, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 40), (blockIndex 325), ByShape.mark40, ByShape.mark325, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1175)]⟩,
     ⟨(blockIndex 40), (blockIndex 326), ByShape.mark40, ByShape.mark326, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 40), (blockIndex 327), ByShape.mark40, ByShape.mark327, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 40), (blockIndex 328), ByShape.mark40, ByShape.mark328, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 40), (blockIndex 329), ByShape.mark40, ByShape.mark329, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 40), (blockIndex 330), ByShape.mark40, ByShape.mark330, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 40), (blockIndex 331), ByShape.mark40, ByShape.mark331, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 40), (blockIndex 332), ByShape.mark40, ByShape.mark332, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 40), (blockIndex 333), ByShape.mark40, ByShape.mark333, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 40), (blockIndex 334), ByShape.mark40, ByShape.mark334, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩,
     ⟨(blockIndex 40), (blockIndex 335), ByShape.mark40, ByShape.mark335, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36671,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 40), (blockIndex 336), ByShape.mark40, ByShape.mark336, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩,
     ⟨(blockIndex 40), (blockIndex 337), ByShape.mark40, ByShape.mark337, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36660,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1180)]⟩,
     ⟨(blockIndex 40), (blockIndex 338), ByShape.mark40, ByShape.mark338, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36666,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 41), (blockIndex 41), ByShape.mark41, ByShape.mark41, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v25548,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 41), (blockIndex 42), ByShape.mark41, ByShape.mark42, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove85),
       (EN.Certificate.SharedKeys.v25551,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 41), (blockIndex 43), ByShape.mark41, ByShape.mark43, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove85),
       (EN.Certificate.SharedKeys.v25554,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 41), (blockIndex 44), ByShape.mark41, ByShape.mark44, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove87),
       (EN.Certificate.SharedKeys.v25553,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 41), (blockIndex 45), ByShape.mark41, ByShape.mark45, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove85),
       (EN.Certificate.SharedKeys.v25555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 41), (blockIndex 46), ByShape.mark41, ByShape.mark46, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 41), (blockIndex 47), ByShape.mark41, ByShape.mark47, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19493,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v27880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 41), (blockIndex 48), ByShape.mark41, ByShape.mark48, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9472
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9504


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 49), ByShape.mark41, ByShape.mark49, ByShape.template46, [
      (EN.Certificate.SharedKeys.v19471,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove95),
      (EN.Certificate.SharedKeys.v27870,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 41), (blockIndex 50), ByShape.mark41, ByShape.mark50, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 41), (blockIndex 51), ByShape.mark41, ByShape.mark51, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19498,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v27891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 41), (blockIndex 52), ByShape.mark41, ByShape.mark52, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 41), (blockIndex 53), ByShape.mark41, ByShape.mark53, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19497,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 41), (blockIndex 54), ByShape.mark41, ByShape.mark54, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 41), (blockIndex 55), ByShape.mark41, ByShape.mark55, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v27892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 41), (blockIndex 56), ByShape.mark41, ByShape.mark56, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 41), (blockIndex 57), ByShape.mark41, ByShape.mark57, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19500,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v27896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 41), (blockIndex 58), ByShape.mark41, ByShape.mark58, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 41), (blockIndex 59), ByShape.mark41, ByShape.mark59, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v27894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 41), (blockIndex 60), ByShape.mark41, ByShape.mark60, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19489,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v27893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 41), (blockIndex 61), ByShape.mark41, ByShape.mark61, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v28034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 41), (blockIndex 62), ByShape.mark41, ByShape.mark62, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v28033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 41), (blockIndex 63), ByShape.mark41, ByShape.mark63, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v28046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 41), (blockIndex 64), ByShape.mark41, ByShape.mark64, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19987,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 41), (blockIndex 65), ByShape.mark41, ByShape.mark65, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v28044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 41), (blockIndex 66), ByShape.mark41, ByShape.mark66, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v28047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 41), (blockIndex 67), ByShape.mark41, ByShape.mark67, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v28051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 41), (blockIndex 68), ByShape.mark41, ByShape.mark68, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v28049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 41), (blockIndex 69), ByShape.mark41, ByShape.mark69, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v28048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 41), (blockIndex 70), ByShape.mark41, ByShape.mark70, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v29271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 41), (blockIndex 71), ByShape.mark41, ByShape.mark71, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v29282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 41), (blockIndex 72), ByShape.mark41, ByShape.mark72, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v29293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 41), (blockIndex 73), ByShape.mark41, ByShape.mark73, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 41), (blockIndex 74), ByShape.mark41, ByShape.mark74, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v29295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 41), (blockIndex 75), ByShape.mark41, ByShape.mark75, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20458,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v29298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 41), (blockIndex 76), ByShape.mark41, ByShape.mark76, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v29296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 41), (blockIndex 77), ByShape.mark41, ByShape.mark77, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20460,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v29300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 41), (blockIndex 78), ByShape.mark41, ByShape.mark78, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20459,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v29299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 41), (blockIndex 79), ByShape.mark41, ByShape.mark79, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 41), (blockIndex 80), ByShape.mark41, ByShape.mark80, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9504
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9536


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 81), ByShape.mark41, ByShape.mark81, ByShape.template49, [
      (EN.Certificate.SharedKeys.v20626,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove118),
      (EN.Certificate.SharedKeys.v29606,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 41), (blockIndex 82), ByShape.mark41, ByShape.mark82, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 41), (blockIndex 83), ByShape.mark41, ByShape.mark83, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 41), (blockIndex 84), ByShape.mark41, ByShape.mark84, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 41), (blockIndex 85), ByShape.mark41, ByShape.mark85, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 41), (blockIndex 86), ByShape.mark41, ByShape.mark86, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 41), (blockIndex 87), ByShape.mark41, ByShape.mark87, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 41), (blockIndex 88), ByShape.mark41, ByShape.mark88, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v29612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 41), (blockIndex 89), ByShape.mark41, ByShape.mark89, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 41), (blockIndex 90), ByShape.mark41, ByShape.mark90, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 41), (blockIndex 91), ByShape.mark41, ByShape.mark91, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 41), (blockIndex 92), ByShape.mark41, ByShape.mark92, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 41), (blockIndex 93), ByShape.mark41, ByShape.mark93, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 41), (blockIndex 94), ByShape.mark41, ByShape.mark94, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 41), (blockIndex 95), ByShape.mark41, ByShape.mark95, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 41), (blockIndex 96), ByShape.mark41, ByShape.mark96, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 41), (blockIndex 97), ByShape.mark41, ByShape.mark97, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 41), (blockIndex 98), ByShape.mark41, ByShape.mark98, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 41), (blockIndex 99), ByShape.mark41, ByShape.mark99, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 41), (blockIndex 100), ByShape.mark41, ByShape.mark100, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 41), (blockIndex 101), ByShape.mark41, ByShape.mark101, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 41), (blockIndex 102), ByShape.mark41, ByShape.mark102, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 41), (blockIndex 103), ByShape.mark41, ByShape.mark103, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 41), (blockIndex 104), ByShape.mark41, ByShape.mark104, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v29860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 41), (blockIndex 105), ByShape.mark41, ByShape.mark105, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v29878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 41), (blockIndex 106), ByShape.mark41, ByShape.mark106, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v29868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 41), (blockIndex 107), ByShape.mark41, ByShape.mark107, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 41), (blockIndex 108), ByShape.mark41, ByShape.mark108, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v29869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 41), (blockIndex 109), ByShape.mark41, ByShape.mark109, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v29881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 41), (blockIndex 110), ByShape.mark41, ByShape.mark110, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v29882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 41), (blockIndex 111), ByShape.mark41, ByShape.mark111, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v29884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 41), (blockIndex 112), ByShape.mark41, ByShape.mark112, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v29883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9536
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9568


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 113), ByShape.mark41, ByShape.mark113, ByShape.template53, [
      (EN.Certificate.SharedKeys.v20508,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove150),
      (EN.Certificate.SharedKeys.v30027,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 41), (blockIndex 114), ByShape.mark41, ByShape.mark114, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20540,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v30043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 41), (blockIndex 115), ByShape.mark41, ByShape.mark115, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20536,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v30033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 41), (blockIndex 116), ByShape.mark41, ByShape.mark116, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20544,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 41), (blockIndex 117), ByShape.mark41, ByShape.mark117, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20516,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v30053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 41), (blockIndex 118), ByShape.mark41, ByShape.mark118, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20531,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 41), (blockIndex 119), ByShape.mark41, ByShape.mark119, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20523,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v30036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 41), (blockIndex 120), ByShape.mark41, ByShape.mark120, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v30057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 41), (blockIndex 121), ByShape.mark41, ByShape.mark121, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20546,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v30055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 41), (blockIndex 122), ByShape.mark41, ByShape.mark122, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v30149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 41), (blockIndex 123), ByShape.mark41, ByShape.mark123, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v30182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 41), (blockIndex 124), ByShape.mark41, ByShape.mark124, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v30172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 41), (blockIndex 125), ByShape.mark41, ByShape.mark125, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 41), (blockIndex 126), ByShape.mark41, ByShape.mark126, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v30161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 41), (blockIndex 127), ByShape.mark41, ByShape.mark127, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v30194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 41), (blockIndex 128), ByShape.mark41, ByShape.mark128, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v30196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 41), (blockIndex 129), ByShape.mark41, ByShape.mark129, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v30193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 41), (blockIndex 130), ByShape.mark41, ByShape.mark130, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v30199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 41), (blockIndex 131), ByShape.mark41, ByShape.mark131, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v30197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 41), (blockIndex 132), ByShape.mark41, ByShape.mark132, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 41), (blockIndex 133), ByShape.mark41, ByShape.mark133, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 41), (blockIndex 134), ByShape.mark41, ByShape.mark134, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 41), (blockIndex 135), ByShape.mark41, ByShape.mark135, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 41), (blockIndex 136), ByShape.mark41, ByShape.mark136, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 41), (blockIndex 137), ByShape.mark41, ByShape.mark137, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 41), (blockIndex 138), ByShape.mark41, ByShape.mark138, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 41), (blockIndex 139), ByShape.mark41, ByShape.mark139, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 41), (blockIndex 140), ByShape.mark41, ByShape.mark140, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 41), (blockIndex 141), ByShape.mark41, ByShape.mark141, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 41), (blockIndex 142), ByShape.mark41, ByShape.mark142, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 41), (blockIndex 143), ByShape.mark41, ByShape.mark143, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 41), (blockIndex 144), ByShape.mark41, ByShape.mark144, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9568
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9600


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 145), ByShape.mark41, ByShape.mark145, ByShape.template56, [
      (EN.Certificate.SharedKeys.v23888,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove178),
      (EN.Certificate.SharedKeys.v33756,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 41), (blockIndex 146), ByShape.mark41, ByShape.mark146, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 41), (blockIndex 147), ByShape.mark41, ByShape.mark147, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 41), (blockIndex 148), ByShape.mark41, ByShape.mark148, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 41), (blockIndex 149), ByShape.mark41, ByShape.mark149, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v33791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 41), (blockIndex 150), ByShape.mark41, ByShape.mark150, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 41), (blockIndex 151), ByShape.mark41, ByShape.mark151, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v34107,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 41), (blockIndex 152), ByShape.mark41, ByShape.mark152, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v34119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 41), (blockIndex 153), ByShape.mark41, ByShape.mark153, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v34130,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 41), (blockIndex 154), ByShape.mark41, ByShape.mark154, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34141,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 41), (blockIndex 155), ByShape.mark41, ByShape.mark155, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v34143,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 41), (blockIndex 156), ByShape.mark41, ByShape.mark156, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v34145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 41), (blockIndex 157), ByShape.mark41, ByShape.mark157, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24001,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v34142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 41), (blockIndex 158), ByShape.mark41, ByShape.mark158, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v34149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 41), (blockIndex 159), ByShape.mark41, ByShape.mark159, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v34146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 41), (blockIndex 160), ByShape.mark41, ByShape.mark160, ByShape.template57, [
       (EN.Certificate.SharedKeys.v24011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v34147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 41), (blockIndex 161), ByShape.mark41, ByShape.mark161, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v34290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 41), (blockIndex 162), ByShape.mark41, ByShape.mark162, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v34315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 41), (blockIndex 163), ByShape.mark41, ByShape.mark163, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v34326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 41), (blockIndex 164), ByShape.mark41, ByShape.mark164, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 41), (blockIndex 165), ByShape.mark41, ByShape.mark165, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v34303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 41), (blockIndex 166), ByShape.mark41, ByShape.mark166, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v34339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 41), (blockIndex 167), ByShape.mark41, ByShape.mark167, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v34341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 41), (blockIndex 168), ByShape.mark41, ByShape.mark168, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v34338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 41), (blockIndex 169), ByShape.mark41, ByShape.mark169, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v34345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 41), (blockIndex 170), ByShape.mark41, ByShape.mark170, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v34342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 41), (blockIndex 171), ByShape.mark41, ByShape.mark171, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v34343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 41), (blockIndex 172), ByShape.mark41, ByShape.mark172, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 41), (blockIndex 173), ByShape.mark41, ByShape.mark173, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 41), (blockIndex 174), ByShape.mark41, ByShape.mark174, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 41), (blockIndex 175), ByShape.mark41, ByShape.mark175, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 41), (blockIndex 176), ByShape.mark41, ByShape.mark176, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07956,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9600
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9632


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 177), ByShape.mark41, ByShape.mark177, ByShape.template60, [
      (EN.Certificate.SharedKeys.v24829,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
      (EN.Certificate.SharedKeys.v35019,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 41), (blockIndex 178), ByShape.mark41, ByShape.mark178, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 41), (blockIndex 179), ByShape.mark41, ByShape.mark179, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 41), (blockIndex 180), ByShape.mark41, ByShape.mark180, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07995,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 41), (blockIndex 181), ByShape.mark41, ByShape.mark181, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 41), (blockIndex 182), ByShape.mark41, ByShape.mark182, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 41), (blockIndex 183), ByShape.mark41, ByShape.mark183, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 41), (blockIndex 184), ByShape.mark41, ByShape.mark184, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08016,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 41), (blockIndex 185), ByShape.mark41, ByShape.mark185, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 41), (blockIndex 186), ByShape.mark41, ByShape.mark186, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 41), (blockIndex 187), ByShape.mark41, ByShape.mark187, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 41), (blockIndex 188), ByShape.mark41, ByShape.mark188, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 41), (blockIndex 189), ByShape.mark41, ByShape.mark189, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 41), (blockIndex 190), ByShape.mark41, ByShape.mark190, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35118,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 41), (blockIndex 191), ByShape.mark41, ByShape.mark191, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 41), (blockIndex 192), ByShape.mark41, ByShape.mark192, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 41), (blockIndex 193), ByShape.mark41, ByShape.mark193, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 41), (blockIndex 194), ByShape.mark41, ByShape.mark194, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 41), (blockIndex 195), ByShape.mark41, ByShape.mark195, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35123,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 41), (blockIndex 196), ByShape.mark41, ByShape.mark196, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 41), (blockIndex 197), ByShape.mark41, ByShape.mark197, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 41), (blockIndex 198), ByShape.mark41, ByShape.mark198, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 41), (blockIndex 199), ByShape.mark41, ByShape.mark199, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 41), (blockIndex 200), ByShape.mark41, ByShape.mark200, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 41), (blockIndex 201), ByShape.mark41, ByShape.mark201, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 41), (blockIndex 202), ByShape.mark41, ByShape.mark202, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 41), (blockIndex 203), ByShape.mark41, ByShape.mark203, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 41), (blockIndex 204), ByShape.mark41, ByShape.mark204, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25425,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 41), (blockIndex 205), ByShape.mark41, ByShape.mark205, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25532,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35398,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove930)]⟩,
     ⟨(blockIndex 41), (blockIndex 206), ByShape.mark41, ByShape.mark206, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25541,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove930)]⟩,
     ⟨(blockIndex 41), (blockIndex 207), ByShape.mark41, ByShape.mark207, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25558,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove930)]⟩,
     ⟨(blockIndex 41), (blockIndex 208), ByShape.mark41, ByShape.mark208, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25550,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9632
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9664


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 209), ByShape.mark41, ByShape.mark209, ByShape.template63, [
      (EN.Certificate.SharedKeys.v25550,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove288),
      (EN.Certificate.SharedKeys.v35407,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove930)]⟩,
     ⟨(blockIndex 41), (blockIndex 210), ByShape.mark41, ByShape.mark210, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25565,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove930)]⟩,
     ⟨(blockIndex 41), (blockIndex 211), ByShape.mark41, ByShape.mark211, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25566,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35433,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove930)]⟩,
     ⟨(blockIndex 41), (blockIndex 212), ByShape.mark41, ByShape.mark212, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25566,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v35430,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove930)]⟩,
     ⟨(blockIndex 41), (blockIndex 213), ByShape.mark41, ByShape.mark213, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25568,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove930)]⟩,
     ⟨(blockIndex 41), (blockIndex 214), ByShape.mark41, ByShape.mark214, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25569,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove930)]⟩,
     ⟨(blockIndex 41), (blockIndex 215), ByShape.mark41, ByShape.mark215, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove947)]⟩,
     ⟨(blockIndex 41), (blockIndex 216), ByShape.mark41, ByShape.mark216, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove947)]⟩,
     ⟨(blockIndex 41), (blockIndex 217), ByShape.mark41, ByShape.mark217, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove947)]⟩,
     ⟨(blockIndex 41), (blockIndex 218), ByShape.mark41, ByShape.mark218, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 41), (blockIndex 219), ByShape.mark41, ByShape.mark219, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove947)]⟩,
     ⟨(blockIndex 41), (blockIndex 220), ByShape.mark41, ByShape.mark220, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove947)]⟩,
     ⟨(blockIndex 41), (blockIndex 221), ByShape.mark41, ByShape.mark221, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove947)]⟩,
     ⟨(blockIndex 41), (blockIndex 222), ByShape.mark41, ByShape.mark222, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove947)]⟩,
     ⟨(blockIndex 41), (blockIndex 223), ByShape.mark41, ByShape.mark223, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove947)]⟩,
     ⟨(blockIndex 41), (blockIndex 224), ByShape.mark41, ByShape.mark224, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 41), (blockIndex 225), ByShape.mark41, ByShape.mark225, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 41), (blockIndex 226), ByShape.mark41, ByShape.mark226, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 41), (blockIndex 227), ByShape.mark41, ByShape.mark227, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 41), (blockIndex 228), ByShape.mark41, ByShape.mark228, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 41), (blockIndex 229), ByShape.mark41, ByShape.mark229, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 41), (blockIndex 230), ByShape.mark41, ByShape.mark230, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 41), (blockIndex 231), ByShape.mark41, ByShape.mark231, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 41), (blockIndex 232), ByShape.mark41, ByShape.mark232, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 41), (blockIndex 233), ByShape.mark41, ByShape.mark233, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 41), (blockIndex 234), ByShape.mark41, ByShape.mark234, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 41), (blockIndex 235), ByShape.mark41, ByShape.mark235, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 41), (blockIndex 236), ByShape.mark41, ByShape.mark236, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 41), (blockIndex 237), ByShape.mark41, ByShape.mark237, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 41), (blockIndex 238), ByShape.mark41, ByShape.mark238, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 41), (blockIndex 239), ByShape.mark41, ByShape.mark239, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 41), (blockIndex 240), ByShape.mark41, ByShape.mark240, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove958)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9664
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9696


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 241), ByShape.mark41, ByShape.mark241, ByShape.template66, [
      (EN.Certificate.SharedKeys.v29317,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
      (EN.Certificate.SharedKeys.v36069,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 41), (blockIndex 242), ByShape.mark41, ByShape.mark242, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 41), (blockIndex 243), ByShape.mark41, ByShape.mark243, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 41), (blockIndex 244), ByShape.mark41, ByShape.mark244, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove962)]⟩,
     ⟨(blockIndex 41), (blockIndex 245), ByShape.mark41, ByShape.mark245, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36107,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove962)]⟩,
     ⟨(blockIndex 41), (blockIndex 246), ByShape.mark41, ByShape.mark246, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove962)]⟩,
     ⟨(blockIndex 41), (blockIndex 247), ByShape.mark41, ByShape.mark247, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 41), (blockIndex 248), ByShape.mark41, ByShape.mark248, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 41), (blockIndex 249), ByShape.mark41, ByShape.mark249, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove962)]⟩,
     ⟨(blockIndex 41), (blockIndex 250), ByShape.mark41, ByShape.mark250, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36123,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove962)]⟩,
     ⟨(blockIndex 41), (blockIndex 251), ByShape.mark41, ByShape.mark251, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36120,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove962)]⟩,
     ⟨(blockIndex 41), (blockIndex 252), ByShape.mark41, ByShape.mark252, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove962)]⟩,
     ⟨(blockIndex 41), (blockIndex 253), ByShape.mark41, ByShape.mark253, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 41), (blockIndex 254), ByShape.mark41, ByShape.mark254, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36123,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 41), (blockIndex 255), ByShape.mark41, ByShape.mark255, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1120)]⟩,
     ⟨(blockIndex 41), (blockIndex 256), ByShape.mark41, ByShape.mark256, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1120)]⟩,
     ⟨(blockIndex 41), (blockIndex 257), ByShape.mark41, ByShape.mark257, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1120)]⟩,
     ⟨(blockIndex 41), (blockIndex 258), ByShape.mark41, ByShape.mark258, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 41), (blockIndex 259), ByShape.mark41, ByShape.mark259, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1120)]⟩,
     ⟨(blockIndex 41), (blockIndex 260), ByShape.mark41, ByShape.mark260, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1120)]⟩,
     ⟨(blockIndex 41), (blockIndex 261), ByShape.mark41, ByShape.mark261, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1120)]⟩,
     ⟨(blockIndex 41), (blockIndex 262), ByShape.mark41, ByShape.mark262, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1120)]⟩,
     ⟨(blockIndex 41), (blockIndex 263), ByShape.mark41, ByShape.mark263, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1120)]⟩,
     ⟨(blockIndex 41), (blockIndex 264), ByShape.mark41, ByShape.mark264, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1124)]⟩,
     ⟨(blockIndex 41), (blockIndex 265), ByShape.mark41, ByShape.mark265, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1126)]⟩,
     ⟨(blockIndex 41), (blockIndex 266), ByShape.mark41, ByShape.mark266, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1124)]⟩,
     ⟨(blockIndex 41), (blockIndex 267), ByShape.mark41, ByShape.mark267, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 41), (blockIndex 268), ByShape.mark41, ByShape.mark268, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1126)]⟩,
     ⟨(blockIndex 41), (blockIndex 269), ByShape.mark41, ByShape.mark269, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
       (EN.Certificate.SharedKeys.v36236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1124)]⟩,
     ⟨(blockIndex 41), (blockIndex 270), ByShape.mark41, ByShape.mark270, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1124)]⟩,
     ⟨(blockIndex 41), (blockIndex 271), ByShape.mark41, ByShape.mark271, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36239,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1124)]⟩,
     ⟨(blockIndex 41), (blockIndex 272), ByShape.mark41, ByShape.mark272, ByShape.template37, [
       (EN.Certificate.SharedKeys.v29889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove469),
       (EN.Certificate.SharedKeys.v36236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1126)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9696
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9728


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 273), ByShape.mark41, ByShape.mark273, ByShape.template37, [
      (EN.Certificate.SharedKeys.v29890,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove468),
      (EN.Certificate.SharedKeys.v36238,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1126)]⟩,
     ⟨(blockIndex 41), (blockIndex 274), ByShape.mark41, ByShape.mark274, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1131)]⟩,
     ⟨(blockIndex 41), (blockIndex 275), ByShape.mark41, ByShape.mark275, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1131)]⟩,
     ⟨(blockIndex 41), (blockIndex 276), ByShape.mark41, ByShape.mark276, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1131)]⟩,
     ⟨(blockIndex 41), (blockIndex 277), ByShape.mark41, ByShape.mark277, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1130)]⟩,
     ⟨(blockIndex 41), (blockIndex 278), ByShape.mark41, ByShape.mark278, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1131)]⟩,
     ⟨(blockIndex 41), (blockIndex 279), ByShape.mark41, ByShape.mark279, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1131)]⟩,
     ⟨(blockIndex 41), (blockIndex 280), ByShape.mark41, ByShape.mark280, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v36311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1131)]⟩,
     ⟨(blockIndex 41), (blockIndex 281), ByShape.mark41, ByShape.mark281, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1131)]⟩,
     ⟨(blockIndex 41), (blockIndex 282), ByShape.mark41, ByShape.mark282, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1131)]⟩,
     ⟨(blockIndex 41), (blockIndex 283), ByShape.mark41, ByShape.mark283, ByShape.template38, [
       (EN.Certificate.SharedKeys.v30061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v36317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1131)]⟩,
     ⟨(blockIndex 41), (blockIndex 284), ByShape.mark41, ByShape.mark284, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1135)]⟩,
     ⟨(blockIndex 41), (blockIndex 285), ByShape.mark41, ByShape.mark285, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1137)]⟩,
     ⟨(blockIndex 41), (blockIndex 286), ByShape.mark41, ByShape.mark286, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1135)]⟩,
     ⟨(blockIndex 41), (blockIndex 287), ByShape.mark41, ByShape.mark287, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1134)]⟩,
     ⟨(blockIndex 41), (blockIndex 288), ByShape.mark41, ByShape.mark288, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1137)]⟩,
     ⟨(blockIndex 41), (blockIndex 289), ByShape.mark41, ByShape.mark289, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1135)]⟩,
     ⟨(blockIndex 41), (blockIndex 290), ByShape.mark41, ByShape.mark290, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1135)]⟩,
     ⟨(blockIndex 41), (blockIndex 291), ByShape.mark41, ByShape.mark291, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30201,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1135)]⟩,
     ⟨(blockIndex 41), (blockIndex 292), ByShape.mark41, ByShape.mark292, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1135)]⟩,
     ⟨(blockIndex 41), (blockIndex 293), ByShape.mark41, ByShape.mark293, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1137)]⟩,
     ⟨(blockIndex 41), (blockIndex 294), ByShape.mark41, ByShape.mark294, ByShape.template39, [
       (EN.Certificate.SharedKeys.v30206,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove477),
       (EN.Certificate.SharedKeys.v36368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1137)]⟩,
     ⟨(blockIndex 41), (blockIndex 295), ByShape.mark41, ByShape.mark295, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1160)]⟩,
     ⟨(blockIndex 41), (blockIndex 296), ByShape.mark41, ByShape.mark296, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1160)]⟩,
     ⟨(blockIndex 41), (blockIndex 297), ByShape.mark41, ByShape.mark297, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36474,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1160)]⟩,
     ⟨(blockIndex 41), (blockIndex 298), ByShape.mark41, ByShape.mark298, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36482,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1159)]⟩,
     ⟨(blockIndex 41), (blockIndex 299), ByShape.mark41, ByShape.mark299, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36487,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1160)]⟩,
     ⟨(blockIndex 41), (blockIndex 300), ByShape.mark41, ByShape.mark300, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36489,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1160)]⟩,
     ⟨(blockIndex 41), (blockIndex 301), ByShape.mark41, ByShape.mark301, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36490,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1160)]⟩,
     ⟨(blockIndex 41), (blockIndex 302), ByShape.mark41, ByShape.mark302, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1160)]⟩,
     ⟨(blockIndex 41), (blockIndex 303), ByShape.mark41, ByShape.mark303, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1160)]⟩,
     ⟨(blockIndex 41), (blockIndex 304), ByShape.mark41, ByShape.mark304, ByShape.template40, [
       (EN.Certificate.SharedKeys.v33632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove495),
       (EN.Certificate.SharedKeys.v36486,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1160)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9728
end
end
end

/- ENReplay.Batches.ProofsBlock345.B0129 -/
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9760


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 305), ByShape.mark41, ByShape.mark305, ByShape.template41, [
      (EN.Certificate.SharedKeys.v33745,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
      (EN.Certificate.SharedKeys.v36529,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1163)]⟩,
     ⟨(blockIndex 41), (blockIndex 306), ByShape.mark41, ByShape.mark306, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36538,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1163)]⟩,
     ⟨(blockIndex 41), (blockIndex 307), ByShape.mark41, ByShape.mark307, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36546,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1163)]⟩,
     ⟨(blockIndex 41), (blockIndex 308), ByShape.mark41, ByShape.mark308, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36554,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1162)]⟩,
     ⟨(blockIndex 41), (blockIndex 309), ByShape.mark41, ByShape.mark309, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36519,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1163)]⟩,
     ⟨(blockIndex 41), (blockIndex 310), ByShape.mark41, ByShape.mark310, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36559,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1163)]⟩,
     ⟨(blockIndex 41), (blockIndex 311), ByShape.mark41, ByShape.mark311, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36561,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1163)]⟩,
     ⟨(blockIndex 41), (blockIndex 312), ByShape.mark41, ByShape.mark312, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36562,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1163)]⟩,
     ⟨(blockIndex 41), (blockIndex 313), ByShape.mark41, ByShape.mark313, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1163)]⟩,
     ⟨(blockIndex 41), (blockIndex 314), ByShape.mark41, ByShape.mark314, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36556,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1163)]⟩,
     ⟨(blockIndex 41), (blockIndex 315), ByShape.mark41, ByShape.mark315, ByShape.template41, [
       (EN.Certificate.SharedKeys.v33801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove497),
       (EN.Certificate.SharedKeys.v36558,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1163)]⟩,
     ⟨(blockIndex 41), (blockIndex 316), ByShape.mark41, ByShape.mark316, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34108,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1174)]⟩,
     ⟨(blockIndex 41), (blockIndex 317), ByShape.mark41, ByShape.mark317, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34120,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1174)]⟩,
     ⟨(blockIndex 41), (blockIndex 318), ByShape.mark41, ByShape.mark318, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34131,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1174)]⟩,
     ⟨(blockIndex 41), (blockIndex 319), ByShape.mark41, ByShape.mark319, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34141,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1173)]⟩,
     ⟨(blockIndex 41), (blockIndex 320), ByShape.mark41, ByShape.mark320, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1174)]⟩,
     ⟨(blockIndex 41), (blockIndex 321), ByShape.mark41, ByShape.mark321, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1174)]⟩,
     ⟨(blockIndex 41), (blockIndex 322), ByShape.mark41, ByShape.mark322, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1176)]⟩,
     ⟨(blockIndex 41), (blockIndex 323), ByShape.mark41, ByShape.mark323, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1174)]⟩,
     ⟨(blockIndex 41), (blockIndex 324), ByShape.mark41, ByShape.mark324, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1176)]⟩,
     ⟨(blockIndex 41), (blockIndex 325), ByShape.mark41, ByShape.mark325, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1176)]⟩,
     ⟨(blockIndex 41), (blockIndex 326), ByShape.mark41, ByShape.mark326, ByShape.template42, [
       (EN.Certificate.SharedKeys.v34157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove504),
       (EN.Certificate.SharedKeys.v36617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1174)]⟩,
     ⟨(blockIndex 41), (blockIndex 327), ByShape.mark41, ByShape.mark327, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1179)]⟩,
     ⟨(blockIndex 41), (blockIndex 328), ByShape.mark41, ByShape.mark328, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1179)]⟩,
     ⟨(blockIndex 41), (blockIndex 329), ByShape.mark41, ByShape.mark329, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1179)]⟩,
     ⟨(blockIndex 41), (blockIndex 330), ByShape.mark41, ByShape.mark330, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36665,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1178)]⟩,
     ⟨(blockIndex 41), (blockIndex 331), ByShape.mark41, ByShape.mark331, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1179)]⟩,
     ⟨(blockIndex 41), (blockIndex 332), ByShape.mark41, ByShape.mark332, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1179)]⟩,
     ⟨(blockIndex 41), (blockIndex 333), ByShape.mark41, ByShape.mark333, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1179)]⟩,
     ⟨(blockIndex 41), (blockIndex 334), ByShape.mark41, ByShape.mark334, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1181)]⟩,
     ⟨(blockIndex 41), (blockIndex 335), ByShape.mark41, ByShape.mark335, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36671,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1179)]⟩,
     ⟨(blockIndex 41), (blockIndex 336), ByShape.mark41, ByShape.mark336, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1181)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9760
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9792


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 337), ByShape.mark41, ByShape.mark337, ByShape.template43, [
      (EN.Certificate.SharedKeys.v34352,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
      (EN.Certificate.SharedKeys.v36660,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1181)]⟩,
     ⟨(blockIndex 41), (blockIndex 338), ByShape.mark41, ByShape.mark338, ByShape.template43, [
       (EN.Certificate.SharedKeys.v34353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v36667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1179)]⟩,
     ⟨(blockIndex 42), (blockIndex 42), ByShape.mark42, ByShape.mark42, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25570,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 42), (blockIndex 43), ByShape.mark42, ByShape.mark43, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 42), (blockIndex 44), ByShape.mark42, ByShape.mark44, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove86),
       (EN.Certificate.SharedKeys.v25571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 42), (blockIndex 45), ByShape.mark42, ByShape.mark45, ByShape.template44, [
       (EN.Certificate.SharedKeys.v17618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 42), (blockIndex 46), ByShape.mark42, ByShape.mark46, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 42), (blockIndex 47), ByShape.mark42, ByShape.mark47, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19477,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 42), (blockIndex 48), ByShape.mark42, ByShape.mark48, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07933,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 42), (blockIndex 49), ByShape.mark42, ByShape.mark49, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19467,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 42), (blockIndex 50), ByShape.mark42, ByShape.mark50, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07965,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 42), (blockIndex 51), ByShape.mark42, ByShape.mark51, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 42), (blockIndex 52), ByShape.mark42, ByShape.mark52, ByShape.template45, [
       (EN.Certificate.SharedKeys.v07998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 42), (blockIndex 53), ByShape.mark42, ByShape.mark53, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 42), (blockIndex 54), ByShape.mark42, ByShape.mark54, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 42), (blockIndex 55), ByShape.mark42, ByShape.mark55, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19474,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 42), (blockIndex 56), ByShape.mark42, ByShape.mark56, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 42), (blockIndex 57), ByShape.mark42, ByShape.mark57, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19480,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 42), (blockIndex 58), ByShape.mark42, ByShape.mark58, ByShape.template45, [
       (EN.Certificate.SharedKeys.v08038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 42), (blockIndex 59), ByShape.mark42, ByShape.mark59, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19475,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 42), (blockIndex 60), ByShape.mark42, ByShape.mark60, ByShape.template46, [
       (EN.Certificate.SharedKeys.v19476,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 42), (blockIndex 61), ByShape.mark42, ByShape.mark61, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 42), (blockIndex 62), ByShape.mark42, ByShape.mark62, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 42), (blockIndex 63), ByShape.mark42, ByShape.mark63, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 42), (blockIndex 64), ByShape.mark42, ByShape.mark64, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 42), (blockIndex 65), ByShape.mark42, ByShape.mark65, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v28047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 42), (blockIndex 66), ByShape.mark42, ByShape.mark66, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 42), (blockIndex 67), ByShape.mark42, ByShape.mark67, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v28063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 42), (blockIndex 68), ByShape.mark42, ByShape.mark68, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v28063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 42), (blockIndex 69), ByShape.mark42, ByShape.mark69, ByShape.template47, [
       (EN.Certificate.SharedKeys.v19994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v28062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 42), (blockIndex 70), ByShape.mark42, ByShape.mark70, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 42), (blockIndex 71), ByShape.mark42, ByShape.mark71, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v29285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9792
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9824


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 72), ByShape.mark42, ByShape.mark72, ByShape.template48, [
      (EN.Certificate.SharedKeys.v20445,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
      (EN.Certificate.SharedKeys.v29304,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 42), (blockIndex 73), ByShape.mark42, ByShape.mark73, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 42), (blockIndex 74), ByShape.mark42, ByShape.mark74, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20441,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 42), (blockIndex 75), ByShape.mark42, ByShape.mark75, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 42), (blockIndex 76), ByShape.mark42, ByShape.mark76, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 42), (blockIndex 77), ByShape.mark42, ByShape.mark77, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 42), (blockIndex 78), ByShape.mark42, ByShape.mark78, ByShape.template48, [
       (EN.Certificate.SharedKeys.v20448,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 42), (blockIndex 79), ByShape.mark42, ByShape.mark79, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 80), ByShape.mark42, ByShape.mark80, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 81), ByShape.mark42, ByShape.mark81, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 82), ByShape.mark42, ByShape.mark82, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 83), ByShape.mark42, ByShape.mark83, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 84), ByShape.mark42, ByShape.mark84, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 85), ByShape.mark42, ByShape.mark85, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 86), ByShape.mark42, ByShape.mark86, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 87), ByShape.mark42, ByShape.mark87, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 88), ByShape.mark42, ByShape.mark88, ByShape.template49, [
       (EN.Certificate.SharedKeys.v20643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 89), ByShape.mark42, ByShape.mark89, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 42), (blockIndex 90), ByShape.mark42, ByShape.mark90, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 42), (blockIndex 91), ByShape.mark42, ByShape.mark91, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07932,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 42), (blockIndex 92), ByShape.mark42, ByShape.mark92, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 42), (blockIndex 93), ByShape.mark42, ByShape.mark93, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 42), (blockIndex 94), ByShape.mark42, ByShape.mark94, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 42), (blockIndex 95), ByShape.mark42, ByShape.mark95, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 42), (blockIndex 96), ByShape.mark42, ByShape.mark96, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 42), (blockIndex 97), ByShape.mark42, ByShape.mark97, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 42), (blockIndex 98), ByShape.mark42, ByShape.mark98, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 42), (blockIndex 99), ByShape.mark42, ByShape.mark99, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 42), (blockIndex 100), ByShape.mark42, ByShape.mark100, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 42), (blockIndex 101), ByShape.mark42, ByShape.mark101, ByShape.template50, [
       (EN.Certificate.SharedKeys.v08037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 42), (blockIndex 102), ByShape.mark42, ByShape.mark102, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20094,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 42), (blockIndex 103), ByShape.mark42, ByShape.mark103, ByShape.template51, [
       (EN.Certificate.SharedKeys.v20095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v29807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove782)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9824
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9856


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 104), ByShape.mark42, ByShape.mark104, ByShape.template52, [
      (EN.Certificate.SharedKeys.v20319,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
      (EN.Certificate.SharedKeys.v29862,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 42), (blockIndex 105), ByShape.mark42, ByShape.mark105, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 42), (blockIndex 106), ByShape.mark42, ByShape.mark106, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 42), (blockIndex 107), ByShape.mark42, ByShape.mark107, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 42), (blockIndex 108), ByShape.mark42, ByShape.mark108, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 42), (blockIndex 109), ByShape.mark42, ByShape.mark109, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 42), (blockIndex 110), ByShape.mark42, ByShape.mark110, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 42), (blockIndex 111), ByShape.mark42, ByShape.mark111, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 42), (blockIndex 112), ByShape.mark42, ByShape.mark112, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v29894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 42), (blockIndex 113), ByShape.mark42, ByShape.mark113, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20503,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 42), (blockIndex 114), ByShape.mark42, ByShape.mark114, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20515,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 42), (blockIndex 115), ByShape.mark42, ByShape.mark115, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20514,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 42), (blockIndex 116), ByShape.mark42, ByShape.mark116, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20516,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 42), (blockIndex 117), ByShape.mark42, ByShape.mark117, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20511,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 42), (blockIndex 118), ByShape.mark42, ByShape.mark118, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20513,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 42), (blockIndex 119), ByShape.mark42, ByShape.mark119, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20512,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 42), (blockIndex 120), ByShape.mark42, ByShape.mark120, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20517,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 42), (blockIndex 121), ByShape.mark42, ByShape.mark121, ByShape.template53, [
       (EN.Certificate.SharedKeys.v20518,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v30055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 42), (blockIndex 122), ByShape.mark42, ByShape.mark122, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 42), (blockIndex 123), ByShape.mark42, ByShape.mark123, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 42), (blockIndex 124), ByShape.mark42, ByShape.mark124, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 42), (blockIndex 125), ByShape.mark42, ByShape.mark125, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 42), (blockIndex 126), ByShape.mark42, ByShape.mark126, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v30164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 42), (blockIndex 127), ByShape.mark42, ByShape.mark127, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30215,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 42), (blockIndex 128), ByShape.mark42, ByShape.mark128, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 42), (blockIndex 129), ByShape.mark42, ByShape.mark129, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30209,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 42), (blockIndex 130), ByShape.mark42, ByShape.mark130, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 42), (blockIndex 131), ByShape.mark42, ByShape.mark131, ByShape.template54, [
       (EN.Certificate.SharedKeys.v20751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v30218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 42), (blockIndex 132), ByShape.mark42, ByShape.mark132, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 42), (blockIndex 133), ByShape.mark42, ByShape.mark133, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 42), (blockIndex 134), ByShape.mark42, ByShape.mark134, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 42), (blockIndex 135), ByShape.mark42, ByShape.mark135, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9856
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9888


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 136), ByShape.mark42, ByShape.mark136, ByShape.template55, [
      (EN.Certificate.SharedKeys.v23760,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
      (EN.Certificate.SharedKeys.v33634,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 42), (blockIndex 137), ByShape.mark42, ByShape.mark137, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 42), (blockIndex 138), ByShape.mark42, ByShape.mark138, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23762,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 42), (blockIndex 139), ByShape.mark42, ByShape.mark139, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23763,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 42), (blockIndex 140), ByShape.mark42, ByShape.mark140, ByShape.template55, [
       (EN.Certificate.SharedKeys.v23764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 42), (blockIndex 141), ByShape.mark42, ByShape.mark141, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 42), (blockIndex 142), ByShape.mark42, ByShape.mark142, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 42), (blockIndex 143), ByShape.mark42, ByShape.mark143, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 42), (blockIndex 144), ByShape.mark42, ByShape.mark144, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 42), (blockIndex 145), ByShape.mark42, ByShape.mark145, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v33758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 42), (blockIndex 146), ByShape.mark42, ByShape.mark146, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 42), (blockIndex 147), ByShape.mark42, ByShape.mark147, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 42), (blockIndex 148), ByShape.mark42, ByShape.mark148, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 42), (blockIndex 149), ByShape.mark42, ByShape.mark149, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v33806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 42), (blockIndex 150), ByShape.mark42, ByShape.mark150, ByShape.template56, [
       (EN.Certificate.SharedKeys.v23904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 42), (blockIndex 151), ByShape.mark42, ByShape.mark151, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 42), (blockIndex 152), ByShape.mark42, ByShape.mark152, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v34122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 42), (blockIndex 153), ByShape.mark42, ByShape.mark153, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 42), (blockIndex 154), ByShape.mark42, ByShape.mark154, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 42), (blockIndex 155), ByShape.mark42, ByShape.mark155, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 42), (blockIndex 156), ByShape.mark42, ByShape.mark156, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 42), (blockIndex 157), ByShape.mark42, ByShape.mark157, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 42), (blockIndex 158), ByShape.mark42, ByShape.mark158, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23995,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 42), (blockIndex 159), ByShape.mark42, ByShape.mark159, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 42), (blockIndex 160), ByShape.mark42, ByShape.mark160, ByShape.template57, [
       (EN.Certificate.SharedKeys.v23997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 42), (blockIndex 161), ByShape.mark42, ByShape.mark161, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 42), (blockIndex 162), ByShape.mark42, ByShape.mark162, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 42), (blockIndex 163), ByShape.mark42, ByShape.mark163, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 42), (blockIndex 164), ByShape.mark42, ByShape.mark164, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 42), (blockIndex 165), ByShape.mark42, ByShape.mark165, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v34306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 42), (blockIndex 166), ByShape.mark42, ByShape.mark166, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 42), (blockIndex 167), ByShape.mark42, ByShape.mark167, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9888
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9920


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 168), ByShape.mark42, ByShape.mark168, ByShape.template58, [
      (EN.Certificate.SharedKeys.v24085,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
      (EN.Certificate.SharedKeys.v34356,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 42), (blockIndex 169), ByShape.mark42, ByShape.mark169, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 42), (blockIndex 170), ByShape.mark42, ByShape.mark170, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 42), (blockIndex 171), ByShape.mark42, ByShape.mark171, ByShape.template58, [
       (EN.Certificate.SharedKeys.v24089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v34367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove822)]⟩,
     ⟨(blockIndex 42), (blockIndex 172), ByShape.mark42, ByShape.mark172, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 42), (blockIndex 173), ByShape.mark42, ByShape.mark173, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35007,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 42), (blockIndex 174), ByShape.mark42, ByShape.mark174, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07931,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 42), (blockIndex 175), ByShape.mark42, ByShape.mark175, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35014,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 42), (blockIndex 176), ByShape.mark42, ByShape.mark176, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07963,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 42), (blockIndex 177), ByShape.mark42, ByShape.mark177, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 42), (blockIndex 178), ByShape.mark42, ByShape.mark178, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 42), (blockIndex 179), ByShape.mark42, ByShape.mark179, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24816,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 42), (blockIndex 180), ByShape.mark42, ByShape.mark180, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 42), (blockIndex 181), ByShape.mark42, ByShape.mark181, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 42), (blockIndex 182), ByShape.mark42, ByShape.mark182, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 42), (blockIndex 183), ByShape.mark42, ByShape.mark183, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 42), (blockIndex 184), ByShape.mark42, ByShape.mark184, ByShape.template59, [
       (EN.Certificate.SharedKeys.v08036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 42), (blockIndex 185), ByShape.mark42, ByShape.mark185, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 42), (blockIndex 186), ByShape.mark42, ByShape.mark186, ByShape.template60, [
       (EN.Certificate.SharedKeys.v24848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v35034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 42), (blockIndex 187), ByShape.mark42, ByShape.mark187, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 42), (blockIndex 188), ByShape.mark42, ByShape.mark188, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35107,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 42), (blockIndex 189), ByShape.mark42, ByShape.mark189, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 42), (blockIndex 190), ByShape.mark42, ByShape.mark190, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v35119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 42), (blockIndex 191), ByShape.mark42, ByShape.mark191, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 42), (blockIndex 192), ByShape.mark42, ByShape.mark192, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35125,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 42), (blockIndex 193), ByShape.mark42, ByShape.mark193, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35126,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 42), (blockIndex 194), ByShape.mark42, ByShape.mark194, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 42), (blockIndex 195), ByShape.mark42, ByShape.mark195, ByShape.template61, [
       (EN.Certificate.SharedKeys.v25050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v35127,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 42), (blockIndex 196), ByShape.mark42, ByShape.mark196, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 42), (blockIndex 197), ByShape.mark42, ByShape.mark197, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 42), (blockIndex 198), ByShape.mark42, ByShape.mark198, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 42), (blockIndex 199), ByShape.mark42, ByShape.mark199, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v35319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9920
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9952


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 200), ByShape.mark42, ByShape.mark200, ByShape.template62, [
      (EN.Certificate.SharedKeys.v25408,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
      (EN.Certificate.SharedKeys.v35330,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 42), (blockIndex 201), ByShape.mark42, ByShape.mark201, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25399,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 42), (blockIndex 202), ByShape.mark42, ByShape.mark202, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 42), (blockIndex 203), ByShape.mark42, ByShape.mark203, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 42), (blockIndex 204), ByShape.mark42, ByShape.mark204, ByShape.template62, [
       (EN.Certificate.SharedKeys.v25414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 42), (blockIndex 205), ByShape.mark42, ByShape.mark205, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25533,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35400,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 42), (blockIndex 206), ByShape.mark42, ByShape.mark206, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25542,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 42), (blockIndex 207), ByShape.mark42, ByShape.mark207, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25559,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 42), (blockIndex 208), ByShape.mark42, ByShape.mark208, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25551,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 42), (blockIndex 209), ByShape.mark42, ByShape.mark209, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25551,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v35409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 42), (blockIndex 210), ByShape.mark42, ByShape.mark210, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25570,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 42), (blockIndex 211), ByShape.mark42, ByShape.mark211, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 42), (blockIndex 212), ByShape.mark42, ByShape.mark212, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v35438,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 42), (blockIndex 213), ByShape.mark42, ByShape.mark213, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 42), (blockIndex 214), ByShape.mark42, ByShape.mark214, ByShape.template63, [
       (EN.Certificate.SharedKeys.v25574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 42), (blockIndex 215), ByShape.mark42, ByShape.mark215, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 42), (blockIndex 216), ByShape.mark42, ByShape.mark216, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 42), (blockIndex 217), ByShape.mark42, ByShape.mark217, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 42), (blockIndex 218), ByShape.mark42, ByShape.mark218, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 42), (blockIndex 219), ByShape.mark42, ByShape.mark219, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 42), (blockIndex 220), ByShape.mark42, ByShape.mark220, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 42), (blockIndex 221), ByShape.mark42, ByShape.mark221, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 42), (blockIndex 222), ByShape.mark42, ByShape.mark222, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 42), (blockIndex 223), ByShape.mark42, ByShape.mark223, ByShape.template64, [
       (EN.Certificate.SharedKeys.v27918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v35810,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 42), (blockIndex 224), ByShape.mark42, ByShape.mark224, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 42), (blockIndex 225), ByShape.mark42, ByShape.mark225, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 42), (blockIndex 226), ByShape.mark42, ByShape.mark226, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 42), (blockIndex 227), ByShape.mark42, ByShape.mark227, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 42), (blockIndex 228), ByShape.mark42, ByShape.mark228, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35832,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 42), (blockIndex 229), ByShape.mark42, ByShape.mark229, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 42), (blockIndex 230), ByShape.mark42, ByShape.mark230, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 42), (blockIndex 231), ByShape.mark42, ByShape.mark231, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v35856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9952
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives9984


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 232), ByShape.mark42, ByShape.mark232, ByShape.template65, [
      (EN.Certificate.SharedKeys.v28062,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove309),
      (EN.Certificate.SharedKeys.v35854,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 42), (blockIndex 233), ByShape.mark42, ByShape.mark233, ByShape.template65, [
       (EN.Certificate.SharedKeys.v28064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v35855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 42), (blockIndex 234), ByShape.mark42, ByShape.mark234, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 42), (blockIndex 235), ByShape.mark42, ByShape.mark235, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 42), (blockIndex 236), ByShape.mark42, ByShape.mark236, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 42), (blockIndex 237), ByShape.mark42, ByShape.mark237, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 42), (blockIndex 238), ByShape.mark42, ByShape.mark238, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 42), (blockIndex 239), ByShape.mark42, ByShape.mark239, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 42), (blockIndex 240), ByShape.mark42, ByShape.mark240, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 42), (blockIndex 241), ByShape.mark42, ByShape.mark241, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 42), (blockIndex 242), ByShape.mark42, ByShape.mark242, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 42), (blockIndex 243), ByShape.mark42, ByShape.mark243, ByShape.template66, [
       (EN.Certificate.SharedKeys.v29325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v36079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 42), (blockIndex 244), ByShape.mark42, ByShape.mark244, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 42), (blockIndex 245), ByShape.mark42, ByShape.mark245, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 42), (blockIndex 246), ByShape.mark42, ByShape.mark246, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 42), (blockIndex 247), ByShape.mark42, ByShape.mark247, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 42), (blockIndex 248), ByShape.mark42, ByShape.mark248, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36102,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove963)]⟩,
     ⟨(blockIndex 42), (blockIndex 249), ByShape.mark42, ByShape.mark249, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36129,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 42), (blockIndex 250), ByShape.mark42, ByShape.mark250, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36130,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 42), (blockIndex 251), ByShape.mark42, ByShape.mark251, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36126,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 42), (blockIndex 252), ByShape.mark42, ByShape.mark252, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 42), (blockIndex 253), ByShape.mark42, ByShape.mark253, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36131,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 42), (blockIndex 254), ByShape.mark42, ByShape.mark254, ByShape.template67, [
       (EN.Certificate.SharedKeys.v29638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v36132,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 42), (blockIndex 255), ByShape.mark42, ByShape.mark255, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 42), (blockIndex 256), ByShape.mark42, ByShape.mark256, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 42), (blockIndex 257), ByShape.mark42, ByShape.mark257, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 42), (blockIndex 258), ByShape.mark42, ByShape.mark258, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 42), (blockIndex 259), ByShape.mark42, ByShape.mark259, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 42), (blockIndex 260), ByShape.mark42, ByShape.mark260, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 42), (blockIndex 261), ByShape.mark42, ByShape.mark261, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 42), (blockIndex 262), ByShape.mark42, ByShape.mark262, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 42), (blockIndex 263), ByShape.mark42, ByShape.mark263, ByShape.template68, [
       (EN.Certificate.SharedKeys.v29809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove465),
       (EN.Certificate.SharedKeys.v36201,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1119)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives9984
end
end
