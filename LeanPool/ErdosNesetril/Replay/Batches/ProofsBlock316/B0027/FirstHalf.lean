/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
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

/- ENReplay.Batches.ProofsBlock316.B0027 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6336


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 80), (blockIndex 125), ByShape.mark80, ByShape.mark125, ByShape.template328, [
      (EN.Certificate.SharedKeys.v22435,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
      (EN.Certificate.SharedKeys.v24436,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 80), (blockIndex 126), ByShape.mark80, ByShape.mark126, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 80), (blockIndex 127), ByShape.mark80, ByShape.mark127, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22436,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24432,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 80), (blockIndex 128), ByShape.mark80, ByShape.mark128, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24444,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 80), (blockIndex 129), ByShape.mark80, ByShape.mark129, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22442,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24441,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 80), (blockIndex 131), ByShape.mark80, ByShape.mark131, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22440,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24440,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 80), (blockIndex 145), ByShape.mark80, ByShape.mark145, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24455,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v24614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 80), (blockIndex 146), ByShape.mark80, ByShape.mark146, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24456,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v24615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 80), (blockIndex 147), ByShape.mark80, ByShape.mark147, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24456,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v24602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 80), (blockIndex 148), ByShape.mark80, ByShape.mark148, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove340),
       (EN.Certificate.SharedKeys.v24619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 80), (blockIndex 149), ByShape.mark80, ByShape.mark149, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove342),
       (EN.Certificate.SharedKeys.v24617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 80), (blockIndex 150), ByShape.mark80, ByShape.mark150, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v24988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 80), (blockIndex 151), ByShape.mark80, ByShape.mark151, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v24997,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 80), (blockIndex 152), ByShape.mark80, ByShape.mark152, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v24996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 80), (blockIndex 153), ByShape.mark80, ByShape.mark153, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v24998,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 80), (blockIndex 154), ByShape.mark80, ByShape.mark154, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v25002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 80), (blockIndex 155), ByShape.mark80, ByShape.mark155, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24574,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v24999,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 80), (blockIndex 156), ByShape.mark80, ByShape.mark156, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v25001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 80), (blockIndex 157), ByShape.mark80, ByShape.mark157, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25026,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 80), (blockIndex 158), ByShape.mark80, ByShape.mark158, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove355),
       (EN.Certificate.SharedKeys.v25035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 80), (blockIndex 159), ByShape.mark80, ByShape.mark159, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 80), (blockIndex 160), ByShape.mark80, ByShape.mark160, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 80), (blockIndex 161), ByShape.mark80, ByShape.mark161, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove355),
       (EN.Certificate.SharedKeys.v25019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 80), (blockIndex 162), ByShape.mark80, ByShape.mark162, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25040,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 80), (blockIndex 163), ByShape.mark80, ByShape.mark163, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25037,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 80), (blockIndex 164), ByShape.mark80, ByShape.mark164, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove355),
       (EN.Certificate.SharedKeys.v25039,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 80), (blockIndex 180), ByShape.mark80, ByShape.mark180, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25491,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 80), (blockIndex 182), ByShape.mark80, ByShape.mark182, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25238,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25499,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 80), (blockIndex 183), ByShape.mark80, ByShape.mark183, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25241,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25500,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 80), (blockIndex 184), ByShape.mark80, ByShape.mark184, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25245,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25505,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 80), (blockIndex 185), ByShape.mark80, ByShape.mark185, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25242,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25502,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 80), (blockIndex 187), ByShape.mark80, ByShape.mark187, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25243,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25503,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6336
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6368


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 80), (blockIndex 188), ByShape.mark80, ByShape.mark188, ByShape.template335, [
      (EN.Certificate.SharedKeys.v25279,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
      (EN.Certificate.SharedKeys.v25549,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 80), (blockIndex 190), ByShape.mark80, ByShape.mark190, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25278,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25557,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 80), (blockIndex 191), ByShape.mark80, ByShape.mark191, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25281,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 80), (blockIndex 192), ByShape.mark80, ByShape.mark192, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25271,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25531,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 80), (blockIndex 193), ByShape.mark80, ByShape.mark193, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25285,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 80), (blockIndex 194), ByShape.mark80, ByShape.mark194, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25282,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25560,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 80), (blockIndex 196), ByShape.mark80, ByShape.mark196, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25283,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25561,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 80), (blockIndex 197), ByShape.mark80, ByShape.mark197, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 80), (blockIndex 199), ByShape.mark80, ByShape.mark199, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24562,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25246,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 80), (blockIndex 200), ByShape.mark80, ByShape.mark200, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25248,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 80), (blockIndex 201), ByShape.mark80, ByShape.mark201, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25252,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 80), (blockIndex 202), ByShape.mark80, ByShape.mark202, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24566,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25249,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 80), (blockIndex 203), ByShape.mark80, ByShape.mark203, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25251,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 80), (blockIndex 204), ByShape.mark80, ByShape.mark204, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25279,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 80), (blockIndex 206), ByShape.mark80, ByShape.mark206, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24599,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25286,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 80), (blockIndex 207), ByShape.mark80, ByShape.mark207, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25288,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 80), (blockIndex 208), ByShape.mark80, ByShape.mark208, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25272,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 80), (blockIndex 209), ByShape.mark80, ByShape.mark209, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25292,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 80), (blockIndex 210), ByShape.mark80, ByShape.mark210, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25289,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 80), (blockIndex 211), ByShape.mark80, ByShape.mark211, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25291,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 80), (blockIndex 212), ByShape.mark80, ByShape.mark212, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25481,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 80), (blockIndex 213), ByShape.mark80, ByShape.mark213, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25491,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 80), (blockIndex 214), ByShape.mark80, ByShape.mark214, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24986,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25489,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 80), (blockIndex 215), ByShape.mark80, ByShape.mark215, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 80), (blockIndex 216), ByShape.mark80, ByShape.mark216, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24995,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25497,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 80), (blockIndex 217), ByShape.mark80, ByShape.mark217, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24992,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 80), (blockIndex 218), ByShape.mark80, ByShape.mark218, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25494,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 80), (blockIndex 219), ByShape.mark80, ByShape.mark219, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24993,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25496,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 80), (blockIndex 220), ByShape.mark80, ByShape.mark220, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25025,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25539,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 80), (blockIndex 221), ByShape.mark80, ByShape.mark221, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25026,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25549,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 80), (blockIndex 222), ByShape.mark80, ByShape.mark222, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25024,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25547,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 80), (blockIndex 223), ByShape.mark80, ByShape.mark223, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25028,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25550,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6368
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6400


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 80), (blockIndex 224), ByShape.mark80, ByShape.mark224, ByShape.template339, [
      (EN.Certificate.SharedKeys.v25018,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
      (EN.Certificate.SharedKeys.v25530,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 80), (blockIndex 225), ByShape.mark80, ByShape.mark225, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25555,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 80), (blockIndex 226), ByShape.mark80, ByShape.mark226, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25030,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25551,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 80), (blockIndex 227), ByShape.mark80, ByShape.mark227, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25029,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25552,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 80), (blockIndex 228), ByShape.mark80, ByShape.mark228, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25031,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25554,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 80), (blockIndex 246), ByShape.mark80, ByShape.mark246, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25481,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25587,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 80), (blockIndex 248), ByShape.mark80, ByShape.mark248, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25480,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25586,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 80), (blockIndex 249), ByShape.mark80, ByShape.mark249, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25483,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 80), (blockIndex 250), ByShape.mark80, ByShape.mark250, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25488,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 80), (blockIndex 251), ByShape.mark80, ByShape.mark251, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25591,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 80), (blockIndex 253), ByShape.mark80, ByShape.mark253, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25484,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25590,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 80), (blockIndex 254), ByShape.mark80, ByShape.mark254, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25486,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 80), (blockIndex 255), ByShape.mark80, ByShape.mark255, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25539,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 80), (blockIndex 257), ByShape.mark80, ByShape.mark257, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25538,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 80), (blockIndex 258), ByShape.mark80, ByShape.mark258, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25541,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 80), (blockIndex 259), ByShape.mark80, ByShape.mark259, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25529,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 80), (blockIndex 260), ByShape.mark80, ByShape.mark260, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25546,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 80), (blockIndex 261), ByShape.mark80, ByShape.mark261, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25543,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 80), (blockIndex 263), ByShape.mark80, ByShape.mark263, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25542,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 80), (blockIndex 264), ByShape.mark80, ByShape.mark264, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25544,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 81), (blockIndex 81), ByShape.mark81, ByShape.mark81, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16852,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v21745,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 81), (blockIndex 82), ByShape.mark81, ByShape.mark82, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v21741,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 81), (blockIndex 83), ByShape.mark81, ByShape.mark83, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16854,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v21746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 81), (blockIndex 84), ByShape.mark81, ByShape.mark84, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16853,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v21747,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove733)]⟩,
     ⟨(blockIndex 81), (blockIndex 85), ByShape.mark81, ByShape.mark85, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18256,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 81), (blockIndex 86), ByShape.mark81, ByShape.mark86, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18263,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22375,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 81), (blockIndex 87), ByShape.mark81, ByShape.mark87, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18256,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 81), (blockIndex 88), ByShape.mark81, ByShape.mark88, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18268,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 81), (blockIndex 89), ByShape.mark81, ByShape.mark89, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18270,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 81), (blockIndex 90), ByShape.mark81, ByShape.mark90, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18269,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 81), (blockIndex 91), ByShape.mark81, ByShape.mark91, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18269,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 81), (blockIndex 92), ByShape.mark81, ByShape.mark92, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6400
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6432


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 93), ByShape.mark81, ByShape.mark93, ByShape.template324, [
      (EN.Certificate.SharedKeys.v18360,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
      (EN.Certificate.SharedKeys.v22462,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 81), (blockIndex 94), ByShape.mark81, ByShape.mark94, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22455,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 81), (blockIndex 95), ByShape.mark81, ByShape.mark95, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18365,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22467,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 81), (blockIndex 96), ByShape.mark81, ByShape.mark96, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18355,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 81), (blockIndex 97), ByShape.mark81, ByShape.mark97, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22469,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 81), (blockIndex 98), ByShape.mark81, ByShape.mark98, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22468,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 81), (blockIndex 99), ByShape.mark81, ByShape.mark99, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22470,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 81), (blockIndex 115), ByShape.mark81, ByShape.mark115, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24415,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 81), (blockIndex 117), ByShape.mark81, ByShape.mark117, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24415,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 81), (blockIndex 118), ByShape.mark81, ByShape.mark118, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24421,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 81), (blockIndex 119), ByShape.mark81, ByShape.mark119, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24423,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 81), (blockIndex 120), ByShape.mark81, ByShape.mark120, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24422,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 81), (blockIndex 122), ByShape.mark81, ByShape.mark122, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24422,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 81), (blockIndex 123), ByShape.mark81, ByShape.mark123, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22455,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 81), (blockIndex 125), ByShape.mark81, ByShape.mark125, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 81), (blockIndex 126), ByShape.mark81, ByShape.mark126, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22467,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24445,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 81), (blockIndex 127), ByShape.mark81, ByShape.mark127, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24433,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 81), (blockIndex 128), ByShape.mark81, ByShape.mark128, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22471,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 81), (blockIndex 129), ByShape.mark81, ByShape.mark129, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22470,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24446,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 81), (blockIndex 131), ByShape.mark81, ByShape.mark131, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22468,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24446,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 81), (blockIndex 145), ByShape.mark81, ByShape.mark145, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24456,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v24615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 81), (blockIndex 147), ByShape.mark81, ByShape.mark147, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24457,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v24603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 81), (blockIndex 148), ByShape.mark81, ByShape.mark148, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v24619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 81), (blockIndex 149), ByShape.mark81, ByShape.mark149, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24458,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v24618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 81), (blockIndex 150), ByShape.mark81, ByShape.mark150, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v24990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 81), (blockIndex 151), ByShape.mark81, ByShape.mark151, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v24998,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 81), (blockIndex 152), ByShape.mark81, ByShape.mark152, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v24998,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 81), (blockIndex 153), ByShape.mark81, ByShape.mark153, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v25004,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 81), (blockIndex 154), ByShape.mark81, ByShape.mark154, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v25007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 81), (blockIndex 155), ByShape.mark81, ByShape.mark155, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24580,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v25005,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 81), (blockIndex 156), ByShape.mark81, ByShape.mark156, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v25006,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 81), (blockIndex 157), ByShape.mark81, ByShape.mark157, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25028,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6432
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6464


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 158), ByShape.mark81, ByShape.mark158, ByShape.template331, [
      (EN.Certificate.SharedKeys.v24615,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
      (EN.Certificate.SharedKeys.v25036,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 81), (blockIndex 159), ByShape.mark81, ByShape.mark159, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 81), (blockIndex 160), ByShape.mark81, ByShape.mark160, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25042,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 81), (blockIndex 161), ByShape.mark81, ByShape.mark161, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove355),
       (EN.Certificate.SharedKeys.v25020,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 81), (blockIndex 162), ByShape.mark81, ByShape.mark162, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25045,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 81), (blockIndex 163), ByShape.mark81, ByShape.mark163, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25043,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 81), (blockIndex 164), ByShape.mark81, ByShape.mark164, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 81), (blockIndex 180), ByShape.mark81, ByShape.mark180, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25248,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 81), (blockIndex 182), ByShape.mark81, ByShape.mark182, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25241,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25500,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 81), (blockIndex 183), ByShape.mark81, ByShape.mark183, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25254,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25506,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 81), (blockIndex 184), ByShape.mark81, ByShape.mark184, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25258,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25511,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 81), (blockIndex 185), ByShape.mark81, ByShape.mark185, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25255,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25508,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 81), (blockIndex 187), ByShape.mark81, ByShape.mark187, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25256,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25509,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 81), (blockIndex 188), ByShape.mark81, ByShape.mark188, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25288,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25550,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 81), (blockIndex 190), ByShape.mark81, ByShape.mark190, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25281,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 81), (blockIndex 191), ByShape.mark81, ByShape.mark191, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25294,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 81), (blockIndex 192), ByShape.mark81, ByShape.mark192, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25273,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25532,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 81), (blockIndex 193), ByShape.mark81, ByShape.mark193, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25298,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 81), (blockIndex 194), ByShape.mark81, ByShape.mark194, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25295,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25566,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 81), (blockIndex 196), ByShape.mark81, ByShape.mark196, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25296,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25567,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 81), (blockIndex 197), ByShape.mark81, ByShape.mark197, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25241,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 81), (blockIndex 199), ByShape.mark81, ByShape.mark199, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25248,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 81), (blockIndex 200), ByShape.mark81, ByShape.mark200, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25254,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 81), (blockIndex 201), ByShape.mark81, ByShape.mark201, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25257,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 81), (blockIndex 202), ByShape.mark81, ByShape.mark202, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24580,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25255,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 81), (blockIndex 203), ByShape.mark81, ByShape.mark203, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25256,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 81), (blockIndex 204), ByShape.mark81, ByShape.mark204, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25281,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 81), (blockIndex 206), ByShape.mark81, ByShape.mark206, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25288,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 81), (blockIndex 207), ByShape.mark81, ByShape.mark207, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25294,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 81), (blockIndex 208), ByShape.mark81, ByShape.mark208, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v25273,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 81), (blockIndex 209), ByShape.mark81, ByShape.mark209, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25297,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 81), (blockIndex 210), ByShape.mark81, ByShape.mark210, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25295,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6464
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6496


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 211), ByShape.mark81, ByShape.mark211, ByShape.template337, [
      (EN.Certificate.SharedKeys.v24618,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
      (EN.Certificate.SharedKeys.v25296,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 81), (blockIndex 212), ByShape.mark81, ByShape.mark212, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25483,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 81), (blockIndex 213), ByShape.mark81, ByShape.mark213, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24998,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25500,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 81), (blockIndex 214), ByShape.mark81, ByShape.mark214, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 81), (blockIndex 215), ByShape.mark81, ByShape.mark215, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25004,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25506,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 81), (blockIndex 216), ByShape.mark81, ByShape.mark216, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25510,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 81), (blockIndex 217), ByShape.mark81, ByShape.mark217, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25005,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25507,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 81), (blockIndex 218), ByShape.mark81, ByShape.mark218, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25005,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25508,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 81), (blockIndex 219), ByShape.mark81, ByShape.mark219, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25006,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25509,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 81), (blockIndex 220), ByShape.mark81, ByShape.mark220, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25028,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25541,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 81), (blockIndex 221), ByShape.mark81, ByShape.mark221, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 81), (blockIndex 222), ByShape.mark81, ByShape.mark222, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25028,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25550,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 81), (blockIndex 223), ByShape.mark81, ByShape.mark223, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25042,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 81), (blockIndex 224), ByShape.mark81, ByShape.mark224, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25020,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25532,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 81), (blockIndex 225), ByShape.mark81, ByShape.mark225, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25045,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 81), (blockIndex 226), ByShape.mark81, ByShape.mark226, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25043,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25565,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 81), (blockIndex 227), ByShape.mark81, ByShape.mark227, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25043,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25566,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 81), (blockIndex 228), ByShape.mark81, ByShape.mark228, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25567,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 81), (blockIndex 246), ByShape.mark81, ByShape.mark246, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 81), (blockIndex 248), ByShape.mark81, ByShape.mark248, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25483,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 81), (blockIndex 249), ByShape.mark81, ByShape.mark249, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25506,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25596,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 81), (blockIndex 250), ByShape.mark81, ByShape.mark250, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25511,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 81), (blockIndex 251), ByShape.mark81, ByShape.mark251, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25508,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 81), (blockIndex 253), ByShape.mark81, ByShape.mark253, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25507,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 81), (blockIndex 254), ByShape.mark81, ByShape.mark254, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25509,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 81), (blockIndex 255), ByShape.mark81, ByShape.mark255, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25550,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 81), (blockIndex 257), ByShape.mark81, ByShape.mark257, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25541,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 81), (blockIndex 258), ByShape.mark81, ByShape.mark258, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 81), (blockIndex 259), ByShape.mark81, ByShape.mark259, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25532,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 81), (blockIndex 260), ByShape.mark81, ByShape.mark260, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 81), (blockIndex 261), ByShape.mark81, ByShape.mark261, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25566,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 81), (blockIndex 263), ByShape.mark81, ByShape.mark263, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25565,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1024)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6496
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6528


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 264), ByShape.mark81, ByShape.mark264, ByShape.template343, [
      (EN.Certificate.SharedKeys.v25567,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
      (EN.Certificate.SharedKeys.v25616,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 82), (blockIndex 82), ByShape.mark82, ByShape.mark82, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16847,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v21740,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 82), (blockIndex 83), ByShape.mark82, ByShape.mark83, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v21742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 82), (blockIndex 84), ByShape.mark82, ByShape.mark84, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16850,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v21744,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove734)]⟩,
     ⟨(blockIndex 82), (blockIndex 85), ByShape.mark82, ByShape.mark85, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18254,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 82), (blockIndex 86), ByShape.mark82, ByShape.mark86, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18262,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 82), (blockIndex 87), ByShape.mark82, ByShape.mark87, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18255,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 82), (blockIndex 88), ByShape.mark82, ByShape.mark88, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18263,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 82), (blockIndex 89), ByShape.mark82, ByShape.mark89, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18265,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22370,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 82), (blockIndex 90), ByShape.mark82, ByShape.mark90, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18264,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22369,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 82), (blockIndex 91), ByShape.mark82, ByShape.mark91, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18266,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22372,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 82), (blockIndex 92), ByShape.mark82, ByShape.mark92, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 82), (blockIndex 93), ByShape.mark82, ByShape.mark93, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 82), (blockIndex 94), ByShape.mark82, ByShape.mark94, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22453,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 82), (blockIndex 95), ByShape.mark82, ByShape.mark95, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22455,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 82), (blockIndex 96), ByShape.mark82, ByShape.mark96, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18354,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22445,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 82), (blockIndex 97), ByShape.mark82, ByShape.mark97, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22457,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 82), (blockIndex 98), ByShape.mark82, ByShape.mark98, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18361,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22456,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 82), (blockIndex 99), ByShape.mark82, ByShape.mark99, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 82), (blockIndex 115), ByShape.mark82, ByShape.mark115, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24413,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 82), (blockIndex 117), ByShape.mark82, ByShape.mark117, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24414,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 82), (blockIndex 118), ByShape.mark82, ByShape.mark118, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22375,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24415,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 82), (blockIndex 119), ByShape.mark82, ByShape.mark119, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24420,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 82), (blockIndex 120), ByShape.mark82, ByShape.mark120, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22378,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24417,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 82), (blockIndex 122), ByShape.mark82, ByShape.mark122, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22376,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24418,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 82), (blockIndex 123), ByShape.mark82, ByShape.mark123, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 82), (blockIndex 125), ByShape.mark82, ByShape.mark125, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 82), (blockIndex 126), ByShape.mark82, ByShape.mark126, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22462,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 82), (blockIndex 127), ByShape.mark82, ByShape.mark127, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22446,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24432,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 82), (blockIndex 128), ByShape.mark82, ByShape.mark128, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22466,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24444,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 82), (blockIndex 129), ByShape.mark82, ByShape.mark129, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22465,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24441,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 82), (blockIndex 131), ByShape.mark82, ByShape.mark131, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22463,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24442,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove766)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6528
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6560


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 82), (blockIndex 147), ByShape.mark82, ByShape.mark147, ByShape.template329, [
      (EN.Certificate.SharedKeys.v24456,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove346),
      (EN.Certificate.SharedKeys.v24600,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 82), (blockIndex 148), ByShape.mark82, ByShape.mark148, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove347),
       (EN.Certificate.SharedKeys.v24607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 82), (blockIndex 149), ByShape.mark82, ByShape.mark149, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove345),
       (EN.Certificate.SharedKeys.v24606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 82), (blockIndex 150), ByShape.mark82, ByShape.mark150, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v24987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 82), (blockIndex 151), ByShape.mark82, ByShape.mark151, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v24988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 82), (blockIndex 152), ByShape.mark82, ByShape.mark152, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24571,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v24989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 82), (blockIndex 153), ByShape.mark82, ByShape.mark153, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v24990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 82), (blockIndex 154), ByShape.mark82, ByShape.mark154, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v24995,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 82), (blockIndex 155), ByShape.mark82, ByShape.mark155, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24574,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v24992,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 82), (blockIndex 156), ByShape.mark82, ByShape.mark156, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v24993,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 82), (blockIndex 157), ByShape.mark82, ByShape.mark157, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove354),
       (EN.Certificate.SharedKeys.v25025,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 82), (blockIndex 158), ByShape.mark82, ByShape.mark158, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove356),
       (EN.Certificate.SharedKeys.v25026,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 82), (blockIndex 159), ByShape.mark82, ByShape.mark159, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25027,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 82), (blockIndex 160), ByShape.mark82, ByShape.mark160, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove354),
       (EN.Certificate.SharedKeys.v25028,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 82), (blockIndex 161), ByShape.mark82, ByShape.mark161, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove356),
       (EN.Certificate.SharedKeys.v25018,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 82), (blockIndex 162), ByShape.mark82, ByShape.mark162, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove354),
       (EN.Certificate.SharedKeys.v25033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 82), (blockIndex 163), ByShape.mark82, ByShape.mark163, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove354),
       (EN.Certificate.SharedKeys.v25030,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 82), (blockIndex 164), ByShape.mark82, ByShape.mark164, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove356),
       (EN.Certificate.SharedKeys.v25031,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 82), (blockIndex 180), ByShape.mark82, ByShape.mark180, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v25481,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 82), (blockIndex 182), ByShape.mark82, ByShape.mark182, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25240,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25482,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 82), (blockIndex 183), ByShape.mark82, ByShape.mark183, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25241,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v25483,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 82), (blockIndex 184), ByShape.mark82, ByShape.mark184, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25245,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v25488,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 82), (blockIndex 185), ByShape.mark82, ByShape.mark185, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25242,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v25485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 82), (blockIndex 187), ByShape.mark82, ByShape.mark187, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25243,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v25486,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 82), (blockIndex 188), ByShape.mark82, ByShape.mark188, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25279,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v25539,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 82), (blockIndex 190), ByShape.mark82, ByShape.mark190, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25280,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25540,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 82), (blockIndex 191), ByShape.mark82, ByShape.mark191, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25281,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v25541,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 82), (blockIndex 192), ByShape.mark82, ByShape.mark192, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25271,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v25529,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 82), (blockIndex 193), ByShape.mark82, ByShape.mark193, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25285,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v25546,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 82), (blockIndex 194), ByShape.mark82, ByShape.mark194, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25282,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v25543,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 82), (blockIndex 196), ByShape.mark82, ByShape.mark196, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25283,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v25544,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 82), (blockIndex 197), ByShape.mark82, ByShape.mark197, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove965)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6560
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6592


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 82), (blockIndex 199), ByShape.mark82, ByShape.mark199, ByShape.template336, [
      (EN.Certificate.SharedKeys.v24565,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
      (EN.Certificate.SharedKeys.v25247,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 82), (blockIndex 200), ByShape.mark82, ByShape.mark200, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25248,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 82), (blockIndex 201), ByShape.mark82, ByShape.mark201, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24588,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25252,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 82), (blockIndex 202), ByShape.mark82, ByShape.mark202, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25250,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 82), (blockIndex 203), ByShape.mark82, ByShape.mark203, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24587,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25251,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 82), (blockIndex 204), ByShape.mark82, ByShape.mark204, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v25279,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 82), (blockIndex 206), ByShape.mark82, ByShape.mark206, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25287,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 82), (blockIndex 207), ByShape.mark82, ByShape.mark207, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25288,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 82), (blockIndex 208), ByShape.mark82, ByShape.mark208, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v25272,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 82), (blockIndex 209), ByShape.mark82, ByShape.mark209, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v25292,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 82), (blockIndex 210), ByShape.mark82, ByShape.mark210, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v25290,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 82), (blockIndex 211), ByShape.mark82, ByShape.mark211, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v25291,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 82), (blockIndex 212), ByShape.mark82, ByShape.mark212, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25481,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 82), (blockIndex 213), ByShape.mark82, ByShape.mark213, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24997,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25491,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 82), (blockIndex 214), ByShape.mark82, ByShape.mark214, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25490,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 82), (blockIndex 215), ByShape.mark82, ByShape.mark215, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24998,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 82), (blockIndex 216), ByShape.mark82, ByShape.mark216, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25497,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 82), (blockIndex 217), ByShape.mark82, ByShape.mark217, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24999,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 82), (blockIndex 218), ByShape.mark82, ByShape.mark218, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25000,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25495,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 82), (blockIndex 219), ByShape.mark82, ByShape.mark219, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25496,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 82), (blockIndex 220), ByShape.mark82, ByShape.mark220, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25026,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25539,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 82), (blockIndex 221), ByShape.mark82, ByShape.mark221, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25549,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 82), (blockIndex 222), ByShape.mark82, ByShape.mark222, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25027,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25548,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 82), (blockIndex 223), ByShape.mark82, ByShape.mark223, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25550,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 82), (blockIndex 224), ByShape.mark82, ByShape.mark224, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25530,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 82), (blockIndex 225), ByShape.mark82, ByShape.mark225, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25040,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25555,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 82), (blockIndex 226), ByShape.mark82, ByShape.mark226, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25037,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25551,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 82), (blockIndex 227), ByShape.mark82, ByShape.mark227, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25038,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25553,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 82), (blockIndex 228), ByShape.mark82, ByShape.mark228, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25039,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25554,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 82), (blockIndex 246), ByShape.mark82, ByShape.mark246, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25491,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25587,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 82), (blockIndex 248), ByShape.mark82, ByShape.mark248, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25482,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25588,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 82), (blockIndex 249), ByShape.mark82, ByShape.mark249, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25500,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1014)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6592
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6624


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 82), (blockIndex 250), ByShape.mark82, ByShape.mark250, ByShape.template342, [
      (EN.Certificate.SharedKeys.v25505,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
      (EN.Certificate.SharedKeys.v25595,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 82), (blockIndex 251), ByShape.mark82, ByShape.mark251, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25502,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25591,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 82), (blockIndex 253), ByShape.mark82, ByShape.mark253, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25501,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25592,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 82), (blockIndex 254), ByShape.mark82, ByShape.mark254, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25503,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 82), (blockIndex 255), ByShape.mark82, ByShape.mark255, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25549,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1020)]⟩,
     ⟨(blockIndex 82), (blockIndex 257), ByShape.mark82, ByShape.mark257, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25540,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 82), (blockIndex 258), ByShape.mark82, ByShape.mark258, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 82), (blockIndex 259), ByShape.mark82, ByShape.mark259, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25531,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 82), (blockIndex 260), ByShape.mark82, ByShape.mark260, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 82), (blockIndex 261), ByShape.mark82, ByShape.mark261, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25560,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 82), (blockIndex 263), ByShape.mark82, ByShape.mark263, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25559,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 82), (blockIndex 264), ByShape.mark82, ByShape.mark264, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25561,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 83), (blockIndex 83), ByShape.mark83, ByShape.mark83, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16858,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v21748,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 83), (blockIndex 84), ByShape.mark83, ByShape.mark84, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v21749,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove733)]⟩,
     ⟨(blockIndex 83), (blockIndex 85), ByShape.mark83, ByShape.mark85, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18258,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 83), (blockIndex 86), ByShape.mark83, ByShape.mark86, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18267,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22377,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 83), (blockIndex 87), ByShape.mark83, ByShape.mark87, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18260,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22370,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 83), (blockIndex 88), ByShape.mark83, ByShape.mark88, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18270,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 83), (blockIndex 89), ByShape.mark83, ByShape.mark89, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18275,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22389,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 83), (blockIndex 90), ByShape.mark83, ByShape.mark90, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18272,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 83), (blockIndex 91), ByShape.mark83, ByShape.mark91, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18274,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22390,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 83), (blockIndex 92), ByShape.mark83, ByShape.mark92, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22441,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 83), (blockIndex 93), ByShape.mark83, ByShape.mark93, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22464,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 83), (blockIndex 94), ByShape.mark83, ByShape.mark94, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22457,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 83), (blockIndex 95), ByShape.mark83, ByShape.mark95, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22469,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 83), (blockIndex 96), ByShape.mark83, ByShape.mark96, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22449,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 83), (blockIndex 97), ByShape.mark83, ByShape.mark97, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18372,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22476,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 83), (blockIndex 98), ByShape.mark83, ByShape.mark98, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18369,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22473,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 83), (blockIndex 99), ByShape.mark83, ByShape.mark99, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18371,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22477,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 83), (blockIndex 115), ByShape.mark83, ByShape.mark115, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24419,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 83), (blockIndex 117), ByShape.mark83, ByShape.mark117, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24420,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 83), (blockIndex 118), ByShape.mark83, ByShape.mark118, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24423,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove758)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6624
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6656


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 119), ByShape.mark83, ByShape.mark119, ByShape.template327, [
      (EN.Certificate.SharedKeys.v22395,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
      (EN.Certificate.SharedKeys.v24429,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 83), (blockIndex 120), ByShape.mark83, ByShape.mark120, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22394,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24427,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 83), (blockIndex 122), ByShape.mark83, ByShape.mark122, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22388,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24428,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 83), (blockIndex 123), ByShape.mark83, ByShape.mark123, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22460,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 83), (blockIndex 125), ByShape.mark83, ByShape.mark125, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24444,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 83), (blockIndex 126), ByShape.mark83, ByShape.mark126, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22471,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 83), (blockIndex 127), ByShape.mark83, ByShape.mark127, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22451,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24435,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 83), (blockIndex 128), ByShape.mark83, ByShape.mark128, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22482,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24453,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 83), (blockIndex 129), ByShape.mark83, ByShape.mark129, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22481,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24451,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 83), (blockIndex 131), ByShape.mark83, ByShape.mark131, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22475,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24452,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 83), (blockIndex 148), ByShape.mark83, ByShape.mark148, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24460,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v24626,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 83), (blockIndex 149), ByShape.mark83, ByShape.mark149, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24461,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v24625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 83), (blockIndex 150), ByShape.mark83, ByShape.mark150, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24567,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v24994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 83), (blockIndex 151), ByShape.mark83, ByShape.mark151, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24586,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v25003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 83), (blockIndex 152), ByShape.mark83, ByShape.mark152, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v25002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 83), (blockIndex 153), ByShape.mark83, ByShape.mark153, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v25007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 83), (blockIndex 154), ByShape.mark83, ByShape.mark154, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v25015,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 83), (blockIndex 155), ByShape.mark83, ByShape.mark155, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24590,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v25011,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 83), (blockIndex 156), ByShape.mark83, ByShape.mark156, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v25014,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 83), (blockIndex 157), ByShape.mark83, ByShape.mark157, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25032,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 83), (blockIndex 158), ByShape.mark83, ByShape.mark158, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove355),
       (EN.Certificate.SharedKeys.v25041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 83), (blockIndex 159), ByShape.mark83, ByShape.mark159, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25040,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 83), (blockIndex 160), ByShape.mark83, ByShape.mark160, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25045,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 83), (blockIndex 161), ByShape.mark83, ByShape.mark161, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove355),
       (EN.Certificate.SharedKeys.v25023,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 83), (blockIndex 162), ByShape.mark83, ByShape.mark162, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24623,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25053,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 83), (blockIndex 163), ByShape.mark83, ByShape.mark163, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24621,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25049,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 83), (blockIndex 164), ByShape.mark83, ByShape.mark164, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24624,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25052,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 83), (blockIndex 180), ByShape.mark83, ByShape.mark180, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25253,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 83), (blockIndex 182), ByShape.mark83, ByShape.mark182, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25245,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25505,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 83), (blockIndex 183), ByShape.mark83, ByShape.mark183, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25258,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25511,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 83), (blockIndex 184), ByShape.mark83, ByShape.mark184, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25269,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25527,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 83), (blockIndex 185), ByShape.mark83, ByShape.mark185, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25263,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25521,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6656
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6688


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 187), ByShape.mark83, ByShape.mark187, ByShape.template334, [
      (EN.Certificate.SharedKeys.v25266,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
      (EN.Certificate.SharedKeys.v25524,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 83), (blockIndex 188), ByShape.mark83, ByShape.mark188, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25293,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25556,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 83), (blockIndex 190), ByShape.mark83, ByShape.mark190, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25285,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 83), (blockIndex 191), ByShape.mark83, ByShape.mark191, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25298,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 83), (blockIndex 192), ByShape.mark83, ByShape.mark192, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25277,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25537,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 83), (blockIndex 193), ByShape.mark83, ByShape.mark193, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25309,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 83), (blockIndex 194), ByShape.mark83, ByShape.mark194, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25303,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 83), (blockIndex 196), ByShape.mark83, ByShape.mark196, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25306,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 83), (blockIndex 197), ByShape.mark83, ByShape.mark197, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25244,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 83), (blockIndex 199), ByShape.mark83, ByShape.mark199, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25252,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 83), (blockIndex 200), ByShape.mark83, ByShape.mark200, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25257,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 83), (blockIndex 201), ByShape.mark83, ByShape.mark201, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25267,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 83), (blockIndex 202), ByShape.mark83, ByShape.mark202, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24592,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25262,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 83), (blockIndex 203), ByShape.mark83, ByShape.mark203, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25265,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 83), (blockIndex 204), ByShape.mark83, ByShape.mark204, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25284,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 83), (blockIndex 206), ByShape.mark83, ByShape.mark206, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25292,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 83), (blockIndex 207), ByShape.mark83, ByShape.mark207, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25297,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 83), (blockIndex 208), ByShape.mark83, ByShape.mark208, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v25276,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 83), (blockIndex 209), ByShape.mark83, ByShape.mark209, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24626,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25307,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 83), (blockIndex 210), ByShape.mark83, ByShape.mark210, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24622,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 83), (blockIndex 211), ByShape.mark83, ByShape.mark211, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v25305,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 83), (blockIndex 212), ByShape.mark83, ByShape.mark212, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25487,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 83), (blockIndex 213), ByShape.mark83, ByShape.mark213, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25504,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 83), (blockIndex 214), ByShape.mark83, ByShape.mark214, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24995,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25497,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 83), (blockIndex 215), ByShape.mark83, ByShape.mark215, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25510,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 83), (blockIndex 216), ByShape.mark83, ByShape.mark216, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25015,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25525,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 83), (blockIndex 217), ByShape.mark83, ByShape.mark217, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25011,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25515,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 83), (blockIndex 218), ByShape.mark83, ByShape.mark218, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25520,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 83), (blockIndex 219), ByShape.mark83, ByShape.mark219, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25014,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25523,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 83), (blockIndex 220), ByShape.mark83, ByShape.mark220, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25032,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25545,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 83), (blockIndex 221), ByShape.mark83, ByShape.mark221, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25562,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 83), (blockIndex 222), ByShape.mark83, ByShape.mark222, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25555,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6688
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6720


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 223), ByShape.mark83, ByShape.mark223, ByShape.template339, [
      (EN.Certificate.SharedKeys.v25045,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
      (EN.Certificate.SharedKeys.v25568,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 83), (blockIndex 224), ByShape.mark83, ByShape.mark224, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25023,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25536,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 83), (blockIndex 225), ByShape.mark83, ByShape.mark225, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25053,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 83), (blockIndex 226), ByShape.mark83, ByShape.mark226, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25049,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 83), (blockIndex 227), ByShape.mark83, ByShape.mark227, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25050,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 83), (blockIndex 228), ByShape.mark83, ByShape.mark228, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25052,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 83), (blockIndex 246), ByShape.mark83, ByShape.mark246, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 83), (blockIndex 248), ByShape.mark83, ByShape.mark248, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25488,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 83), (blockIndex 249), ByShape.mark83, ByShape.mark249, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25511,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 83), (blockIndex 250), ByShape.mark83, ByShape.mark250, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25527,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25599,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 83), (blockIndex 251), ByShape.mark83, ByShape.mark251, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25521,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 83), (blockIndex 253), ByShape.mark83, ByShape.mark253, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25516,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 83), (blockIndex 254), ByShape.mark83, ByShape.mark254, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25524,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 83), (blockIndex 255), ByShape.mark83, ByShape.mark255, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25556,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 83), (blockIndex 257), ByShape.mark83, ByShape.mark257, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25546,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 83), (blockIndex 258), ByShape.mark83, ByShape.mark258, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 83), (blockIndex 259), ByShape.mark83, ByShape.mark259, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25537,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 83), (blockIndex 260), ByShape.mark83, ByShape.mark260, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 83), (blockIndex 261), ByShape.mark83, ByShape.mark261, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 83), (blockIndex 263), ByShape.mark83, ByShape.mark263, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25574,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1024)]⟩,
     ⟨(blockIndex 83), (blockIndex 264), ByShape.mark83, ByShape.mark264, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 84), (blockIndex 84), ByShape.mark84, ByShape.mark84, ByShape.template322, [
       (EN.Certificate.SharedKeys.v16856,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v21751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 84), (blockIndex 85), ByShape.mark84, ByShape.mark85, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18260,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 84), (blockIndex 86), ByShape.mark84, ByShape.mark86, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18265,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 84), (blockIndex 87), ByShape.mark84, ByShape.mark87, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18258,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 84), (blockIndex 88), ByShape.mark84, ByShape.mark88, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18270,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 84), (blockIndex 89), ByShape.mark84, ByShape.mark89, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18276,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22391,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 84), (blockIndex 90), ByShape.mark84, ByShape.mark90, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18274,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v22388,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 84), (blockIndex 91), ByShape.mark84, ByShape.mark91, ByShape.template323, [
       (EN.Certificate.SharedKeys.v18272,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v22394,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 84), (blockIndex 92), ByShape.mark84, ByShape.mark92, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 84), (blockIndex 93), ByShape.mark84, ByShape.mark93, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22466,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 84), (blockIndex 94), ByShape.mark84, ByShape.mark94, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22460,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6720
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6752


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 95), ByShape.mark84, ByShape.mark95, ByShape.template324, [
      (EN.Certificate.SharedKeys.v18367,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
      (EN.Certificate.SharedKeys.v22471,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 84), (blockIndex 96), ByShape.mark84, ByShape.mark96, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22451,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 84), (blockIndex 97), ByShape.mark84, ByShape.mark97, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22478,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 84), (blockIndex 98), ByShape.mark84, ByShape.mark98, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18371,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v22475,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 84), (blockIndex 99), ByShape.mark84, ByShape.mark99, ByShape.template324, [
       (EN.Certificate.SharedKeys.v18369,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v22481,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 84), (blockIndex 115), ByShape.mark84, ByShape.mark115, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22370,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24420,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 84), (blockIndex 117), ByShape.mark84, ByShape.mark117, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24419,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 84), (blockIndex 118), ByShape.mark84, ByShape.mark118, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24423,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 84), (blockIndex 119), ByShape.mark84, ByShape.mark119, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22391,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24430,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 84), (blockIndex 120), ByShape.mark84, ByShape.mark120, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22390,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24428,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 84), (blockIndex 122), ByShape.mark84, ByShape.mark122, ByShape.template327, [
       (EN.Certificate.SharedKeys.v22386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v24427,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 84), (blockIndex 123), ByShape.mark84, ByShape.mark123, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22457,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24444,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 84), (blockIndex 125), ByShape.mark84, ByShape.mark125, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22441,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 84), (blockIndex 126), ByShape.mark84, ByShape.mark126, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22469,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 84), (blockIndex 127), ByShape.mark84, ByShape.mark127, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22449,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24435,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 84), (blockIndex 128), ByShape.mark84, ByShape.mark128, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22478,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 84), (blockIndex 129), ByShape.mark84, ByShape.mark129, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22477,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24452,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 84), (blockIndex 131), ByShape.mark84, ByShape.mark131, ByShape.template328, [
       (EN.Certificate.SharedKeys.v22473,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v24451,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 84), (blockIndex 149), ByShape.mark84, ByShape.mark149, ByShape.template329, [
       (EN.Certificate.SharedKeys.v24461,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v24624,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 84), (blockIndex 150), ByShape.mark84, ByShape.mark150, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v24995,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 84), (blockIndex 151), ByShape.mark84, ByShape.mark151, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24588,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v25002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 84), (blockIndex 152), ByShape.mark84, ByShape.mark152, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v25003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 84), (blockIndex 153), ByShape.mark84, ByShape.mark153, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v25007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 84), (blockIndex 154), ByShape.mark84, ByShape.mark154, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v25016,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 84), (blockIndex 155), ByShape.mark84, ByShape.mark155, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24592,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v25012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 84), (blockIndex 156), ByShape.mark84, ByShape.mark156, ByShape.template330, [
       (EN.Certificate.SharedKeys.v24597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove349),
       (EN.Certificate.SharedKeys.v25014,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 84), (blockIndex 157), ByShape.mark84, ByShape.mark157, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 84), (blockIndex 158), ByShape.mark84, ByShape.mark158, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove355),
       (EN.Certificate.SharedKeys.v25040,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 84), (blockIndex 159), ByShape.mark84, ByShape.mark159, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 84), (blockIndex 160), ByShape.mark84, ByShape.mark160, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25045,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 84), (blockIndex 161), ByShape.mark84, ByShape.mark161, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove355),
       (EN.Certificate.SharedKeys.v25023,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 84), (blockIndex 162), ByShape.mark84, ByShape.mark162, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v25054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6752
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6784


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 163), ByShape.mark84, ByShape.mark163, ByShape.template331, [
      (EN.Certificate.SharedKeys.v24622,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove353),
      (EN.Certificate.SharedKeys.v25050,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 84), (blockIndex 164), ByShape.mark84, ByShape.mark164, ByShape.template331, [
       (EN.Certificate.SharedKeys.v24625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove355),
       (EN.Certificate.SharedKeys.v25052,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove827)]⟩,
     ⟨(blockIndex 84), (blockIndex 180), ByShape.mark84, ByShape.mark180, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25252,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25497,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 84), (blockIndex 182), ByShape.mark84, ByShape.mark182, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25244,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25504,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 84), (blockIndex 183), ByShape.mark84, ByShape.mark183, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25257,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25510,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 84), (blockIndex 184), ByShape.mark84, ByShape.mark184, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25268,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25526,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 84), (blockIndex 185), ByShape.mark84, ByShape.mark185, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25262,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25520,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 84), (blockIndex 187), ByShape.mark84, ByShape.mark187, ByShape.template334, [
       (EN.Certificate.SharedKeys.v25265,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v25523,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 84), (blockIndex 188), ByShape.mark84, ByShape.mark188, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25292,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25555,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 84), (blockIndex 190), ByShape.mark84, ByShape.mark190, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25284,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25562,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 84), (blockIndex 191), ByShape.mark84, ByShape.mark191, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25297,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 84), (blockIndex 192), ByShape.mark84, ByShape.mark192, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25276,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25536,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 84), (blockIndex 193), ByShape.mark84, ByShape.mark193, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25308,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 84), (blockIndex 194), ByShape.mark84, ByShape.mark194, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 84), (blockIndex 196), ByShape.mark84, ByShape.mark196, ByShape.template335, [
       (EN.Certificate.SharedKeys.v25305,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v25581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 84), (blockIndex 197), ByShape.mark84, ByShape.mark197, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25245,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 84), (blockIndex 199), ByShape.mark84, ByShape.mark199, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24567,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25253,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 84), (blockIndex 200), ByShape.mark84, ByShape.mark200, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25258,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 84), (blockIndex 201), ByShape.mark84, ByShape.mark201, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25268,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 84), (blockIndex 202), ByShape.mark84, ByShape.mark202, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24590,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25263,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 84), (blockIndex 203), ByShape.mark84, ByShape.mark203, ByShape.template336, [
       (EN.Certificate.SharedKeys.v24594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v25266,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove964)]⟩,
     ⟨(blockIndex 84), (blockIndex 204), ByShape.mark84, ByShape.mark204, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25285,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 84), (blockIndex 206), ByShape.mark84, ByShape.mark206, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25293,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 84), (blockIndex 207), ByShape.mark84, ByShape.mark207, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25298,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 84), (blockIndex 208), ByShape.mark84, ByShape.mark208, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v25277,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 84), (blockIndex 209), ByShape.mark84, ByShape.mark209, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25308,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 84), (blockIndex 210), ByShape.mark84, ByShape.mark210, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24621,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25303,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 84), (blockIndex 211), ByShape.mark84, ByShape.mark211, ByShape.template337, [
       (EN.Certificate.SharedKeys.v24624,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v25306,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 84), (blockIndex 212), ByShape.mark84, ByShape.mark212, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24995,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25488,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 84), (blockIndex 213), ByShape.mark84, ByShape.mark213, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25505,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 84), (blockIndex 214), ByShape.mark84, ByShape.mark214, ByShape.template338, [
       (EN.Certificate.SharedKeys.v24994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 84), (blockIndex 215), ByShape.mark84, ByShape.mark215, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25511,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6784
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6816


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 216), ByShape.mark84, ByShape.mark216, ByShape.template338, [
      (EN.Certificate.SharedKeys.v25016,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
      (EN.Certificate.SharedKeys.v25526,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 84), (blockIndex 217), ByShape.mark84, ByShape.mark217, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v25516,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 84), (blockIndex 218), ByShape.mark84, ByShape.mark218, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25011,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25521,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 84), (blockIndex 219), ByShape.mark84, ByShape.mark219, ByShape.template338, [
       (EN.Certificate.SharedKeys.v25014,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v25524,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 84), (blockIndex 220), ByShape.mark84, ByShape.mark220, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25546,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 84), (blockIndex 221), ByShape.mark84, ByShape.mark221, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25040,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 84), (blockIndex 222), ByShape.mark84, ByShape.mark222, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25032,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25556,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 84), (blockIndex 223), ByShape.mark84, ByShape.mark223, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25045,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 84), (blockIndex 224), ByShape.mark84, ByShape.mark224, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25023,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25537,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 84), (blockIndex 225), ByShape.mark84, ByShape.mark225, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 84), (blockIndex 226), ByShape.mark84, ByShape.mark226, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25050,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v25574,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 84), (blockIndex 227), ByShape.mark84, ByShape.mark227, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25049,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 84), (blockIndex 228), ByShape.mark84, ByShape.mark228, ByShape.template339, [
       (EN.Certificate.SharedKeys.v25052,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v25582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 84), (blockIndex 246), ByShape.mark84, ByShape.mark246, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25497,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 84), (blockIndex 248), ByShape.mark84, ByShape.mark248, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25487,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 84), (blockIndex 249), ByShape.mark84, ByShape.mark249, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25510,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 84), (blockIndex 250), ByShape.mark84, ByShape.mark250, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25526,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 84), (blockIndex 251), ByShape.mark84, ByShape.mark251, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25520,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 84), (blockIndex 253), ByShape.mark84, ByShape.mark253, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25515,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 84), (blockIndex 254), ByShape.mark84, ByShape.mark254, ByShape.template342, [
       (EN.Certificate.SharedKeys.v25523,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove507),
       (EN.Certificate.SharedKeys.v25598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 84), (blockIndex 255), ByShape.mark84, ByShape.mark255, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25555,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 84), (blockIndex 257), ByShape.mark84, ByShape.mark257, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25545,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 84), (blockIndex 258), ByShape.mark84, ByShape.mark258, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 84), (blockIndex 259), ByShape.mark84, ByShape.mark259, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25536,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 84), (blockIndex 260), ByShape.mark84, ByShape.mark260, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 84), (blockIndex 261), ByShape.mark84, ByShape.mark261, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 84), (blockIndex 263), ByShape.mark84, ByShape.mark263, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1024)]⟩,
     ⟨(blockIndex 84), (blockIndex 264), ByShape.mark84, ByShape.mark264, ByShape.template343, [
       (EN.Certificate.SharedKeys.v25581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v25617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1024)]⟩,
     ⟨(blockIndex 85), (blockIndex 85), ByShape.mark85, ByShape.mark85, ByShape.template344, [
       (EN.Certificate.SharedKeys.v18986,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v22916,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 85), (blockIndex 86), ByShape.mark85, ByShape.mark86, ByShape.template344, [
       (EN.Certificate.SharedKeys.v18988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v22918,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 85), (blockIndex 87), ByShape.mark85, ByShape.mark87, ByShape.template344, [
       (EN.Certificate.SharedKeys.v18987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v22917,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 85), (blockIndex 88), ByShape.mark85, ByShape.mark88, ByShape.template344, [
       (EN.Certificate.SharedKeys.v18989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v22919,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove743)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6816
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6848


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 89), ByShape.mark85, ByShape.mark89, ByShape.template344, [
      (EN.Certificate.SharedKeys.v18991,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove248),
      (EN.Certificate.SharedKeys.v22921,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 85), (blockIndex 90), ByShape.mark85, ByShape.mark90, ByShape.template344, [
       (EN.Certificate.SharedKeys.v18990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v22920,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 85), (blockIndex 91), ByShape.mark85, ByShape.mark91, ByShape.template344, [
       (EN.Certificate.SharedKeys.v18992,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v22923,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 85), (blockIndex 92), ByShape.mark85, ByShape.mark92, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23010,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 85), (blockIndex 93), ByShape.mark85, ByShape.mark93, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19146,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23013,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 85), (blockIndex 94), ByShape.mark85, ByShape.mark94, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19144,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 85), (blockIndex 95), ByShape.mark85, ByShape.mark95, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19147,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23014,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 85), (blockIndex 96), ByShape.mark85, ByShape.mark96, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19145,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23011,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 85), (blockIndex 97), ByShape.mark85, ByShape.mark97, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19150,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23017,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 85), (blockIndex 98), ByShape.mark85, ByShape.mark98, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19148,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23015,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 85), (blockIndex 99), ByShape.mark85, ByShape.mark99, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19151,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 85), (blockIndex 100), ByShape.mark85, ByShape.mark100, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25647,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26282,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 85), (blockIndex 101), ByShape.mark85, ByShape.mark101, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26283,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 85), (blockIndex 102), ByShape.mark85, ByShape.mark102, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26284,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 85), (blockIndex 103), ByShape.mark85, ByShape.mark103, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25649,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26285,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 85), (blockIndex 104), ByShape.mark85, ByShape.mark104, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26291,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 85), (blockIndex 105), ByShape.mark85, ByShape.mark105, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25654,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26287,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 85), (blockIndex 106), ByShape.mark85, ByShape.mark106, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26288,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 85), (blockIndex 107), ByShape.mark85, ByShape.mark107, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26327,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 85), (blockIndex 108), ByShape.mark85, ByShape.mark108, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26328,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 85), (blockIndex 109), ByShape.mark85, ByShape.mark109, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25696,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 85), (blockIndex 110), ByShape.mark85, ByShape.mark110, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26330,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 85), (blockIndex 111), ByShape.mark85, ByShape.mark111, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25697,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 85), (blockIndex 112), ByShape.mark85, ByShape.mark112, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26336,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 85), (blockIndex 113), ByShape.mark85, ByShape.mark113, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26332,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 85), (blockIndex 114), ByShape.mark85, ByShape.mark114, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26333,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 85), (blockIndex 115), ByShape.mark85, ByShape.mark115, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26106,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27052,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 85), (blockIndex 116), ByShape.mark85, ByShape.mark116, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26108,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 85), (blockIndex 117), ByShape.mark85, ByShape.mark117, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26107,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27053,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 85), (blockIndex 118), ByShape.mark85, ByShape.mark118, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26109,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27055,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 85), (blockIndex 119), ByShape.mark85, ByShape.mark119, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26112,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27061,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 85), (blockIndex 120), ByShape.mark85, ByShape.mark120, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26110,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27056,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6848
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6880


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 121), ByShape.mark85, ByShape.mark121, ByShape.template348, [
      (EN.Certificate.SharedKeys.v26114,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
      (EN.Certificate.SharedKeys.v27059,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 85), (blockIndex 122), ByShape.mark85, ByShape.mark122, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26113,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27058,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 85), (blockIndex 123), ByShape.mark85, ByShape.mark123, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26216,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27130,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 85), (blockIndex 124), ByShape.mark85, ByShape.mark124, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26219,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27132,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 85), (blockIndex 125), ByShape.mark85, ByShape.mark125, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26218,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27131,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 85), (blockIndex 126), ByShape.mark85, ByShape.mark126, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27133,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 85), (blockIndex 127), ByShape.mark85, ByShape.mark127, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26217,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27119,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 85), (blockIndex 128), ByShape.mark85, ByShape.mark128, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26223,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27139,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 85), (blockIndex 129), ByShape.mark85, ByShape.mark129, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26221,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27134,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 85), (blockIndex 130), ByShape.mark85, ByShape.mark130, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26225,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 85), (blockIndex 131), ByShape.mark85, ByShape.mark131, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26224,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27136,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 85), (blockIndex 150), ByShape.mark85, ByShape.mark150, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v27302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 85), (blockIndex 151), ByShape.mark85, ByShape.mark151, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24871,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v27304,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 85), (blockIndex 152), ByShape.mark85, ByShape.mark152, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove357),
       (EN.Certificate.SharedKeys.v27303,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 85), (blockIndex 153), ByShape.mark85, ByShape.mark153, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v27303,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 85), (blockIndex 154), ByShape.mark85, ByShape.mark154, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24871,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove360),
       (EN.Certificate.SharedKeys.v27306,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 85), (blockIndex 155), ByShape.mark85, ByShape.mark155, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove359),
       (EN.Certificate.SharedKeys.v27305,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 85), (blockIndex 156), ByShape.mark85, ByShape.mark156, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24872,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove357),
       (EN.Certificate.SharedKeys.v27308,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 85), (blockIndex 157), ByShape.mark85, ByShape.mark157, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24931,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27336,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 85), (blockIndex 158), ByShape.mark85, ByShape.mark158, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24935,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27340,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 85), (blockIndex 159), ByShape.mark85, ByShape.mark159, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24933,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27338,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 85), (blockIndex 160), ByShape.mark85, ByShape.mark160, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24934,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27339,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 85), (blockIndex 161), ByShape.mark85, ByShape.mark161, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24932,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27337,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 85), (blockIndex 162), ByShape.mark85, ByShape.mark162, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24938,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27343,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 85), (blockIndex 163), ByShape.mark85, ByShape.mark163, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24936,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27341,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 85), (blockIndex 164), ByShape.mark85, ByShape.mark164, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24939,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 85), (blockIndex 165), ByShape.mark85, ByShape.mark165, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove370),
       (EN.Certificate.SharedKeys.v27934,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove844)]⟩,
     ⟨(blockIndex 85), (blockIndex 166), ByShape.mark85, ByShape.mark166, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove371),
       (EN.Certificate.SharedKeys.v27935,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 85), (blockIndex 167), ByShape.mark85, ByShape.mark167, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove370),
       (EN.Certificate.SharedKeys.v27936,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove844)]⟩,
     ⟨(blockIndex 85), (blockIndex 168), ByShape.mark85, ByShape.mark168, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove370),
       (EN.Certificate.SharedKeys.v27937,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove844)]⟩,
     ⟨(blockIndex 85), (blockIndex 169), ByShape.mark85, ByShape.mark169, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove370),
       (EN.Certificate.SharedKeys.v27943,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove844)]⟩,
     ⟨(blockIndex 85), (blockIndex 170), ByShape.mark85, ByShape.mark170, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove370),
       (EN.Certificate.SharedKeys.v27939,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove844)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6880
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6912


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 171), ByShape.mark85, ByShape.mark171, ByShape.template352, [
      (EN.Certificate.SharedKeys.v27615,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove370),
      (EN.Certificate.SharedKeys.v27940,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove844)]⟩,
     ⟨(blockIndex 85), (blockIndex 172), ByShape.mark85, ByShape.mark172, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27645,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27976,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 85), (blockIndex 173), ByShape.mark85, ByShape.mark173, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27646,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27977,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 85), (blockIndex 174), ByShape.mark85, ByShape.mark174, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27647,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27978,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 85), (blockIndex 175), ByShape.mark85, ByShape.mark175, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27979,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 85), (blockIndex 176), ByShape.mark85, ByShape.mark176, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27636,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27966,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 85), (blockIndex 177), ByShape.mark85, ByShape.mark177, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27985,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 85), (blockIndex 178), ByShape.mark85, ByShape.mark178, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27649,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 85), (blockIndex 179), ByShape.mark85, ByShape.mark179, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27982,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 85), (blockIndex 180), ByShape.mark85, ByShape.mark180, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28654,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 85), (blockIndex 181), ByShape.mark85, ByShape.mark181, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 85), (blockIndex 182), ByShape.mark85, ByShape.mark182, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28656,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 85), (blockIndex 183), ByShape.mark85, ByShape.mark183, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 85), (blockIndex 184), ByShape.mark85, ByShape.mark184, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 85), (blockIndex 185), ByShape.mark85, ByShape.mark185, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 85), (blockIndex 186), ByShape.mark85, ByShape.mark186, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28659,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29353,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 85), (blockIndex 187), ByShape.mark85, ByShape.mark187, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28660,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29354,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 85), (blockIndex 188), ByShape.mark85, ByShape.mark188, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28720,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29425,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 85), (blockIndex 189), ByShape.mark85, ByShape.mark189, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28721,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29426,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 85), (blockIndex 190), ByShape.mark85, ByShape.mark190, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29427,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 85), (blockIndex 191), ByShape.mark85, ByShape.mark191, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28723,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29428,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 85), (blockIndex 192), ByShape.mark85, ByShape.mark192, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29414,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 85), (blockIndex 193), ByShape.mark85, ByShape.mark193, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28729,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29435,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 85), (blockIndex 194), ByShape.mark85, ByShape.mark194, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28724,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29430,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 85), (blockIndex 195), ByShape.mark85, ByShape.mark195, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28725,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29431,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 85), (blockIndex 196), ByShape.mark85, ByShape.mark196, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28726,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29432,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 85), (blockIndex 197), ByShape.mark85, ByShape.mark197, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27465,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28533,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 85), (blockIndex 198), ByShape.mark85, ByShape.mark198, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27468,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28535,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 85), (blockIndex 199), ByShape.mark85, ByShape.mark199, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27466,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28534,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 85), (blockIndex 200), ByShape.mark85, ByShape.mark200, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27467,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28536,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 85), (blockIndex 201), ByShape.mark85, ByShape.mark201, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27470,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28541,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 85), (blockIndex 202), ByShape.mark85, ByShape.mark202, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27471,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28538,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6912
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6944


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 203), ByShape.mark85, ByShape.mark203, ByShape.template356, [
      (EN.Certificate.SharedKeys.v27472,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
      (EN.Certificate.SharedKeys.v28539,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 85), (blockIndex 204), ByShape.mark85, ByShape.mark204, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27555,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28599,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 85), (blockIndex 205), ByShape.mark85, ByShape.mark205, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27559,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 85), (blockIndex 206), ByShape.mark85, ByShape.mark206, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27557,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 85), (blockIndex 207), ByShape.mark85, ByShape.mark207, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 85), (blockIndex 208), ByShape.mark85, ByShape.mark208, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27556,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 85), (blockIndex 209), ByShape.mark85, ByShape.mark209, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27561,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 85), (blockIndex 210), ByShape.mark85, ByShape.mark210, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27562,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 85), (blockIndex 211), ByShape.mark85, ByShape.mark211, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 85), (blockIndex 212), ByShape.mark85, ByShape.mark212, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27782,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29203,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 85), (blockIndex 213), ByShape.mark85, ByShape.mark213, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29205,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 85), (blockIndex 214), ByShape.mark85, ByShape.mark214, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27783,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 85), (blockIndex 215), ByShape.mark85, ByShape.mark215, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27784,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 85), (blockIndex 216), ByShape.mark85, ByShape.mark216, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29212,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 85), (blockIndex 217), ByShape.mark85, ByShape.mark217, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27783,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 85), (blockIndex 218), ByShape.mark85, ByShape.mark218, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27786,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29209,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 85), (blockIndex 219), ByShape.mark85, ByShape.mark219, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27787,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29210,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 85), (blockIndex 220), ByShape.mark85, ByShape.mark220, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29281,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 85), (blockIndex 221), ByShape.mark85, ByShape.mark221, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27872,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29283,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 85), (blockIndex 222), ByShape.mark85, ByShape.mark222, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29282,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 85), (blockIndex 223), ByShape.mark85, ByShape.mark223, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27871,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29284,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 85), (blockIndex 224), ByShape.mark85, ByShape.mark224, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29270,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 85), (blockIndex 225), ByShape.mark85, ByShape.mark225, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29290,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 85), (blockIndex 226), ByShape.mark85, ByShape.mark226, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27873,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29285,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 85), (blockIndex 227), ByShape.mark85, ByShape.mark227, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27876,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29287,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 85), (blockIndex 228), ByShape.mark85, ByShape.mark228, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27877,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29288,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 85), (blockIndex 229), ByShape.mark85, ByShape.mark229, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v29988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 85), (blockIndex 230), ByShape.mark85, ByShape.mark230, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v29989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 85), (blockIndex 231), ByShape.mark85, ByShape.mark231, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v29990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 85), (blockIndex 232), ByShape.mark85, ByShape.mark232, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v29991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 85), (blockIndex 233), ByShape.mark85, ByShape.mark233, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v29998,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 85), (blockIndex 234), ByShape.mark85, ByShape.mark234, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v29993,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6944
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives6976


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 235), ByShape.mark85, ByShape.mark235, ByShape.template360, [
      (EN.Certificate.SharedKeys.v29703,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
      (EN.Certificate.SharedKeys.v29994,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 85), (blockIndex 236), ByShape.mark85, ByShape.mark236, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29705,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v29995,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 85), (blockIndex 237), ByShape.mark85, ByShape.mark237, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29765,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30031,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 85), (blockIndex 238), ByShape.mark85, ByShape.mark238, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29767,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30032,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 85), (blockIndex 239), ByShape.mark85, ByShape.mark239, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 85), (blockIndex 240), ByShape.mark85, ByShape.mark240, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29768,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 85), (blockIndex 241), ByShape.mark85, ByShape.mark241, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30025,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 85), (blockIndex 242), ByShape.mark85, ByShape.mark242, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29773,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 85), (blockIndex 243), ByShape.mark85, ByShape.mark243, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29770,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 85), (blockIndex 244), ByShape.mark85, ByShape.mark244, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30037,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 85), (blockIndex 245), ByShape.mark85, ByShape.mark245, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29771,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30038,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 85), (blockIndex 246), ByShape.mark85, ByShape.mark246, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29904,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30117,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 85), (blockIndex 247), ByShape.mark85, ByShape.mark247, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29906,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30119,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 85), (blockIndex 248), ByShape.mark85, ByShape.mark248, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29905,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30118,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 85), (blockIndex 249), ByShape.mark85, ByShape.mark249, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30120,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 85), (blockIndex 250), ByShape.mark85, ByShape.mark250, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29913,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30122,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 85), (blockIndex 251), ByShape.mark85, ByShape.mark251, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29908,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30072,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 85), (blockIndex 252), ByShape.mark85, ByShape.mark252, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29910,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30102,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 85), (blockIndex 253), ByShape.mark85, ByShape.mark253, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29909,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30093,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 85), (blockIndex 254), ByShape.mark85, ByShape.mark254, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30110,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 85), (blockIndex 255), ByShape.mark85, ByShape.mark255, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29950,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 85), (blockIndex 256), ByShape.mark85, ByShape.mark256, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29952,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30210,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 85), (blockIndex 257), ByShape.mark85, ByShape.mark257, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29951,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30209,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 85), (blockIndex 258), ByShape.mark85, ByShape.mark258, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29953,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30211,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 85), (blockIndex 259), ByShape.mark85, ByShape.mark259, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29943,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30151,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 85), (blockIndex 260), ByShape.mark85, ByShape.mark260, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29959,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30213,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 85), (blockIndex 261), ByShape.mark85, ByShape.mark261, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29954,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 85), (blockIndex 262), ByShape.mark85, ByShape.mark262, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29956,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 85), (blockIndex 263), ByShape.mark85, ByShape.mark263, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29955,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30184,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 85), (blockIndex 264), ByShape.mark85, ByShape.mark264, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29957,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30201,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 86), (blockIndex 86), ByShape.mark86, ByShape.mark86, ByShape.template344, [
       (EN.Certificate.SharedKeys.v18999,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v22931,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 86), (blockIndex 87), ByShape.mark86, ByShape.mark87, ByShape.template344, [
       (EN.Certificate.SharedKeys.v18994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v22925,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove743)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives6976
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7008


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 88), ByShape.mark86, ByShape.mark88, ByShape.template344, [
      (EN.Certificate.SharedKeys.v19000,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove248),
      (EN.Certificate.SharedKeys.v22932,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 86), (blockIndex 89), ByShape.mark86, ByShape.mark89, ByShape.template344, [
       (EN.Certificate.SharedKeys.v19002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v22934,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 86), (blockIndex 90), ByShape.mark86, ByShape.mark90, ByShape.template344, [
       (EN.Certificate.SharedKeys.v19001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v22933,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 86), (blockIndex 91), ByShape.mark86, ByShape.mark91, ByShape.template344, [
       (EN.Certificate.SharedKeys.v19003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v22936,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 86), (blockIndex 92), ByShape.mark86, ByShape.mark92, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19146,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23013,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 86), (blockIndex 93), ByShape.mark86, ByShape.mark93, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19170,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23040,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 86), (blockIndex 94), ByShape.mark86, ByShape.mark94, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19155,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23032,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 86), (blockIndex 95), ByShape.mark86, ByShape.mark95, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19171,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 86), (blockIndex 96), ByShape.mark86, ByShape.mark96, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23023,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 86), (blockIndex 97), ByShape.mark86, ByShape.mark97, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 86), (blockIndex 98), ByShape.mark86, ByShape.mark98, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19172,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23042,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 86), (blockIndex 99), ByShape.mark86, ByShape.mark99, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23046,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 86), (blockIndex 100), ByShape.mark86, ByShape.mark100, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26283,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 86), (blockIndex 102), ByShape.mark86, ByShape.mark102, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v26284,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 86), (blockIndex 103), ByShape.mark86, ByShape.mark103, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25649,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v26285,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 86), (blockIndex 104), ByShape.mark86, ByShape.mark104, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v26291,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 86), (blockIndex 105), ByShape.mark86, ByShape.mark105, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v26289,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 86), (blockIndex 106), ByShape.mark86, ByShape.mark106, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v26290,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 86), (blockIndex 107), ByShape.mark86, ByShape.mark107, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26328,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 86), (blockIndex 108), ByShape.mark86, ByShape.mark108, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25705,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26337,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 86), (blockIndex 109), ByShape.mark86, ByShape.mark109, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25697,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26338,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 86), (blockIndex 110), ByShape.mark86, ByShape.mark110, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26339,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 86), (blockIndex 111), ByShape.mark86, ByShape.mark111, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25706,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26318,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 86), (blockIndex 112), ByShape.mark86, ByShape.mark112, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 86), (blockIndex 113), ByShape.mark86, ByShape.mark113, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26341,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 86), (blockIndex 114), ByShape.mark86, ByShape.mark114, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26342,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 86), (blockIndex 115), ByShape.mark86, ByShape.mark115, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26108,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 86), (blockIndex 116), ByShape.mark86, ByShape.mark116, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26125,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27073,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 86), (blockIndex 117), ByShape.mark86, ByShape.mark117, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26117,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27064,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 86), (blockIndex 118), ByShape.mark86, ByShape.mark118, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26126,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27074,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 86), (blockIndex 119), ByShape.mark86, ByShape.mark119, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26129,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 86), (blockIndex 120), ByShape.mark86, ByShape.mark120, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26127,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27075,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7008
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7040


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 121), ByShape.mark86, ByShape.mark121, ByShape.template348, [
      (EN.Certificate.SharedKeys.v26131,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
      (EN.Certificate.SharedKeys.v27078,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 86), (blockIndex 122), ByShape.mark86, ByShape.mark122, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26130,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27077,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 86), (blockIndex 123), ByShape.mark86, ByShape.mark123, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26219,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27132,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 86), (blockIndex 124), ByShape.mark86, ByShape.mark124, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26246,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27151,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 86), (blockIndex 125), ByShape.mark86, ByShape.mark125, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26238,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27142,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 86), (blockIndex 126), ByShape.mark86, ByShape.mark126, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26247,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27152,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 86), (blockIndex 127), ByShape.mark86, ByShape.mark127, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26229,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27121,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 86), (blockIndex 128), ByShape.mark86, ByShape.mark128, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26250,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27158,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 86), (blockIndex 129), ByShape.mark86, ByShape.mark129, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26248,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27153,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 86), (blockIndex 130), ByShape.mark86, ByShape.mark130, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26252,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27156,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 86), (blockIndex 131), ByShape.mark86, ByShape.mark131, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26251,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27155,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 86), (blockIndex 151), ByShape.mark86, ByShape.mark151, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v27318,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 86), (blockIndex 152), ByShape.mark86, ByShape.mark152, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove357),
       (EN.Certificate.SharedKeys.v27311,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 86), (blockIndex 153), ByShape.mark86, ByShape.mark153, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v27311,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 86), (blockIndex 154), ByShape.mark86, ByShape.mark154, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24882,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v27320,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 86), (blockIndex 155), ByShape.mark86, ByShape.mark155, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove359),
       (EN.Certificate.SharedKeys.v27319,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 86), (blockIndex 156), ByShape.mark86, ByShape.mark156, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24883,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove357),
       (EN.Certificate.SharedKeys.v27322,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 86), (blockIndex 157), ByShape.mark86, ByShape.mark157, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24935,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27340,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 86), (blockIndex 158), ByShape.mark86, ByShape.mark158, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24965,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27353,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 86), (blockIndex 159), ByShape.mark86, ByShape.mark159, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24952,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 86), (blockIndex 160), ByShape.mark86, ByShape.mark160, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24959,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27354,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 86), (blockIndex 161), ByShape.mark86, ByShape.mark161, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24944,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27339,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 86), (blockIndex 162), ByShape.mark86, ByShape.mark162, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24968,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 86), (blockIndex 163), ByShape.mark86, ByShape.mark163, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24966,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27355,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 86), (blockIndex 164), ByShape.mark86, ByShape.mark164, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24969,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 86), (blockIndex 165), ByShape.mark86, ByShape.mark165, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove371),
       (EN.Certificate.SharedKeys.v27935,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 86), (blockIndex 167), ByShape.mark86, ByShape.mark167, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove371),
       (EN.Certificate.SharedKeys.v27937,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 86), (blockIndex 168), ByShape.mark86, ByShape.mark168, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove371),
       (EN.Certificate.SharedKeys.v27936,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 86), (blockIndex 169), ByShape.mark86, ByShape.mark169, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove371),
       (EN.Certificate.SharedKeys.v27943,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 86), (blockIndex 170), ByShape.mark86, ByShape.mark170, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove371),
       (EN.Certificate.SharedKeys.v27941,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 86), (blockIndex 171), ByShape.mark86, ByShape.mark171, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove371),
       (EN.Certificate.SharedKeys.v27942,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 86), (blockIndex 172), ByShape.mark86, ByShape.mark172, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27646,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27977,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7040
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7072


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 173), ByShape.mark86, ByShape.mark173, ByShape.template353, [
      (EN.Certificate.SharedKeys.v27654,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
      (EN.Certificate.SharedKeys.v27986,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 86), (blockIndex 174), ByShape.mark86, ByShape.mark174, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 86), (blockIndex 175), ByShape.mark86, ByShape.mark175, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27656,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 86), (blockIndex 176), ByShape.mark86, ByShape.mark176, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27637,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27967,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 86), (blockIndex 177), ByShape.mark86, ByShape.mark177, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27661,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 86), (blockIndex 178), ByShape.mark86, ByShape.mark178, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 86), (blockIndex 179), ByShape.mark86, ByShape.mark179, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 86), (blockIndex 180), ByShape.mark86, ByShape.mark180, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 86), (blockIndex 181), ByShape.mark86, ByShape.mark181, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28664,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 86), (blockIndex 182), ByShape.mark86, ByShape.mark182, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28665,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 86), (blockIndex 183), ByShape.mark86, ByShape.mark183, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28666,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 86), (blockIndex 184), ByShape.mark86, ByShape.mark184, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28672,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 86), (blockIndex 185), ByShape.mark86, ByShape.mark185, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28667,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 86), (blockIndex 186), ByShape.mark86, ByShape.mark186, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28668,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 86), (blockIndex 187), ByShape.mark86, ByShape.mark187, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28669,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 86), (blockIndex 188), ByShape.mark86, ByShape.mark188, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28721,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29426,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 86), (blockIndex 189), ByShape.mark86, ByShape.mark189, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28730,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29436,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 86), (blockIndex 190), ByShape.mark86, ByShape.mark190, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28731,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 86), (blockIndex 191), ByShape.mark86, ByShape.mark191, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28732,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 86), (blockIndex 192), ByShape.mark86, ByShape.mark192, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29415,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 86), (blockIndex 193), ByShape.mark86, ByShape.mark193, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29445,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 86), (blockIndex 194), ByShape.mark86, ByShape.mark194, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28733,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29440,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 86), (blockIndex 195), ByShape.mark86, ByShape.mark195, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28734,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29441,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 86), (blockIndex 196), ByShape.mark86, ByShape.mark196, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28735,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29442,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 86), (blockIndex 197), ByShape.mark86, ByShape.mark197, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27468,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28535,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 86), (blockIndex 198), ByShape.mark86, ByShape.mark198, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27489,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28552,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 86), (blockIndex 199), ByShape.mark86, ByShape.mark199, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27476,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28544,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 86), (blockIndex 200), ByShape.mark86, ByShape.mark200, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27483,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28553,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 86), (blockIndex 201), ByShape.mark86, ByShape.mark201, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27491,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 86), (blockIndex 202), ByShape.mark86, ByShape.mark202, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28555,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 86), (blockIndex 203), ByShape.mark86, ByShape.mark203, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28556,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 86), (blockIndex 204), ByShape.mark86, ByShape.mark204, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27559,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7072
end
end
end

/- ENReplay.Batches.ProofsBlock316.B0030 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7104


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 205), ByShape.mark86, ByShape.mark205, ByShape.template357, [
      (EN.Certificate.SharedKeys.v27589,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
      (EN.Certificate.SharedKeys.v28618,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 206), ByShape.mark86, ByShape.mark206, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 207), ByShape.mark86, ByShape.mark207, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 208), ByShape.mark86, ByShape.mark208, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28591,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 209), ByShape.mark86, ByShape.mark209, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27591,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28624,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 210), ByShape.mark86, ByShape.mark210, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27592,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28621,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 211), ByShape.mark86, ByShape.mark211, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28622,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 212), ByShape.mark86, ByShape.mark212, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29205,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 86), (blockIndex 213), ByShape.mark86, ByShape.mark213, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29224,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 86), (blockIndex 214), ByShape.mark86, ByShape.mark214, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29215,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 86), (blockIndex 215), ByShape.mark86, ByShape.mark215, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29225,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 86), (blockIndex 216), ByShape.mark86, ByShape.mark216, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29231,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 86), (blockIndex 217), ByShape.mark86, ByShape.mark217, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29226,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 86), (blockIndex 218), ByShape.mark86, ByShape.mark218, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27806,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29228,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 86), (blockIndex 219), ByShape.mark86, ByShape.mark219, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27807,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29229,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 86), (blockIndex 220), ByShape.mark86, ByShape.mark220, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27872,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29283,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 86), (blockIndex 221), ByShape.mark86, ByShape.mark221, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27906,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 86), (blockIndex 222), ByShape.mark86, ByShape.mark222, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27891,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29293,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 86), (blockIndex 223), ByShape.mark86, ByShape.mark223, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27899,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29303,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 86), (blockIndex 224), ByShape.mark86, ByShape.mark224, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27882,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29272,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 86), (blockIndex 225), ByShape.mark86, ByShape.mark225, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27909,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29309,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 86), (blockIndex 226), ByShape.mark86, ByShape.mark226, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29304,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 86), (blockIndex 227), ByShape.mark86, ByShape.mark227, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27910,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29306,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 86), (blockIndex 228), ByShape.mark86, ByShape.mark228, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29307,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 86), (blockIndex 229), ByShape.mark86, ByShape.mark229, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v29989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 86), (blockIndex 230), ByShape.mark86, ByShape.mark230, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29718,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v29999,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 86), (blockIndex 231), ByShape.mark86, ByShape.mark231, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30000,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 86), (blockIndex 232), ByShape.mark86, ByShape.mark232, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29719,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 86), (blockIndex 233), ByShape.mark86, ByShape.mark233, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29724,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 86), (blockIndex 234), ByShape.mark86, ByShape.mark234, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29721,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 86), (blockIndex 235), ByShape.mark86, ByShape.mark235, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29720,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 86), (blockIndex 236), ByShape.mark86, ByShape.mark236, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30004,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7104
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7136


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 237), ByShape.mark86, ByShape.mark237, ByShape.template361, [
      (EN.Certificate.SharedKeys.v29767,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
      (EN.Certificate.SharedKeys.v30032,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 86), (blockIndex 238), ByShape.mark86, ByShape.mark238, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29784,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30042,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 86), (blockIndex 239), ByShape.mark86, ByShape.mark239, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30043,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 86), (blockIndex 240), ByShape.mark86, ByShape.mark240, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 86), (blockIndex 241), ByShape.mark86, ByShape.mark241, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30026,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 86), (blockIndex 242), ByShape.mark86, ByShape.mark242, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30050,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 86), (blockIndex 243), ByShape.mark86, ByShape.mark243, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29787,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30045,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 86), (blockIndex 244), ByShape.mark86, ByShape.mark244, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29786,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30046,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 86), (blockIndex 245), ByShape.mark86, ByShape.mark245, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29788,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30047,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 86), (blockIndex 246), ByShape.mark86, ByShape.mark246, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29906,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30119,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 86), (blockIndex 247), ByShape.mark86, ByShape.mark247, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29924,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30130,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 86), (blockIndex 248), ByShape.mark86, ByShape.mark248, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29916,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30125,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 86), (blockIndex 249), ByShape.mark86, ByShape.mark249, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29925,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30131,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 86), (blockIndex 250), ByShape.mark86, ByShape.mark250, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29929,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30133,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 86), (blockIndex 251), ByShape.mark86, ByShape.mark251, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29910,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v30074,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 86), (blockIndex 252), ByShape.mark86, ByShape.mark252, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29926,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 86), (blockIndex 253), ByShape.mark86, ByShape.mark253, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29919,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v30095,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 86), (blockIndex 254), ByShape.mark86, ByShape.mark254, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29927,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30112,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 86), (blockIndex 255), ByShape.mark86, ByShape.mark255, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29952,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30210,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 86), (blockIndex 256), ByShape.mark86, ByShape.mark256, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29970,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30221,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 86), (blockIndex 257), ByShape.mark86, ByShape.mark257, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29962,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30216,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 86), (blockIndex 258), ByShape.mark86, ByShape.mark258, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29971,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30222,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 86), (blockIndex 259), ByShape.mark86, ByShape.mark259, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29945,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30153,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 86), (blockIndex 260), ByShape.mark86, ByShape.mark260, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29975,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30224,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 86), (blockIndex 261), ByShape.mark86, ByShape.mark261, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29956,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v30165,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 86), (blockIndex 262), ByShape.mark86, ByShape.mark262, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29972,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30195,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 86), (blockIndex 263), ByShape.mark86, ByShape.mark263, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29965,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v30186,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 86), (blockIndex 264), ByShape.mark86, ByShape.mark264, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29973,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30203,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 87), (blockIndex 87), ByShape.mark87, ByShape.mark87, ByShape.template344, [
       (EN.Certificate.SharedKeys.v18993,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v22924,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 87), (blockIndex 88), ByShape.mark87, ByShape.mark88, ByShape.template344, [
       (EN.Certificate.SharedKeys.v18995,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v22926,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 87), (blockIndex 89), ByShape.mark87, ByShape.mark89, ByShape.template344, [
       (EN.Certificate.SharedKeys.v18997,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v22928,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 87), (blockIndex 90), ByShape.mark87, ByShape.mark90, ByShape.template344, [
       (EN.Certificate.SharedKeys.v18996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v22927,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove744)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7136
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7168


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 87), (blockIndex 91), ByShape.mark87, ByShape.mark91, ByShape.template344, [
      (EN.Certificate.SharedKeys.v18998,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove249),
      (EN.Certificate.SharedKeys.v22930,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 87), (blockIndex 92), ByShape.mark87, ByShape.mark92, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19144,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 87), (blockIndex 93), ByShape.mark87, ByShape.mark93, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19155,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23032,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 87), (blockIndex 94), ByShape.mark87, ByShape.mark94, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19153,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23031,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 87), (blockIndex 95), ByShape.mark87, ByShape.mark95, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19156,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 87), (blockIndex 96), ByShape.mark87, ByShape.mark96, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19154,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23022,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 87), (blockIndex 97), ByShape.mark87, ByShape.mark97, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19159,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 87), (blockIndex 98), ByShape.mark87, ByShape.mark98, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19157,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 87), (blockIndex 99), ByShape.mark87, ByShape.mark99, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23038,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 87), (blockIndex 102), ByShape.mark87, ByShape.mark102, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25641,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26292,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 87), (blockIndex 103), ByShape.mark87, ByShape.mark103, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26293,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 87), (blockIndex 104), ByShape.mark87, ByShape.mark104, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25645,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26297,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 87), (blockIndex 105), ByShape.mark87, ByShape.mark105, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25646,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v26295,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 87), (blockIndex 106), ByShape.mark87, ByShape.mark106, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26296,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 87), (blockIndex 107), ByShape.mark87, ByShape.mark107, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25696,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 87), (blockIndex 108), ByShape.mark87, ByShape.mark108, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25697,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26338,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 87), (blockIndex 109), ByShape.mark87, ByShape.mark109, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 87), (blockIndex 110), ByShape.mark87, ByShape.mark110, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 87), (blockIndex 111), ByShape.mark87, ByShape.mark111, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26319,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 87), (blockIndex 112), ByShape.mark87, ByShape.mark112, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26353,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 87), (blockIndex 113), ByShape.mark87, ByShape.mark113, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 87), (blockIndex 114), ByShape.mark87, ByShape.mark114, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 87), (blockIndex 115), ByShape.mark87, ByShape.mark115, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26107,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27053,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 87), (blockIndex 116), ByShape.mark87, ByShape.mark116, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26117,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27064,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 87), (blockIndex 117), ByShape.mark87, ByShape.mark117, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26116,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27063,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 87), (blockIndex 118), ByShape.mark87, ByShape.mark118, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26118,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27065,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 87), (blockIndex 119), ByShape.mark87, ByShape.mark119, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26121,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27071,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 87), (blockIndex 120), ByShape.mark87, ByShape.mark120, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26119,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27066,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 87), (blockIndex 121), ByShape.mark87, ByShape.mark121, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26123,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27069,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 87), (blockIndex 122), ByShape.mark87, ByShape.mark122, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26122,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27068,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 87), (blockIndex 123), ByShape.mark87, ByShape.mark123, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26218,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27131,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 87), (blockIndex 124), ByShape.mark87, ByShape.mark124, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26238,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27142,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7168
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7200


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 87), (blockIndex 125), ByShape.mark87, ByShape.mark125, ByShape.template349, [
      (EN.Certificate.SharedKeys.v26237,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
      (EN.Certificate.SharedKeys.v27141,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 87), (blockIndex 126), ByShape.mark87, ByShape.mark126, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 87), (blockIndex 127), ByShape.mark87, ByShape.mark127, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26228,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27120,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 87), (blockIndex 128), ByShape.mark87, ByShape.mark128, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26242,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27149,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 87), (blockIndex 129), ByShape.mark87, ByShape.mark129, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26240,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27144,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 87), (blockIndex 130), ByShape.mark87, ByShape.mark130, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26244,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27147,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 87), (blockIndex 131), ByShape.mark87, ByShape.mark131, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26243,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27146,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 87), (blockIndex 152), ByShape.mark87, ByShape.mark152, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24873,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove357),
       (EN.Certificate.SharedKeys.v27309,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 87), (blockIndex 153), ByShape.mark87, ByShape.mark153, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24874,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v27310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 87), (blockIndex 154), ByShape.mark87, ByShape.mark154, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove357),
       (EN.Certificate.SharedKeys.v27314,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 87), (blockIndex 155), ByShape.mark87, ByShape.mark155, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24876,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove357),
       (EN.Certificate.SharedKeys.v27312,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 87), (blockIndex 156), ByShape.mark87, ByShape.mark156, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove357),
       (EN.Certificate.SharedKeys.v27316,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 87), (blockIndex 157), ByShape.mark87, ByShape.mark157, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24933,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27338,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 87), (blockIndex 158), ByShape.mark87, ByShape.mark158, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24952,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 87), (blockIndex 159), ByShape.mark87, ByShape.mark159, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24950,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 87), (blockIndex 160), ByShape.mark87, ByShape.mark160, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24951,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 87), (blockIndex 161), ByShape.mark87, ByShape.mark161, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24942,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27338,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 87), (blockIndex 162), ByShape.mark87, ByShape.mark162, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24955,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27351,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 87), (blockIndex 163), ByShape.mark87, ByShape.mark163, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24953,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 87), (blockIndex 164), ByShape.mark87, ByShape.mark164, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24956,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27351,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 87), (blockIndex 167), ByShape.mark87, ByShape.mark167, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove370),
       (EN.Certificate.SharedKeys.v27944,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove844)]⟩,
     ⟨(blockIndex 87), (blockIndex 168), ByShape.mark87, ByShape.mark168, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27620,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove371),
       (EN.Certificate.SharedKeys.v27945,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 87), (blockIndex 169), ByShape.mark87, ByShape.mark169, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove370),
       (EN.Certificate.SharedKeys.v27951,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove844)]⟩,
     ⟨(blockIndex 87), (blockIndex 170), ByShape.mark87, ByShape.mark170, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27621,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove370),
       (EN.Certificate.SharedKeys.v27947,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove844)]⟩,
     ⟨(blockIndex 87), (blockIndex 171), ByShape.mark87, ByShape.mark171, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27622,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove370),
       (EN.Certificate.SharedKeys.v27948,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove844)]⟩,
     ⟨(blockIndex 87), (blockIndex 172), ByShape.mark87, ByShape.mark172, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27647,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27978,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 87), (blockIndex 173), ByShape.mark87, ByShape.mark173, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 87), (blockIndex 174), ByShape.mark87, ByShape.mark174, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27662,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27995,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 87), (blockIndex 175), ByShape.mark87, ByShape.mark175, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 87), (blockIndex 176), ByShape.mark87, ByShape.mark176, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27638,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27968,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 87), (blockIndex 177), ByShape.mark87, ByShape.mark177, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27668,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 87), (blockIndex 178), ByShape.mark87, ByShape.mark178, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27664,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27998,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7200
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7232


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 87), (blockIndex 179), ByShape.mark87, ByShape.mark179, ByShape.template353, [
      (EN.Certificate.SharedKeys.v27665,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
      (EN.Certificate.SharedKeys.v27999,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 87), (blockIndex 180), ByShape.mark87, ByShape.mark180, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28656,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 87), (blockIndex 181), ByShape.mark87, ByShape.mark181, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28665,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 87), (blockIndex 182), ByShape.mark87, ByShape.mark182, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28673,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 87), (blockIndex 183), ByShape.mark87, ByShape.mark183, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28674,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29369,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 87), (blockIndex 184), ByShape.mark87, ByShape.mark184, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28680,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29376,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 87), (blockIndex 185), ByShape.mark87, ByShape.mark185, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28675,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29371,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 87), (blockIndex 186), ByShape.mark87, ByShape.mark186, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28676,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29372,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 87), (blockIndex 187), ByShape.mark87, ByShape.mark187, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28677,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 87), (blockIndex 188), ByShape.mark87, ByShape.mark188, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29427,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 87), (blockIndex 189), ByShape.mark87, ByShape.mark189, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28731,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 87), (blockIndex 190), ByShape.mark87, ByShape.mark190, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28739,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29446,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 87), (blockIndex 191), ByShape.mark87, ByShape.mark191, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28740,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 87), (blockIndex 192), ByShape.mark87, ByShape.mark192, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29416,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 87), (blockIndex 193), ByShape.mark87, ByShape.mark193, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 87), (blockIndex 194), ByShape.mark87, ByShape.mark194, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28741,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29449,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 87), (blockIndex 195), ByShape.mark87, ByShape.mark195, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29450,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 87), (blockIndex 196), ByShape.mark87, ByShape.mark196, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29451,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 87), (blockIndex 197), ByShape.mark87, ByShape.mark197, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27466,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28534,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 87), (blockIndex 198), ByShape.mark87, ByShape.mark198, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27476,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28544,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 87), (blockIndex 199), ByShape.mark87, ByShape.mark199, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27474,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28543,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 87), (blockIndex 200), ByShape.mark87, ByShape.mark200, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27475,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28545,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 87), (blockIndex 201), ByShape.mark87, ByShape.mark201, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27478,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28550,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 87), (blockIndex 202), ByShape.mark87, ByShape.mark202, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27479,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28547,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 87), (blockIndex 203), ByShape.mark87, ByShape.mark203, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27480,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28548,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 87), (blockIndex 204), ByShape.mark87, ByShape.mark204, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27557,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 87), (blockIndex 205), ByShape.mark87, ByShape.mark205, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 87), (blockIndex 206), ByShape.mark87, ByShape.mark206, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27574,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 87), (blockIndex 207), ByShape.mark87, ByShape.mark207, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 87), (blockIndex 208), ByShape.mark87, ByShape.mark208, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27566,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28590,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 87), (blockIndex 209), ByShape.mark87, ByShape.mark209, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 87), (blockIndex 210), ByShape.mark87, ByShape.mark210, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7232
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7264


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 87), (blockIndex 211), ByShape.mark87, ByShape.mark211, ByShape.template357, [
      (EN.Certificate.SharedKeys.v27580,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
      (EN.Certificate.SharedKeys.v28614,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 87), (blockIndex 212), ByShape.mark87, ByShape.mark212, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27783,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 87), (blockIndex 213), ByShape.mark87, ByShape.mark213, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29215,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 87), (blockIndex 214), ByShape.mark87, ByShape.mark214, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27788,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29214,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 87), (blockIndex 215), ByShape.mark87, ByShape.mark215, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27789,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29216,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 87), (blockIndex 216), ByShape.mark87, ByShape.mark216, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29222,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 87), (blockIndex 217), ByShape.mark87, ByShape.mark217, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27791,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29217,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 87), (blockIndex 218), ByShape.mark87, ByShape.mark218, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27794,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29219,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 87), (blockIndex 219), ByShape.mark87, ByShape.mark219, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 87), (blockIndex 220), ByShape.mark87, ByShape.mark220, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29282,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 87), (blockIndex 221), ByShape.mark87, ByShape.mark221, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27891,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29293,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 87), (blockIndex 222), ByShape.mark87, ByShape.mark222, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27889,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29292,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 87), (blockIndex 223), ByShape.mark87, ByShape.mark223, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27890,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29294,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 87), (blockIndex 224), ByShape.mark87, ByShape.mark224, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27880,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29271,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 87), (blockIndex 225), ByShape.mark87, ByShape.mark225, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27894,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29300,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 87), (blockIndex 226), ByShape.mark87, ByShape.mark226, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27892,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29295,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 87), (blockIndex 227), ByShape.mark87, ByShape.mark227, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27895,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29297,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 87), (blockIndex 228), ByShape.mark87, ByShape.mark228, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27896,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29298,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 87), (blockIndex 229), ByShape.mark87, ByShape.mark229, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v29990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 87), (blockIndex 230), ByShape.mark87, ByShape.mark230, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30000,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 87), (blockIndex 231), ByShape.mark87, ByShape.mark231, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30008,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 87), (blockIndex 232), ByShape.mark87, ByShape.mark232, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30009,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 87), (blockIndex 233), ByShape.mark87, ByShape.mark233, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29716,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30014,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 87), (blockIndex 234), ByShape.mark87, ByShape.mark234, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30010,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 87), (blockIndex 235), ByShape.mark87, ByShape.mark235, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 87), (blockIndex 236), ByShape.mark87, ByShape.mark236, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30011,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 87), (blockIndex 237), ByShape.mark87, ByShape.mark237, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 87), (blockIndex 238), ByShape.mark87, ByShape.mark238, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30043,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 87), (blockIndex 239), ByShape.mark87, ByShape.mark239, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29775,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30051,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 87), (blockIndex 240), ByShape.mark87, ByShape.mark240, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30052,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 87), (blockIndex 241), ByShape.mark87, ByShape.mark241, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30027,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 87), (blockIndex 242), ByShape.mark87, ByShape.mark242, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29782,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30057,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7264
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7296


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 87), (blockIndex 243), ByShape.mark87, ByShape.mark243, ByShape.template361, [
      (EN.Certificate.SharedKeys.v29779,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
      (EN.Certificate.SharedKeys.v30053,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 87), (blockIndex 244), ByShape.mark87, ByShape.mark244, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29778,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30045,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 87), (blockIndex 245), ByShape.mark87, ByShape.mark245, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29780,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 87), (blockIndex 246), ByShape.mark87, ByShape.mark246, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29905,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30118,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 87), (blockIndex 247), ByShape.mark87, ByShape.mark247, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29916,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30125,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 87), (blockIndex 248), ByShape.mark87, ByShape.mark248, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29915,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30124,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 87), (blockIndex 249), ByShape.mark87, ByShape.mark249, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29917,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30126,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 87), (blockIndex 250), ByShape.mark87, ByShape.mark250, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29922,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30128,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 87), (blockIndex 251), ByShape.mark87, ByShape.mark251, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29909,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v30073,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 87), (blockIndex 252), ByShape.mark87, ByShape.mark252, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29919,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30103,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 87), (blockIndex 253), ByShape.mark87, ByShape.mark253, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29918,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30094,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 87), (blockIndex 254), ByShape.mark87, ByShape.mark254, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29920,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30111,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 87), (blockIndex 255), ByShape.mark87, ByShape.mark255, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29951,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30209,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 87), (blockIndex 256), ByShape.mark87, ByShape.mark256, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29962,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30216,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 87), (blockIndex 257), ByShape.mark87, ByShape.mark257, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29961,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30215,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 87), (blockIndex 258), ByShape.mark87, ByShape.mark258, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29963,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30217,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 87), (blockIndex 259), ByShape.mark87, ByShape.mark259, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29944,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30152,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 87), (blockIndex 260), ByShape.mark87, ByShape.mark260, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29968,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30219,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 87), (blockIndex 261), ByShape.mark87, ByShape.mark261, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29955,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v30164,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 87), (blockIndex 262), ByShape.mark87, ByShape.mark262, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29965,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30194,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 87), (blockIndex 263), ByShape.mark87, ByShape.mark263, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29964,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30185,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 87), (blockIndex 264), ByShape.mark87, ByShape.mark264, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29966,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30202,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 88), (blockIndex 88), ByShape.mark88, ByShape.mark88, ByShape.template344, [
       (EN.Certificate.SharedKeys.v19004,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v22937,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 88), (blockIndex 89), ByShape.mark88, ByShape.mark89, ByShape.template344, [
       (EN.Certificate.SharedKeys.v19006,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v22939,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 88), (blockIndex 90), ByShape.mark88, ByShape.mark90, ByShape.template344, [
       (EN.Certificate.SharedKeys.v19005,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v22938,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 88), (blockIndex 91), ByShape.mark88, ByShape.mark91, ByShape.template344, [
       (EN.Certificate.SharedKeys.v19007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v22941,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 88), (blockIndex 92), ByShape.mark88, ByShape.mark92, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19147,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23014,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 88), (blockIndex 93), ByShape.mark88, ByShape.mark93, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19171,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 88), (blockIndex 94), ByShape.mark88, ByShape.mark94, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19156,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 88), (blockIndex 95), ByShape.mark88, ByShape.mark95, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19177,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23048,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 88), (blockIndex 96), ByShape.mark88, ByShape.mark96, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19164,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23024,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 88), (blockIndex 97), ByShape.mark88, ByShape.mark97, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23051,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7296
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7328


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 88), (blockIndex 98), ByShape.mark88, ByShape.mark98, ByShape.template345, [
      (EN.Certificate.SharedKeys.v19178,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
      (EN.Certificate.SharedKeys.v23049,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 88), (blockIndex 99), ByShape.mark88, ByShape.mark99, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23053,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 88), (blockIndex 103), ByShape.mark88, ByShape.mark103, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26298,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 88), (blockIndex 104), ByShape.mark88, ByShape.mark104, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 88), (blockIndex 105), ByShape.mark88, ByShape.mark105, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v26300,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 88), (blockIndex 106), ByShape.mark88, ByShape.mark106, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25656,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26301,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 88), (blockIndex 107), ByShape.mark88, ByShape.mark107, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26330,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 88), (blockIndex 108), ByShape.mark88, ByShape.mark108, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26339,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 88), (blockIndex 109), ByShape.mark88, ByShape.mark109, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 88), (blockIndex 110), ByShape.mark88, ByShape.mark110, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26354,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 88), (blockIndex 111), ByShape.mark88, ByShape.mark111, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26320,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 88), (blockIndex 112), ByShape.mark88, ByShape.mark112, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 88), (blockIndex 113), ByShape.mark88, ByShape.mark113, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25716,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26356,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 88), (blockIndex 114), ByShape.mark88, ByShape.mark114, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 88), (blockIndex 115), ByShape.mark88, ByShape.mark115, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26109,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27055,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 88), (blockIndex 116), ByShape.mark88, ByShape.mark116, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26126,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27074,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 88), (blockIndex 117), ByShape.mark88, ByShape.mark117, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26118,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27065,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 88), (blockIndex 118), ByShape.mark88, ByShape.mark118, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26133,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27082,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 88), (blockIndex 119), ByShape.mark88, ByShape.mark119, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26136,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27088,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 88), (blockIndex 120), ByShape.mark88, ByShape.mark120, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26134,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27083,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 88), (blockIndex 121), ByShape.mark88, ByShape.mark121, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26138,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27086,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 88), (blockIndex 122), ByShape.mark88, ByShape.mark122, ByShape.template348, [
       (EN.Certificate.SharedKeys.v26137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v27085,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 88), (blockIndex 123), ByShape.mark88, ByShape.mark123, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27133,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 88), (blockIndex 124), ByShape.mark88, ByShape.mark124, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26247,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27152,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 88), (blockIndex 125), ByShape.mark88, ByShape.mark125, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 88), (blockIndex 126), ByShape.mark88, ByShape.mark126, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26254,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 88), (blockIndex 127), ByShape.mark88, ByShape.mark127, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26230,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27122,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 88), (blockIndex 128), ByShape.mark88, ByShape.mark128, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26257,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 88), (blockIndex 129), ByShape.mark88, ByShape.mark129, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26255,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 88), (blockIndex 130), ByShape.mark88, ByShape.mark130, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26259,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27164,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 88), (blockIndex 131), ByShape.mark88, ByShape.mark131, ByShape.template349, [
       (EN.Certificate.SharedKeys.v26258,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v27163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 88), (blockIndex 152), ByShape.mark88, ByShape.mark152, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24874,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v27310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove829)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7328
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7360


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 88), (blockIndex 154), ByShape.mark88, ByShape.mark154, ByShape.template350, [
      (EN.Certificate.SharedKeys.v24878,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove358),
      (EN.Certificate.SharedKeys.v27314,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 88), (blockIndex 155), ByShape.mark88, ByShape.mark155, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24877,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v27313,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 88), (blockIndex 156), ByShape.mark88, ByShape.mark156, ByShape.template350, [
       (EN.Certificate.SharedKeys.v24880,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove358),
       (EN.Certificate.SharedKeys.v27317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 88), (blockIndex 157), ByShape.mark88, ByShape.mark157, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24934,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27339,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 88), (blockIndex 158), ByShape.mark88, ByShape.mark158, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24959,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27354,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 88), (blockIndex 159), ByShape.mark88, ByShape.mark159, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24951,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 88), (blockIndex 160), ByShape.mark88, ByShape.mark160, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24958,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27353,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 88), (blockIndex 161), ByShape.mark88, ByShape.mark161, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24943,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27340,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 88), (blockIndex 162), ByShape.mark88, ByShape.mark162, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24962,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 88), (blockIndex 163), ByShape.mark88, ByShape.mark163, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24960,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27355,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 88), (blockIndex 164), ByShape.mark88, ByShape.mark164, ByShape.template351, [
       (EN.Certificate.SharedKeys.v24963,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v27359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 88), (blockIndex 167), ByShape.mark88, ByShape.mark167, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27620,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove371),
       (EN.Certificate.SharedKeys.v27945,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 88), (blockIndex 169), ByShape.mark88, ByShape.mark169, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove371),
       (EN.Certificate.SharedKeys.v27951,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 88), (blockIndex 170), ByShape.mark88, ByShape.mark170, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27623,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove371),
       (EN.Certificate.SharedKeys.v27949,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 88), (blockIndex 171), ByShape.mark88, ByShape.mark171, ByShape.template352, [
       (EN.Certificate.SharedKeys.v27624,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove371),
       (EN.Certificate.SharedKeys.v27950,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 88), (blockIndex 172), ByShape.mark88, ByShape.mark172, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27979,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 88), (blockIndex 173), ByShape.mark88, ByShape.mark173, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27656,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 88), (blockIndex 174), ByShape.mark88, ByShape.mark174, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 88), (blockIndex 175), ByShape.mark88, ByShape.mark175, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27669,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 88), (blockIndex 176), ByShape.mark88, ByShape.mark176, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27639,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v27969,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 88), (blockIndex 177), ByShape.mark88, ByShape.mark177, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27674,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28009,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 88), (blockIndex 178), ByShape.mark88, ByShape.mark178, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27670,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28005,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 88), (blockIndex 179), ByShape.mark88, ByShape.mark179, ByShape.template353, [
       (EN.Certificate.SharedKeys.v27671,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove372),
       (EN.Certificate.SharedKeys.v28006,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 88), (blockIndex 180), ByShape.mark88, ByShape.mark180, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 88), (blockIndex 181), ByShape.mark88, ByShape.mark181, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28666,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 88), (blockIndex 182), ByShape.mark88, ByShape.mark182, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28674,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29369,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 88), (blockIndex 183), ByShape.mark88, ByShape.mark183, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28681,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29377,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 88), (blockIndex 184), ByShape.mark88, ByShape.mark184, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28687,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 88), (blockIndex 185), ByShape.mark88, ByShape.mark185, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28682,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 88), (blockIndex 186), ByShape.mark88, ByShape.mark186, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28683,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 88), (blockIndex 187), ByShape.mark88, ByShape.mark187, ByShape.template354, [
       (EN.Certificate.SharedKeys.v28684,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove855)]⟩,
     ⟨(blockIndex 88), (blockIndex 188), ByShape.mark88, ByShape.mark188, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28723,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29428,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7360
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7392


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 88), (blockIndex 189), ByShape.mark88, ByShape.mark189, ByShape.template355, [
      (EN.Certificate.SharedKeys.v28732,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
      (EN.Certificate.SharedKeys.v29438,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 88), (blockIndex 190), ByShape.mark88, ByShape.mark190, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28740,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 88), (blockIndex 191), ByShape.mark88, ByShape.mark191, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28747,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29455,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 88), (blockIndex 192), ByShape.mark88, ByShape.mark192, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29417,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 88), (blockIndex 193), ByShape.mark88, ByShape.mark193, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28753,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29462,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 88), (blockIndex 194), ByShape.mark88, ByShape.mark194, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28748,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29457,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 88), (blockIndex 195), ByShape.mark88, ByShape.mark195, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28749,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29458,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 88), (blockIndex 196), ByShape.mark88, ByShape.mark196, ByShape.template355, [
       (EN.Certificate.SharedKeys.v28750,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v29459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove857)]⟩,
     ⟨(blockIndex 88), (blockIndex 197), ByShape.mark88, ByShape.mark197, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27467,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28536,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 88), (blockIndex 198), ByShape.mark88, ByShape.mark198, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27483,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28553,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 88), (blockIndex 199), ByShape.mark88, ByShape.mark199, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27475,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28545,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 88), (blockIndex 200), ByShape.mark88, ByShape.mark200, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27482,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28560,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 88), (blockIndex 201), ByShape.mark88, ByShape.mark201, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28565,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 88), (blockIndex 202), ByShape.mark88, ByShape.mark202, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27486,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28562,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 88), (blockIndex 203), ByShape.mark88, ByShape.mark203, ByShape.template356, [
       (EN.Certificate.SharedKeys.v27487,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v28563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 88), (blockIndex 204), ByShape.mark88, ByShape.mark204, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 88), (blockIndex 205), ByShape.mark88, ByShape.mark205, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 88), (blockIndex 206), ByShape.mark88, ByShape.mark206, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 88), (blockIndex 207), ByShape.mark88, ByShape.mark207, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28626,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 88), (blockIndex 208), ByShape.mark88, ByShape.mark208, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27567,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28592,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 88), (blockIndex 209), ByShape.mark88, ByShape.mark209, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28631,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 88), (blockIndex 210), ByShape.mark88, ByShape.mark210, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27586,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28628,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 88), (blockIndex 211), ByShape.mark88, ByShape.mark211, ByShape.template357, [
       (EN.Certificate.SharedKeys.v27587,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v28629,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 88), (blockIndex 212), ByShape.mark88, ByShape.mark212, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27784,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 88), (blockIndex 213), ByShape.mark88, ByShape.mark213, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29225,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 88), (blockIndex 214), ByShape.mark88, ByShape.mark214, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27789,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29216,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 88), (blockIndex 215), ByShape.mark88, ByShape.mark215, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29233,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 88), (blockIndex 216), ByShape.mark88, ByShape.mark216, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27800,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 88), (blockIndex 217), ByShape.mark88, ByShape.mark217, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27792,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v29234,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 88), (blockIndex 218), ByShape.mark88, ByShape.mark218, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27801,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29236,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 88), (blockIndex 219), ByShape.mark88, ByShape.mark219, ByShape.template358, [
       (EN.Certificate.SharedKeys.v27802,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v29237,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 88), (blockIndex 220), ByShape.mark88, ByShape.mark220, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27871,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29284,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7392
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7424


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 88), (blockIndex 221), ByShape.mark88, ByShape.mark221, ByShape.template359, [
      (EN.Certificate.SharedKeys.v27899,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
      (EN.Certificate.SharedKeys.v29303,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 88), (blockIndex 222), ByShape.mark88, ByShape.mark222, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27890,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29294,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 88), (blockIndex 223), ByShape.mark88, ByShape.mark223, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27898,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29311,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 88), (blockIndex 224), ByShape.mark88, ByShape.mark224, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29273,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 88), (blockIndex 225), ByShape.mark88, ByShape.mark225, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27902,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 88), (blockIndex 226), ByShape.mark88, ByShape.mark226, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27900,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29312,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 88), (blockIndex 227), ByShape.mark88, ByShape.mark227, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27903,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29314,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 88), (blockIndex 228), ByShape.mark88, ByShape.mark228, ByShape.template359, [
       (EN.Certificate.SharedKeys.v27904,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v29315,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 88), (blockIndex 229), ByShape.mark88, ByShape.mark229, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v29991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 88), (blockIndex 230), ByShape.mark88, ByShape.mark230, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29719,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 88), (blockIndex 231), ByShape.mark88, ByShape.mark231, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30009,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 88), (blockIndex 232), ByShape.mark88, ByShape.mark232, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29726,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30015,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 88), (blockIndex 233), ByShape.mark88, ByShape.mark233, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29731,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 88), (blockIndex 234), ByShape.mark88, ByShape.mark234, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29728,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30011,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 88), (blockIndex 235), ByShape.mark88, ByShape.mark235, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29727,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30004,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 88), (blockIndex 236), ByShape.mark88, ByShape.mark236, ByShape.template360, [
       (EN.Certificate.SharedKeys.v29729,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30016,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 88), (blockIndex 237), ByShape.mark88, ByShape.mark237, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29768,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 88), (blockIndex 238), ByShape.mark88, ByShape.mark238, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 88), (blockIndex 239), ByShape.mark88, ByShape.mark239, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30052,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 88), (blockIndex 240), ByShape.mark88, ByShape.mark240, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29792,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30058,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 88), (blockIndex 241), ByShape.mark88, ByShape.mark241, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30028,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 88), (blockIndex 242), ByShape.mark88, ByShape.mark242, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30062,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 88), (blockIndex 243), ByShape.mark88, ByShape.mark243, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29794,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 88), (blockIndex 244), ByShape.mark88, ByShape.mark244, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30047,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1007)]⟩,
     ⟨(blockIndex 88), (blockIndex 245), ByShape.mark88, ByShape.mark245, ByShape.template361, [
       (EN.Certificate.SharedKeys.v29795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v30059,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 88), (blockIndex 246), ByShape.mark88, ByShape.mark246, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30120,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 88), (blockIndex 247), ByShape.mark88, ByShape.mark247, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29925,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30131,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 88), (blockIndex 248), ByShape.mark88, ByShape.mark248, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29917,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30126,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 88), (blockIndex 249), ByShape.mark88, ByShape.mark249, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29931,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30135,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 88), (blockIndex 250), ByShape.mark88, ByShape.mark250, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29934,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 88), (blockIndex 251), ByShape.mark88, ByShape.mark251, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v30075,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 88), (blockIndex 252), ByShape.mark88, ByShape.mark252, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29927,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove512),
       (EN.Certificate.SharedKeys.v30105,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7424
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives7456


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 88), (blockIndex 253), ByShape.mark88, ByShape.mark253, ByShape.template362, [
      (EN.Certificate.SharedKeys.v29920,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove512),
      (EN.Certificate.SharedKeys.v30096,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 88), (blockIndex 254), ByShape.mark88, ByShape.mark254, ByShape.template362, [
       (EN.Certificate.SharedKeys.v29932,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove511),
       (EN.Certificate.SharedKeys.v30113,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 88), (blockIndex 255), ByShape.mark88, ByShape.mark255, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29953,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30211,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 88), (blockIndex 256), ByShape.mark88, ByShape.mark256, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29971,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30222,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 88), (blockIndex 257), ByShape.mark88, ByShape.mark257, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29963,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30217,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 88), (blockIndex 258), ByShape.mark88, ByShape.mark258, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29977,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30226,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 88), (blockIndex 259), ByShape.mark88, ByShape.mark259, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29946,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30154,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 88), (blockIndex 260), ByShape.mark88, ByShape.mark260, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29980,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30228,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 88), (blockIndex 261), ByShape.mark88, ByShape.mark261, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29957,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v30166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 88), (blockIndex 262), ByShape.mark88, ByShape.mark262, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29973,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v30196,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 88), (blockIndex 263), ByShape.mark88, ByShape.mark263, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29966,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v30187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 88), (blockIndex 264), ByShape.mark88, ByShape.mark264, ByShape.template363, [
       (EN.Certificate.SharedKeys.v29978,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v30204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 89), (blockIndex 89), ByShape.mark89, ByShape.mark89, ByShape.template344, [
       (EN.Certificate.SharedKeys.v19013,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v22948,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 89), (blockIndex 90), ByShape.mark89, ByShape.mark90, ByShape.template344, [
       (EN.Certificate.SharedKeys.v19010,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v22944,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 89), (blockIndex 91), ByShape.mark89, ByShape.mark91, ByShape.template344, [
       (EN.Certificate.SharedKeys.v19014,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v22950,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove744)]⟩,
     ⟨(blockIndex 89), (blockIndex 92), ByShape.mark89, ByShape.mark92, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19150,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23017,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 89), (blockIndex 93), ByShape.mark89, ByShape.mark93, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 89), (blockIndex 94), ByShape.mark89, ByShape.mark94, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19159,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 89), (blockIndex 95), ByShape.mark89, ByShape.mark95, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23051,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 89), (blockIndex 96), ByShape.mark89, ByShape.mark96, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23027,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 89), (blockIndex 97), ByShape.mark89, ByShape.mark97, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23066,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 89), (blockIndex 98), ByShape.mark89, ByShape.mark98, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19185,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23057,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 89), (blockIndex 99), ByShape.mark89, ByShape.mark99, ByShape.template345, [
       (EN.Certificate.SharedKeys.v19193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v23068,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 89), (blockIndex 104), ByShape.mark89, ByShape.mark104, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25664,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26315,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 89), (blockIndex 105), ByShape.mark89, ByShape.mark105, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25665,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v26311,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 89), (blockIndex 106), ByShape.mark89, ByShape.mark106, ByShape.template346, [
       (EN.Certificate.SharedKeys.v25661,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v26314,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 89), (blockIndex 107), ByShape.mark89, ByShape.mark107, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26336,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 89), (blockIndex 108), ByShape.mark89, ByShape.mark108, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 89), (blockIndex 109), ByShape.mark89, ByShape.mark109, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v26353,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 89), (blockIndex 110), ByShape.mark89, ByShape.mark110, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 89), (blockIndex 111), ByShape.mark89, ByShape.mark111, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26326,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 89), (blockIndex 112), ByShape.mark89, ByShape.mark112, ByShape.template347, [
       (EN.Certificate.SharedKeys.v25717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v26381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove754)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives7456
end
end
end
