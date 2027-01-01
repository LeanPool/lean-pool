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

/- ENReplay.Batches.ProofsBlock316.B0018 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4032


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 84), ByShape.mark54, ByShape.mark84, ByShape.template223, [
      (EN.Certificate.SharedKeys.v21712,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
      (EN.Certificate.SharedKeys.v22377,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 54), (blockIndex 85), ByShape.mark54, ByShape.mark85, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22228,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22957,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 54), (blockIndex 86), ByShape.mark54, ByShape.mark86, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22236,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22966,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 54), (blockIndex 87), ByShape.mark54, ByShape.mark87, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22243,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22974,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 54), (blockIndex 88), ByShape.mark54, ByShape.mark88, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22244,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22975,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 54), (blockIndex 89), ByShape.mark54, ByShape.mark89, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22247,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22980,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 54), (blockIndex 90), ByShape.mark54, ByShape.mark90, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22245,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22976,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 54), (blockIndex 91), ByShape.mark54, ByShape.mark91, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22246,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22978,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 54), (blockIndex 92), ByShape.mark54, ByShape.mark92, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22283,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23023,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 54), (blockIndex 93), ByShape.mark54, ByShape.mark93, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22291,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23032,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 54), (blockIndex 94), ByShape.mark54, ByShape.mark94, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22298,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23040,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 54), (blockIndex 95), ByShape.mark54, ByShape.mark95, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22299,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 54), (blockIndex 96), ByShape.mark54, ByShape.mark96, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22274,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23013,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 54), (blockIndex 97), ByShape.mark54, ByShape.mark97, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23046,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 54), (blockIndex 98), ByShape.mark54, ByShape.mark98, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22300,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23042,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 54), (blockIndex 99), ByShape.mark54, ByShape.mark99, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22301,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 54), (blockIndex 115), ByShape.mark54, ByShape.mark115, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22811,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23330,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 54), (blockIndex 117), ByShape.mark54, ByShape.mark117, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23339,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 54), (blockIndex 118), ByShape.mark54, ByShape.mark118, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22820,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23340,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 54), (blockIndex 119), ByShape.mark54, ByShape.mark119, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22823,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23344,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 54), (blockIndex 120), ByShape.mark54, ByShape.mark120, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22821,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23341,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 54), (blockIndex 122), ByShape.mark54, ByShape.mark122, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22822,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23343,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 54), (blockIndex 123), ByShape.mark54, ByShape.mark123, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22853,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 54), (blockIndex 125), ByShape.mark54, ByShape.mark125, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22861,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23390,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 54), (blockIndex 126), ByShape.mark54, ByShape.mark126, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22862,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23391,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 54), (blockIndex 127), ByShape.mark54, ByShape.mark127, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22845,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23372,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 54), (blockIndex 128), ByShape.mark54, ByShape.mark128, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23395,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 54), (blockIndex 129), ByShape.mark54, ByShape.mark129, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22863,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23392,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 54), (blockIndex 131), ByShape.mark54, ByShape.mark131, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22864,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23394,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 54), (blockIndex 132), ByShape.mark54, ByShape.mark132, ByShape.template238, [
       (EN.Certificate.SharedKeys.v04572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 54), (blockIndex 133), ByShape.mark54, ByShape.mark133, ByShape.template239, [
       (EN.Certificate.SharedKeys.v21651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v22329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 54), (blockIndex 136), ByShape.mark54, ByShape.mark136, ByShape.template238, [
       (EN.Certificate.SharedKeys.v04597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4032
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4064


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 137), ByShape.mark54, ByShape.mark137, ByShape.template239, [
      (EN.Certificate.SharedKeys.v21656,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v22341,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 54), (blockIndex 138), ByShape.mark54, ByShape.mark138, ByShape.template238, [
       (EN.Certificate.SharedKeys.v04603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 54), (blockIndex 139), ByShape.mark54, ByShape.mark139, ByShape.template239, [
       (EN.Certificate.SharedKeys.v21645,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v22336,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 54), (blockIndex 140), ByShape.mark54, ByShape.mark140, ByShape.template238, [
       (EN.Certificate.SharedKeys.v04608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 54), (blockIndex 141), ByShape.mark54, ByShape.mark141, ByShape.template239, [
       (EN.Certificate.SharedKeys.v21658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v22345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 54), (blockIndex 142), ByShape.mark54, ByShape.mark142, ByShape.template239, [
       (EN.Certificate.SharedKeys.v21657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v22343,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 54), (blockIndex 143), ByShape.mark54, ByShape.mark143, ByShape.template240, [
       (EN.Certificate.SharedKeys.v21717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v22368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 54), (blockIndex 145), ByShape.mark54, ByShape.mark145, ByShape.template240, [
       (EN.Certificate.SharedKeys.v21722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v22380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 54), (blockIndex 146), ByShape.mark54, ByShape.mark146, ByShape.template240, [
       (EN.Certificate.SharedKeys.v21711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v22375,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 54), (blockIndex 147), ByShape.mark54, ByShape.mark147, ByShape.template240, [
       (EN.Certificate.SharedKeys.v21711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v22360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 54), (blockIndex 148), ByShape.mark54, ByShape.mark148, ByShape.template240, [
       (EN.Certificate.SharedKeys.v21724,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v22384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 54), (blockIndex 149), ByShape.mark54, ByShape.mark149, ByShape.template240, [
       (EN.Certificate.SharedKeys.v21723,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v22382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 54), (blockIndex 150), ByShape.mark54, ByShape.mark150, ByShape.template241, [
       (EN.Certificate.SharedKeys.v22229,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v22958,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 54), (blockIndex 151), ByShape.mark54, ByShape.mark151, ByShape.template241, [
       (EN.Certificate.SharedKeys.v22237,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v22967,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 54), (blockIndex 152), ByShape.mark54, ByShape.mark152, ByShape.template241, [
       (EN.Certificate.SharedKeys.v22250,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v22982,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 54), (blockIndex 153), ByShape.mark54, ByShape.mark153, ByShape.template241, [
       (EN.Certificate.SharedKeys.v22244,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v22975,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 54), (blockIndex 154), ByShape.mark54, ByShape.mark154, ByShape.template241, [
       (EN.Certificate.SharedKeys.v22253,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v22987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 54), (blockIndex 155), ByShape.mark54, ByShape.mark155, ByShape.template241, [
       (EN.Certificate.SharedKeys.v22251,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v22983,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 54), (blockIndex 156), ByShape.mark54, ByShape.mark156, ByShape.template241, [
       (EN.Certificate.SharedKeys.v22252,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v22985,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 54), (blockIndex 157), ByShape.mark54, ByShape.mark157, ByShape.template242, [
       (EN.Certificate.SharedKeys.v22284,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v23024,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 54), (blockIndex 158), ByShape.mark54, ByShape.mark158, ByShape.template242, [
       (EN.Certificate.SharedKeys.v22292,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v23033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 54), (blockIndex 159), ByShape.mark54, ByShape.mark159, ByShape.template242, [
       (EN.Certificate.SharedKeys.v22305,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v23048,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 54), (blockIndex 160), ByShape.mark54, ByShape.mark160, ByShape.template242, [
       (EN.Certificate.SharedKeys.v22299,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v23041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 54), (blockIndex 161), ByShape.mark54, ByShape.mark161, ByShape.template242, [
       (EN.Certificate.SharedKeys.v22275,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v23014,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 54), (blockIndex 162), ByShape.mark54, ByShape.mark162, ByShape.template242, [
       (EN.Certificate.SharedKeys.v22308,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v23053,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 54), (blockIndex 163), ByShape.mark54, ByShape.mark163, ByShape.template242, [
       (EN.Certificate.SharedKeys.v22306,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v23049,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 54), (blockIndex 164), ByShape.mark54, ByShape.mark164, ByShape.template242, [
       (EN.Certificate.SharedKeys.v22307,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v23051,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 54), (blockIndex 180), ByShape.mark54, ByShape.mark180, ByShape.template243, [
       (EN.Certificate.SharedKeys.v22812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v23331,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 54), (blockIndex 182), ByShape.mark54, ByShape.mark182, ByShape.template243, [
       (EN.Certificate.SharedKeys.v22825,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v23346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 54), (blockIndex 183), ByShape.mark54, ByShape.mark183, ByShape.template243, [
       (EN.Certificate.SharedKeys.v22820,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v23340,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 54), (blockIndex 184), ByShape.mark54, ByShape.mark184, ByShape.template243, [
       (EN.Certificate.SharedKeys.v22828,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v23350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 54), (blockIndex 185), ByShape.mark54, ByShape.mark185, ByShape.template243, [
       (EN.Certificate.SharedKeys.v22826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v23347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove813)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4064
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4096


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 187), ByShape.mark54, ByShape.mark187, ByShape.template243, [
      (EN.Certificate.SharedKeys.v22827,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove327),
      (EN.Certificate.SharedKeys.v23349,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 54), (blockIndex 188), ByShape.mark54, ByShape.mark188, ByShape.template244, [
       (EN.Certificate.SharedKeys.v22854,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v23382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 54), (blockIndex 190), ByShape.mark54, ByShape.mark190, ByShape.template244, [
       (EN.Certificate.SharedKeys.v22867,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v23397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 54), (blockIndex 191), ByShape.mark54, ByShape.mark191, ByShape.template244, [
       (EN.Certificate.SharedKeys.v22862,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v23391,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 54), (blockIndex 192), ByShape.mark54, ByShape.mark192, ByShape.template244, [
       (EN.Certificate.SharedKeys.v22846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v23373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 54), (blockIndex 193), ByShape.mark54, ByShape.mark193, ByShape.template244, [
       (EN.Certificate.SharedKeys.v22870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v23401,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 54), (blockIndex 194), ByShape.mark54, ByShape.mark194, ByShape.template244, [
       (EN.Certificate.SharedKeys.v22868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v23398,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 54), (blockIndex 196), ByShape.mark54, ByShape.mark196, ByShape.template244, [
       (EN.Certificate.SharedKeys.v22869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v23400,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 54), (blockIndex 197), ByShape.mark54, ByShape.mark197, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23528,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23778,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 54), (blockIndex 199), ByShape.mark54, ByShape.mark199, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23533,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23784,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 54), (blockIndex 200), ByShape.mark54, ByShape.mark200, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23534,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 54), (blockIndex 201), ByShape.mark54, ByShape.mark201, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23537,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 54), (blockIndex 202), ByShape.mark54, ByShape.mark202, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23535,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23787,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 54), (blockIndex 203), ByShape.mark54, ByShape.mark203, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23536,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23788,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 54), (blockIndex 204), ByShape.mark54, ByShape.mark204, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23555,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 54), (blockIndex 206), ByShape.mark54, ByShape.mark206, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23560,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 54), (blockIndex 207), ByShape.mark54, ByShape.mark207, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23561,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 54), (blockIndex 208), ByShape.mark54, ByShape.mark208, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23549,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 54), (blockIndex 209), ByShape.mark54, ByShape.mark209, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23824,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 54), (blockIndex 210), ByShape.mark54, ByShape.mark210, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23562,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23821,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 54), (blockIndex 211), ByShape.mark54, ByShape.mark211, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23822,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 54), (blockIndex 212), ByShape.mark54, ByShape.mark212, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23691,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23958,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 54), (blockIndex 213), ByShape.mark54, ByShape.mark213, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23966,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 54), (blockIndex 214), ByShape.mark54, ByShape.mark214, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23972,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 54), (blockIndex 215), ByShape.mark54, ByShape.mark215, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23705,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23973,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 54), (blockIndex 216), ByShape.mark54, ByShape.mark216, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23977,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 54), (blockIndex 217), ByShape.mark54, ByShape.mark217, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23706,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23961,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove896)]⟩,
     ⟨(blockIndex 54), (blockIndex 218), ByShape.mark54, ByShape.mark218, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23974,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 54), (blockIndex 219), ByShape.mark54, ByShape.mark219, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23975,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 54), (blockIndex 220), ByShape.mark54, ByShape.mark220, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23739,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v23991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 54), (blockIndex 221), ByShape.mark54, ByShape.mark221, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v23999,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 54), (blockIndex 222), ByShape.mark54, ByShape.mark222, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v24005,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4096
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4128


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 223), ByShape.mark54, ByShape.mark223, ByShape.template233, [
      (EN.Certificate.SharedKeys.v23753,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
      (EN.Certificate.SharedKeys.v24006,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 54), (blockIndex 224), ByShape.mark54, ByShape.mark224, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23731,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v23986,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 54), (blockIndex 225), ByShape.mark54, ByShape.mark225, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v24010,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 54), (blockIndex 226), ByShape.mark54, ByShape.mark226, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v23994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 54), (blockIndex 227), ByShape.mark54, ByShape.mark227, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v24007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 54), (blockIndex 228), ByShape.mark54, ByShape.mark228, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v24008,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 54), (blockIndex 246), ByShape.mark54, ByShape.mark246, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23915,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 54), (blockIndex 248), ByShape.mark54, ByShape.mark248, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23922,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24045,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 54), (blockIndex 249), ByShape.mark54, ByShape.mark249, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23923,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24046,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 54), (blockIndex 250), ByShape.mark54, ByShape.mark250, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23926,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24047,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 54), (blockIndex 251), ByShape.mark54, ByShape.mark251, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23918,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove449),
       (EN.Certificate.SharedKeys.v24022,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 54), (blockIndex 253), ByShape.mark54, ByShape.mark253, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23924,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 54), (blockIndex 254), ByShape.mark54, ByShape.mark254, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23925,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove944)]⟩,
     ⟨(blockIndex 54), (blockIndex 255), ByShape.mark54, ByShape.mark255, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23939,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24086,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 54), (blockIndex 257), ByShape.mark54, ByShape.mark257, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23946,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24090,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 54), (blockIndex 258), ByShape.mark54, ByShape.mark258, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23947,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24091,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 54), (blockIndex 259), ByShape.mark54, ByShape.mark259, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23934,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24058,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 54), (blockIndex 260), ByShape.mark54, ByShape.mark260, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23950,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24092,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 54), (blockIndex 261), ByShape.mark54, ByShape.mark261, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23942,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove455),
       (EN.Certificate.SharedKeys.v24067,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 54), (blockIndex 263), ByShape.mark54, ByShape.mark263, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23948,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 54), (blockIndex 264), ByShape.mark54, ByShape.mark264, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23949,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24081,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove954)]⟩,
     ⟨(blockIndex 56), (blockIndex 56), ByShape.mark56, ByShape.mark56, ByShape.template219, [
       (EN.Certificate.SharedKeys.v17761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v21584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove642)]⟩,
     ⟨(blockIndex 56), (blockIndex 57), ByShape.mark56, ByShape.mark57, ByShape.template219, [
       (EN.Certificate.SharedKeys.v17762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v21585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove643)]⟩,
     ⟨(blockIndex 56), (blockIndex 59), ByShape.mark56, ByShape.mark59, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17827,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21596,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 56), (blockIndex 61), ByShape.mark56, ByShape.mark61, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17839,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 56), (blockIndex 63), ByShape.mark56, ByShape.mark63, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17834,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 56), (blockIndex 64), ByShape.mark56, ByShape.mark64, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 56), (blockIndex 65), ByShape.mark56, ByShape.mark65, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 56), (blockIndex 67), ByShape.mark56, ByShape.mark67, ByShape.template221, [
       (EN.Certificate.SharedKeys.v04579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 56), (blockIndex 68), ByShape.mark56, ByShape.mark68, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22334,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 56), (blockIndex 71), ByShape.mark56, ByShape.mark71, ByShape.template221, [
       (EN.Certificate.SharedKeys.v04609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 56), (blockIndex 72), ByShape.mark56, ByShape.mark72, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21647,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22340,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4128
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4160


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 73), ByShape.mark56, ByShape.mark73, ByShape.template221, [
      (EN.Certificate.SharedKeys.v04608,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 56), (blockIndex 74), ByShape.mark56, ByShape.mark74, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 56), (blockIndex 75), ByShape.mark56, ByShape.mark75, ByShape.template221, [
       (EN.Certificate.SharedKeys.v04621,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 56), (blockIndex 76), ByShape.mark56, ByShape.mark76, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22356,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 56), (blockIndex 77), ByShape.mark56, ByShape.mark77, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21661,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 56), (blockIndex 78), ByShape.mark56, ByShape.mark78, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21719,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 56), (blockIndex 80), ByShape.mark56, ByShape.mark80, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 56), (blockIndex 81), ByShape.mark56, ByShape.mark81, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21724,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 56), (blockIndex 82), ByShape.mark56, ByShape.mark82, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v22364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 56), (blockIndex 83), ByShape.mark56, ByShape.mark83, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21729,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22395,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 56), (blockIndex 84), ByShape.mark56, ByShape.mark84, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21727,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22391,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 56), (blockIndex 85), ByShape.mark56, ByShape.mark85, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22232,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22963,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 56), (blockIndex 86), ByShape.mark56, ByShape.mark86, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22240,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22972,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 56), (blockIndex 87), ByShape.mark56, ByShape.mark87, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22247,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22980,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 56), (blockIndex 88), ByShape.mark56, ByShape.mark88, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22253,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 56), (blockIndex 89), ByShape.mark56, ByShape.mark89, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22265,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v23007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 56), (blockIndex 90), ByShape.mark56, ByShape.mark90, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22258,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22993,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 56), (blockIndex 91), ByShape.mark56, ByShape.mark91, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22262,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v23002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 56), (blockIndex 92), ByShape.mark56, ByShape.mark92, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22287,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23029,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 56), (blockIndex 93), ByShape.mark56, ByShape.mark93, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22295,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23038,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 56), (blockIndex 94), ByShape.mark56, ByShape.mark94, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23046,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 56), (blockIndex 95), ByShape.mark56, ByShape.mark95, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22308,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23053,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 56), (blockIndex 96), ByShape.mark56, ByShape.mark96, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22278,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 56), (blockIndex 97), ByShape.mark56, ByShape.mark97, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22320,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23073,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 56), (blockIndex 98), ByShape.mark56, ByShape.mark98, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22313,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23059,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 56), (blockIndex 99), ByShape.mark56, ByShape.mark99, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23068,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 56), (blockIndex 115), ByShape.mark56, ByShape.mark115, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22816,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23336,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 56), (blockIndex 117), ByShape.mark56, ByShape.mark117, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22823,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23344,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 56), (blockIndex 118), ByShape.mark56, ByShape.mark118, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22828,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 56), (blockIndex 119), ByShape.mark56, ByShape.mark119, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22839,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 56), (blockIndex 120), ByShape.mark56, ByShape.mark120, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22833,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23356,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 56), (blockIndex 122), ByShape.mark56, ByShape.mark122, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22837,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4160
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4192


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 123), ByShape.mark56, ByShape.mark123, ByShape.template229, [
      (EN.Certificate.SharedKeys.v22858,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
      (EN.Certificate.SharedKeys.v23387,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 56), (blockIndex 125), ByShape.mark56, ByShape.mark125, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23395,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 56), (blockIndex 126), ByShape.mark56, ByShape.mark126, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23401,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 56), (blockIndex 127), ByShape.mark56, ByShape.mark127, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22849,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23377,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 56), (blockIndex 128), ByShape.mark56, ByShape.mark128, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23417,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 56), (blockIndex 129), ByShape.mark56, ByShape.mark129, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23407,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 56), (blockIndex 131), ByShape.mark56, ByShape.mark131, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23415,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 56), (blockIndex 197), ByShape.mark56, ByShape.mark197, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23530,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23783,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 56), (blockIndex 199), ByShape.mark56, ByShape.mark199, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23537,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 56), (blockIndex 201), ByShape.mark56, ByShape.mark201, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23543,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23802,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 56), (blockIndex 202), ByShape.mark56, ByShape.mark202, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23541,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 56), (blockIndex 204), ByShape.mark56, ByShape.mark204, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23557,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 56), (blockIndex 206), ByShape.mark56, ByShape.mark206, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23824,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 56), (blockIndex 208), ByShape.mark56, ByShape.mark208, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23551,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 56), (blockIndex 209), ByShape.mark56, ByShape.mark209, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23836,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 56), (blockIndex 210), ByShape.mark56, ByShape.mark210, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23832,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 56), (blockIndex 212), ByShape.mark56, ByShape.mark212, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23694,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23963,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 56), (blockIndex 213), ByShape.mark56, ByShape.mark213, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23970,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 56), (blockIndex 214), ByShape.mark56, ByShape.mark214, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23977,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 56), (blockIndex 216), ByShape.mark56, ByShape.mark216, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23979,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove896)]⟩,
     ⟨(blockIndex 56), (blockIndex 217), ByShape.mark56, ByShape.mark217, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23962,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove896)]⟩,
     ⟨(blockIndex 56), (blockIndex 218), ByShape.mark56, ByShape.mark218, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23719,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23976,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove896)]⟩,
     ⟨(blockIndex 56), (blockIndex 220), ByShape.mark56, ByShape.mark220, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v23996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 56), (blockIndex 221), ByShape.mark56, ByShape.mark221, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23749,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v24003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 56), (blockIndex 222), ByShape.mark56, ByShape.mark222, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v24010,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 56), (blockIndex 224), ByShape.mark56, ByShape.mark224, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23734,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v23987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 56), (blockIndex 225), ByShape.mark56, ByShape.mark225, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23770,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v24012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 56), (blockIndex 226), ByShape.mark56, ByShape.mark226, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v23995,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 56), (blockIndex 227), ByShape.mark56, ByShape.mark227, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23767,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v24009,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 56), (blockIndex 246), ByShape.mark56, ByShape.mark246, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23919,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24042,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 56), (blockIndex 248), ByShape.mark56, ByShape.mark248, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23926,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24047,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 56), (blockIndex 250), ByShape.mark56, ByShape.mark250, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23928,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24049,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4192
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4224


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 251), ByShape.mark56, ByShape.mark251, ByShape.template236, [
      (EN.Certificate.SharedKeys.v23919,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove449),
      (EN.Certificate.SharedKeys.v24023,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 56), (blockIndex 253), ByShape.mark56, ByShape.mark253, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23926,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove449),
       (EN.Certificate.SharedKeys.v24037,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 56), (blockIndex 255), ByShape.mark56, ByShape.mark255, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23943,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24087,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 56), (blockIndex 257), ByShape.mark56, ByShape.mark257, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23950,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24092,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 56), (blockIndex 259), ByShape.mark56, ByShape.mark259, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23935,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24059,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 56), (blockIndex 260), ByShape.mark56, ByShape.mark260, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23952,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24094,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 56), (blockIndex 261), ByShape.mark56, ByShape.mark261, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23943,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove455),
       (EN.Certificate.SharedKeys.v24068,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 56), (blockIndex 263), ByShape.mark56, ByShape.mark263, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23950,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove455),
       (EN.Certificate.SharedKeys.v24082,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 57), (blockIndex 57), ByShape.mark57, ByShape.mark57, ByShape.template219, [
       (EN.Certificate.SharedKeys.v17764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v21588,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove642)]⟩,
     ⟨(blockIndex 57), (blockIndex 58), ByShape.mark57, ByShape.mark58, ByShape.template219, [
       (EN.Certificate.SharedKeys.v17766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v21590,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove642)]⟩,
     ⟨(blockIndex 57), (blockIndex 59), ByShape.mark57, ByShape.mark59, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17829,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 57), (blockIndex 60), ByShape.mark57, ByShape.mark60, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17831,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v21599,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove646)]⟩,
     ⟨(blockIndex 57), (blockIndex 61), ByShape.mark57, ByShape.mark61, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17841,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 57), (blockIndex 63), ByShape.mark57, ByShape.mark63, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17836,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21599,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 57), (blockIndex 64), ByShape.mark57, ByShape.mark64, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 57), (blockIndex 65), ByShape.mark57, ByShape.mark65, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 57), (blockIndex 66), ByShape.mark57, ByShape.mark66, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v21607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove648)]⟩,
     ⟨(blockIndex 57), (blockIndex 67), ByShape.mark57, ByShape.mark67, ByShape.template221, [
       (EN.Certificate.SharedKeys.v04585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 57), (blockIndex 68), ByShape.mark57, ByShape.mark68, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21654,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22332,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 57), (blockIndex 69), ByShape.mark57, ByShape.mark69, ByShape.template221, [
       (EN.Certificate.SharedKeys.v04591,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 57), (blockIndex 70), ByShape.mark57, ByShape.mark70, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v22333,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove679)]⟩,
     ⟨(blockIndex 57), (blockIndex 71), ByShape.mark57, ByShape.mark71, ByShape.template221, [
       (EN.Certificate.SharedKeys.v04615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 57), (blockIndex 72), ByShape.mark57, ByShape.mark72, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22339,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 57), (blockIndex 73), ByShape.mark57, ByShape.mark73, ByShape.template221, [
       (EN.Certificate.SharedKeys.v04614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 57), (blockIndex 74), ByShape.mark57, ByShape.mark74, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21659,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22344,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 57), (blockIndex 75), ByShape.mark57, ByShape.mark75, ByShape.template221, [
       (EN.Certificate.SharedKeys.v04626,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 57), (blockIndex 76), ByShape.mark57, ByShape.mark76, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21664,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22355,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 57), (blockIndex 77), ByShape.mark57, ByShape.mark77, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21662,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22351,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 57), (blockIndex 78), ByShape.mark57, ByShape.mark78, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21720,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22371,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 57), (blockIndex 79), ByShape.mark57, ByShape.mark79, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21721,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v22372,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove683)]⟩,
     ⟨(blockIndex 57), (blockIndex 80), ByShape.mark57, ByShape.mark80, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22378,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 57), (blockIndex 81), ByShape.mark57, ByShape.mark81, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21725,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4224
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4256


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 82), ByShape.mark57, ByShape.mark82, ByShape.template223, [
      (EN.Certificate.SharedKeys.v21714,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove193),
      (EN.Certificate.SharedKeys.v22363,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 57), (blockIndex 83), ByShape.mark57, ByShape.mark83, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21730,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22394,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 57), (blockIndex 84), ByShape.mark57, ByShape.mark84, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21728,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22390,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 57), (blockIndex 85), ByShape.mark57, ByShape.mark85, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22233,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22962,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 57), (blockIndex 86), ByShape.mark57, ByShape.mark86, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22241,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22971,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 57), (blockIndex 87), ByShape.mark57, ByShape.mark87, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22248,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22979,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 57), (blockIndex 88), ByShape.mark57, ByShape.mark88, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22254,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22986,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 57), (blockIndex 89), ByShape.mark57, ByShape.mark89, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22266,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v23005,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 57), (blockIndex 90), ByShape.mark57, ByShape.mark90, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22259,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22992,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 57), (blockIndex 91), ByShape.mark57, ByShape.mark91, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22263,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v23001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 57), (blockIndex 92), ByShape.mark57, ByShape.mark92, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22288,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23028,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 57), (blockIndex 93), ByShape.mark57, ByShape.mark93, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22296,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23037,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 57), (blockIndex 94), ByShape.mark57, ByShape.mark94, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22303,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23045,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 57), (blockIndex 95), ByShape.mark57, ByShape.mark95, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22309,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23052,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 57), (blockIndex 96), ByShape.mark57, ByShape.mark96, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22279,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23018,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 57), (blockIndex 97), ByShape.mark57, ByShape.mark97, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22321,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23071,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 57), (blockIndex 98), ByShape.mark57, ByShape.mark98, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22314,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23058,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 57), (blockIndex 99), ByShape.mark57, ByShape.mark99, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22318,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23067,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 57), (blockIndex 100), ByShape.mark57, ByShape.mark100, ByShape.template226, [
       (EN.Certificate.SharedKeys.v22242,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v22973,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 57), (blockIndex 101), ByShape.mark57, ByShape.mark101, ByShape.template226, [
       (EN.Certificate.SharedKeys.v22234,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v22964,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 57), (blockIndex 102), ByShape.mark57, ByShape.mark102, ByShape.template226, [
       (EN.Certificate.SharedKeys.v22249,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v22981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 57), (blockIndex 103), ByShape.mark57, ByShape.mark103, ByShape.template226, [
       (EN.Certificate.SharedKeys.v22255,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v22988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 57), (blockIndex 104), ByShape.mark57, ByShape.mark104, ByShape.template226, [
       (EN.Certificate.SharedKeys.v22267,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v23008,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 57), (blockIndex 105), ByShape.mark57, ByShape.mark105, ByShape.template226, [
       (EN.Certificate.SharedKeys.v22260,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v22994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 57), (blockIndex 106), ByShape.mark57, ByShape.mark106, ByShape.template226, [
       (EN.Certificate.SharedKeys.v22264,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v23003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 57), (blockIndex 107), ByShape.mark57, ByShape.mark107, ByShape.template227, [
       (EN.Certificate.SharedKeys.v22297,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v23039,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 57), (blockIndex 108), ByShape.mark57, ByShape.mark108, ByShape.template227, [
       (EN.Certificate.SharedKeys.v22289,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v23030,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 57), (blockIndex 109), ByShape.mark57, ByShape.mark109, ByShape.template227, [
       (EN.Certificate.SharedKeys.v22304,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v23047,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 57), (blockIndex 110), ByShape.mark57, ByShape.mark110, ByShape.template227, [
       (EN.Certificate.SharedKeys.v22310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v23054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 57), (blockIndex 111), ByShape.mark57, ByShape.mark111, ByShape.template227, [
       (EN.Certificate.SharedKeys.v22280,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v23020,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 57), (blockIndex 112), ByShape.mark57, ByShape.mark112, ByShape.template227, [
       (EN.Certificate.SharedKeys.v22322,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v23074,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 57), (blockIndex 113), ByShape.mark57, ByShape.mark113, ByShape.template227, [
       (EN.Certificate.SharedKeys.v22315,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v23060,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove713)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4256
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4288


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 114), ByShape.mark57, ByShape.mark114, ByShape.template227, [
      (EN.Certificate.SharedKeys.v22319,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove227),
      (EN.Certificate.SharedKeys.v23069,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 57), (blockIndex 115), ByShape.mark57, ByShape.mark115, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23337,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 57), (blockIndex 116), ByShape.mark57, ByShape.mark116, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove230),
       (EN.Certificate.SharedKeys.v23338,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove717)]⟩,
     ⟨(blockIndex 57), (blockIndex 117), ByShape.mark57, ByShape.mark117, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22824,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 57), (blockIndex 118), ByShape.mark57, ByShape.mark118, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22829,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23351,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 57), (blockIndex 119), ByShape.mark57, ByShape.mark119, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22840,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 57), (blockIndex 120), ByShape.mark57, ByShape.mark120, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22834,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 57), (blockIndex 121), ByShape.mark57, ByShape.mark121, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22835,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove230),
       (EN.Certificate.SharedKeys.v23358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove717)]⟩,
     ⟨(blockIndex 57), (blockIndex 122), ByShape.mark57, ByShape.mark122, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23365,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 57), (blockIndex 123), ByShape.mark57, ByShape.mark123, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22859,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23388,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 57), (blockIndex 124), ByShape.mark57, ByShape.mark124, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22860,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v23389,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 57), (blockIndex 125), ByShape.mark57, ByShape.mark125, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22866,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23396,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 57), (blockIndex 126), ByShape.mark57, ByShape.mark126, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22871,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23402,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 57), (blockIndex 127), ByShape.mark57, ByShape.mark127, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22850,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23378,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 57), (blockIndex 128), ByShape.mark57, ByShape.mark128, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22882,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23418,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 57), (blockIndex 129), ByShape.mark57, ByShape.mark129, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22876,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23408,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 57), (blockIndex 130), ByShape.mark57, ByShape.mark130, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22877,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v23409,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 57), (blockIndex 131), ByShape.mark57, ByShape.mark131, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22880,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23416,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 57), (blockIndex 197), ByShape.mark57, ByShape.mark197, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23531,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23781,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 57), (blockIndex 198), ByShape.mark57, ByShape.mark198, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23532,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove412),
       (EN.Certificate.SharedKeys.v23782,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove888)]⟩,
     ⟨(blockIndex 57), (blockIndex 199), ByShape.mark57, ByShape.mark199, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23538,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23789,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 57), (blockIndex 201), ByShape.mark57, ByShape.mark201, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23544,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23801,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 57), (blockIndex 202), ByShape.mark57, ByShape.mark202, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23542,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 57), (blockIndex 204), ByShape.mark57, ByShape.mark204, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 57), (blockIndex 205), ByShape.mark57, ByShape.mark205, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23559,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove418),
       (EN.Certificate.SharedKeys.v23816,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove892)]⟩,
     ⟨(blockIndex 57), (blockIndex 206), ByShape.mark57, ByShape.mark206, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23565,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23823,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 57), (blockIndex 208), ByShape.mark57, ByShape.mark208, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23552,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23808,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 57), (blockIndex 209), ByShape.mark57, ByShape.mark209, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23571,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23835,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 57), (blockIndex 210), ByShape.mark57, ByShape.mark210, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23831,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 57), (blockIndex 212), ByShape.mark57, ByShape.mark212, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23962,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 57), (blockIndex 213), ByShape.mark57, ByShape.mark213, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23969,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 57), (blockIndex 214), ByShape.mark57, ByShape.mark214, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23976,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4288
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4320


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 216), ByShape.mark57, ByShape.mark216, ByShape.template232, [
      (EN.Certificate.SharedKeys.v23723,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
      (EN.Certificate.SharedKeys.v23980,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 57), (blockIndex 217), ByShape.mark57, ByShape.mark217, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23963,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove896)]⟩,
     ⟨(blockIndex 57), (blockIndex 218), ByShape.mark57, ByShape.mark218, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23720,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23977,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove896)]⟩,
     ⟨(blockIndex 57), (blockIndex 220), ByShape.mark57, ByShape.mark220, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v23995,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 57), (blockIndex 221), ByShape.mark57, ByShape.mark221, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23750,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v24002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 57), (blockIndex 222), ByShape.mark57, ByShape.mark222, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v24009,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 57), (blockIndex 224), ByShape.mark57, ByShape.mark224, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23735,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v23987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 57), (blockIndex 225), ByShape.mark57, ByShape.mark225, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23771,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v24013,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 57), (blockIndex 226), ByShape.mark57, ByShape.mark226, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v23996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 57), (blockIndex 227), ByShape.mark57, ByShape.mark227, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23768,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v24010,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove900)]⟩,
     ⟨(blockIndex 57), (blockIndex 229), ByShape.mark57, ByShape.mark229, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v23971,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 57), (blockIndex 230), ByShape.mark57, ByShape.mark230, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23696,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v23964,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 57), (blockIndex 231), ByShape.mark57, ByShape.mark231, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v23978,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 57), (blockIndex 233), ByShape.mark57, ByShape.mark233, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23724,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v23981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove936)]⟩,
     ⟨(blockIndex 57), (blockIndex 234), ByShape.mark57, ByShape.mark234, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23716,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v23964,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove936)]⟩,
     ⟨(blockIndex 57), (blockIndex 235), ByShape.mark57, ByShape.mark235, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23721,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v23978,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove936)]⟩,
     ⟨(blockIndex 57), (blockIndex 237), ByShape.mark57, ByShape.mark237, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove445),
       (EN.Certificate.SharedKeys.v24004,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 57), (blockIndex 238), ByShape.mark57, ByShape.mark238, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23744,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove445),
       (EN.Certificate.SharedKeys.v23997,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 57), (blockIndex 239), ByShape.mark57, ByShape.mark239, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove445),
       (EN.Certificate.SharedKeys.v24011,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 57), (blockIndex 241), ByShape.mark57, ByShape.mark241, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23736,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove445),
       (EN.Certificate.SharedKeys.v23988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 57), (blockIndex 242), ByShape.mark57, ByShape.mark242, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23772,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove445),
       (EN.Certificate.SharedKeys.v24014,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 57), (blockIndex 243), ByShape.mark57, ByShape.mark243, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove445),
       (EN.Certificate.SharedKeys.v23997,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 57), (blockIndex 244), ByShape.mark57, ByShape.mark244, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove445),
       (EN.Certificate.SharedKeys.v24011,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 57), (blockIndex 246), ByShape.mark57, ByShape.mark246, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23920,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24043,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 57), (blockIndex 247), ByShape.mark57, ByShape.mark247, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23921,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove448),
       (EN.Certificate.SharedKeys.v24044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 57), (blockIndex 248), ByShape.mark57, ByShape.mark248, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23927,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24048,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 57), (blockIndex 250), ByShape.mark57, ByShape.mark250, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23929,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24050,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 57), (blockIndex 251), ByShape.mark57, ByShape.mark251, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23920,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove449),
       (EN.Certificate.SharedKeys.v24024,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 57), (blockIndex 252), ByShape.mark57, ByShape.mark252, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23921,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove450),
       (EN.Certificate.SharedKeys.v24025,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 57), (blockIndex 253), ByShape.mark57, ByShape.mark253, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23927,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove449),
       (EN.Certificate.SharedKeys.v24038,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 57), (blockIndex 255), ByShape.mark57, ByShape.mark255, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23944,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24088,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 57), (blockIndex 256), ByShape.mark57, ByShape.mark256, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23945,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove454),
       (EN.Certificate.SharedKeys.v24089,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove955)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4320
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4352


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 257), ByShape.mark57, ByShape.mark257, ByShape.template237, [
      (EN.Certificate.SharedKeys.v23951,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
      (EN.Certificate.SharedKeys.v24093,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 57), (blockIndex 259), ByShape.mark57, ByShape.mark259, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23936,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24060,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 57), (blockIndex 260), ByShape.mark57, ByShape.mark260, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23953,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24095,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 57), (blockIndex 261), ByShape.mark57, ByShape.mark261, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23944,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove455),
       (EN.Certificate.SharedKeys.v24069,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 57), (blockIndex 262), ByShape.mark57, ByShape.mark262, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23945,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove456),
       (EN.Certificate.SharedKeys.v24070,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove955)]⟩,
     ⟨(blockIndex 57), (blockIndex 263), ByShape.mark57, ByShape.mark263, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23951,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove455),
       (EN.Certificate.SharedKeys.v24083,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 59), (blockIndex 59), ByShape.mark59, ByShape.mark59, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17895,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v21610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove649)]⟩,
     ⟨(blockIndex 59), (blockIndex 60), ByShape.mark59, ByShape.mark60, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17896,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v21611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove649)]⟩,
     ⟨(blockIndex 59), (blockIndex 61), ByShape.mark59, ByShape.mark61, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17898,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v21612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove649)]⟩,
     ⟨(blockIndex 59), (blockIndex 63), ByShape.mark59, ByShape.mark63, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17897,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v21611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 59), (blockIndex 64), ByShape.mark59, ByShape.mark64, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17899,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v21613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove649)]⟩,
     ⟨(blockIndex 59), (blockIndex 65), ByShape.mark59, ByShape.mark65, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17900,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v21613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 59), (blockIndex 66), ByShape.mark59, ByShape.mark66, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17901,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v21614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove650)]⟩,
     ⟨(blockIndex 59), (blockIndex 67), ByShape.mark59, ByShape.mark67, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 59), (blockIndex 68), ByShape.mark59, ByShape.mark68, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21672,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v22404,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 59), (blockIndex 69), ByShape.mark59, ByShape.mark69, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 59), (blockIndex 70), ByShape.mark59, ByShape.mark70, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21673,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v22405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 59), (blockIndex 71), ByShape.mark59, ByShape.mark71, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04654,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 59), (blockIndex 72), ByShape.mark59, ByShape.mark72, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21668,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v22406,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 59), (blockIndex 73), ByShape.mark59, ByShape.mark73, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 59), (blockIndex 74), ByShape.mark59, ByShape.mark74, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21674,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v22407,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 59), (blockIndex 75), ByShape.mark59, ByShape.mark75, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04659,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 59), (blockIndex 76), ByShape.mark59, ByShape.mark76, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21676,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v22412,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 59), (blockIndex 77), ByShape.mark59, ByShape.mark77, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21675,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v22409,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 59), (blockIndex 78), ByShape.mark59, ByShape.mark78, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21739,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v22452,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 59), (blockIndex 79), ByShape.mark59, ByShape.mark79, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21740,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v22453,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 59), (blockIndex 80), ByShape.mark59, ByShape.mark80, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21734,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v22454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 59), (blockIndex 81), ByShape.mark59, ByShape.mark81, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21741,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v22455,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 59), (blockIndex 82), ByShape.mark59, ByShape.mark82, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21734,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v22437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 59), (blockIndex 83), ByShape.mark59, ByShape.mark83, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v22460,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 59), (blockIndex 84), ByShape.mark59, ByShape.mark84, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v22457,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 59), (blockIndex 85), ByShape.mark59, ByShape.mark85, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22396,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23076,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4352
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4384


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 86), ByShape.mark59, ByShape.mark86, ByShape.template249, [
      (EN.Certificate.SharedKeys.v22397,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
      (EN.Certificate.SharedKeys.v23078,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 59), (blockIndex 87), ByShape.mark59, ByShape.mark87, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22398,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23079,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 59), (blockIndex 88), ByShape.mark59, ByShape.mark88, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22399,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 59), (blockIndex 89), ByShape.mark59, ByShape.mark89, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22402,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23085,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 59), (blockIndex 90), ByShape.mark59, ByShape.mark90, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22400,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23081,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 59), (blockIndex 91), ByShape.mark59, ByShape.mark91, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22401,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23083,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 59), (blockIndex 92), ByShape.mark59, ByShape.mark92, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22444,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23127,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 59), (blockIndex 93), ByShape.mark59, ByShape.mark93, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22445,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23129,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 59), (blockIndex 94), ByShape.mark59, ByShape.mark94, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22446,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23130,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 59), (blockIndex 95), ByShape.mark59, ByShape.mark95, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23131,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 59), (blockIndex 96), ByShape.mark59, ByShape.mark96, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22436,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23119,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 59), (blockIndex 97), ByShape.mark59, ByShape.mark97, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22450,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23136,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 59), (blockIndex 98), ByShape.mark59, ByShape.mark98, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22448,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23132,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 59), (blockIndex 99), ByShape.mark59, ByShape.mark99, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22449,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23134,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 59), (blockIndex 100), ByShape.mark59, ByShape.mark100, ByShape.template251, [
       (EN.Certificate.SharedKeys.v22404,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v23087,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 59), (blockIndex 101), ByShape.mark59, ByShape.mark101, ByShape.template251, [
       (EN.Certificate.SharedKeys.v22397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v23078,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 59), (blockIndex 102), ByShape.mark59, ByShape.mark102, ByShape.template251, [
       (EN.Certificate.SharedKeys.v22406,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v23088,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 59), (blockIndex 103), ByShape.mark59, ByShape.mark103, ByShape.template251, [
       (EN.Certificate.SharedKeys.v22407,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v23089,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 59), (blockIndex 104), ByShape.mark59, ByShape.mark104, ByShape.template251, [
       (EN.Certificate.SharedKeys.v22410,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v23093,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 59), (blockIndex 105), ByShape.mark59, ByShape.mark105, ByShape.template251, [
       (EN.Certificate.SharedKeys.v22408,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v23090,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 59), (blockIndex 106), ByShape.mark59, ByShape.mark106, ByShape.template251, [
       (EN.Certificate.SharedKeys.v22409,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v23091,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 59), (blockIndex 107), ByShape.mark59, ByShape.mark107, ByShape.template252, [
       (EN.Certificate.SharedKeys.v22452,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v23138,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 59), (blockIndex 108), ByShape.mark59, ByShape.mark108, ByShape.template252, [
       (EN.Certificate.SharedKeys.v22445,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v23129,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 59), (blockIndex 109), ByShape.mark59, ByShape.mark109, ByShape.template252, [
       (EN.Certificate.SharedKeys.v22454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v23139,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 59), (blockIndex 110), ByShape.mark59, ByShape.mark110, ByShape.template252, [
       (EN.Certificate.SharedKeys.v22455,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v23140,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 59), (blockIndex 111), ByShape.mark59, ByShape.mark111, ByShape.template252, [
       (EN.Certificate.SharedKeys.v22437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v23120,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 59), (blockIndex 112), ByShape.mark59, ByShape.mark112, ByShape.template252, [
       (EN.Certificate.SharedKeys.v22458,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v23144,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 59), (blockIndex 113), ByShape.mark59, ByShape.mark113, ByShape.template252, [
       (EN.Certificate.SharedKeys.v22456,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v23141,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 59), (blockIndex 114), ByShape.mark59, ByShape.mark114, ByShape.template252, [
       (EN.Certificate.SharedKeys.v22457,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v23142,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 59), (blockIndex 115), ByShape.mark59, ByShape.mark115, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23076,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23421,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 59), (blockIndex 116), ByShape.mark59, ByShape.mark116, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23077,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23422,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 59), (blockIndex 117), ByShape.mark59, ByShape.mark117, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23079,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23423,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4384
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4416


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 118), ByShape.mark59, ByShape.mark118, ByShape.template253, [
      (EN.Certificate.SharedKeys.v23080,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
      (EN.Certificate.SharedKeys.v23424,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 59), (blockIndex 119), ByShape.mark59, ByShape.mark119, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23084,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23428,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 59), (blockIndex 120), ByShape.mark59, ByShape.mark120, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23081,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23425,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 59), (blockIndex 121), ByShape.mark59, ByShape.mark121, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23082,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23426,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 59), (blockIndex 122), ByShape.mark59, ByShape.mark122, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23083,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23427,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 59), (blockIndex 123), ByShape.mark59, ByShape.mark123, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23127,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23455,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 59), (blockIndex 124), ByShape.mark59, ByShape.mark124, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23128,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23456,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 59), (blockIndex 125), ByShape.mark59, ByShape.mark125, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23130,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23457,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 59), (blockIndex 126), ByShape.mark59, ByShape.mark126, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23131,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23458,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 59), (blockIndex 127), ByShape.mark59, ByShape.mark127, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23119,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23449,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 59), (blockIndex 128), ByShape.mark59, ByShape.mark128, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23135,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23462,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 59), (blockIndex 129), ByShape.mark59, ByShape.mark129, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23132,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 59), (blockIndex 130), ByShape.mark59, ByShape.mark130, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23133,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23460,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 59), (blockIndex 131), ByShape.mark59, ByShape.mark131, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23134,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23461,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 59), (blockIndex 197), ByShape.mark59, ByShape.mark197, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23574,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v23844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 59), (blockIndex 198), ByShape.mark59, ByShape.mark198, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v23845,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 59), (blockIndex 199), ByShape.mark59, ByShape.mark199, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v23846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 59), (blockIndex 201), ByShape.mark59, ByShape.mark201, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v23851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 59), (blockIndex 202), ByShape.mark59, ByShape.mark202, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v23848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 59), (blockIndex 204), ByShape.mark59, ByShape.mark204, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23886,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 59), (blockIndex 205), ByShape.mark59, ByShape.mark205, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23596,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23887,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 59), (blockIndex 206), ByShape.mark59, ByShape.mark206, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23888,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 59), (blockIndex 208), ByShape.mark59, ByShape.mark208, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23591,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23873,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 59), (blockIndex 209), ByShape.mark59, ByShape.mark209, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23599,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23893,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 59), (blockIndex 210), ByShape.mark59, ByShape.mark210, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23890,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 59), (blockIndex 212), ByShape.mark59, ByShape.mark212, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23837,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24016,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 59), (blockIndex 213), ByShape.mark59, ByShape.mark213, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24018,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 59), (blockIndex 214), ByShape.mark59, ByShape.mark214, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23839,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 59), (blockIndex 216), ByShape.mark59, ByShape.mark216, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24024,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 59), (blockIndex 217), ByShape.mark59, ByShape.mark217, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23840,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24020,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 59), (blockIndex 218), ByShape.mark59, ByShape.mark218, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23841,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24022,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 59), (blockIndex 220), ByShape.mark59, ByShape.mark220, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24061,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4416
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4448


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 221), ByShape.mark59, ByShape.mark221, ByShape.template258, [
      (EN.Certificate.SharedKeys.v23880,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
      (EN.Certificate.SharedKeys.v24063,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 59), (blockIndex 222), ByShape.mark59, ByShape.mark222, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24064,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 59), (blockIndex 224), ByShape.mark59, ByShape.mark224, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23872,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 59), (blockIndex 225), ByShape.mark59, ByShape.mark225, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24069,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 59), (blockIndex 226), ByShape.mark59, ByShape.mark226, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23882,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24065,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 59), (blockIndex 227), ByShape.mark59, ByShape.mark227, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23883,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24067,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 59), (blockIndex 229), ByShape.mark59, ByShape.mark229, ByShape.template259, [
       (EN.Certificate.SharedKeys.v23844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove444),
       (EN.Certificate.SharedKeys.v24026,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 59), (blockIndex 230), ByShape.mark59, ByShape.mark230, ByShape.template259, [
       (EN.Certificate.SharedKeys.v23838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove444),
       (EN.Certificate.SharedKeys.v24018,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 59), (blockIndex 231), ByShape.mark59, ByShape.mark231, ByShape.template259, [
       (EN.Certificate.SharedKeys.v23846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove444),
       (EN.Certificate.SharedKeys.v24027,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 59), (blockIndex 233), ByShape.mark59, ByShape.mark233, ByShape.template259, [
       (EN.Certificate.SharedKeys.v23849,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove444),
       (EN.Certificate.SharedKeys.v24031,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 59), (blockIndex 234), ByShape.mark59, ByShape.mark234, ByShape.template259, [
       (EN.Certificate.SharedKeys.v23847,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove444),
       (EN.Certificate.SharedKeys.v24028,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 59), (blockIndex 235), ByShape.mark59, ByShape.mark235, ByShape.template259, [
       (EN.Certificate.SharedKeys.v23848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove444),
       (EN.Certificate.SharedKeys.v24029,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 59), (blockIndex 237), ByShape.mark59, ByShape.mark237, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23886,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove446),
       (EN.Certificate.SharedKeys.v24071,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 59), (blockIndex 238), ByShape.mark59, ByShape.mark238, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23880,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove446),
       (EN.Certificate.SharedKeys.v24063,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 59), (blockIndex 239), ByShape.mark59, ByShape.mark239, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23888,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove446),
       (EN.Certificate.SharedKeys.v24072,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 59), (blockIndex 241), ByShape.mark59, ByShape.mark241, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23873,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove446),
       (EN.Certificate.SharedKeys.v24055,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 59), (blockIndex 242), ByShape.mark59, ByShape.mark242, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23891,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove446),
       (EN.Certificate.SharedKeys.v24076,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 59), (blockIndex 243), ByShape.mark59, ByShape.mark243, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23889,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove446),
       (EN.Certificate.SharedKeys.v24073,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 59), (blockIndex 244), ByShape.mark59, ByShape.mark244, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23890,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove446),
       (EN.Certificate.SharedKeys.v24074,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 59), (blockIndex 246), ByShape.mark59, ByShape.mark246, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24016,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24098,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 59), (blockIndex 247), ByShape.mark59, ByShape.mark247, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24017,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24099,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 59), (blockIndex 248), ByShape.mark59, ByShape.mark248, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24100,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 59), (blockIndex 250), ByShape.mark59, ByShape.mark250, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24023,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 59), (blockIndex 251), ByShape.mark59, ByShape.mark251, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24020,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24101,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 59), (blockIndex 252), ByShape.mark59, ByShape.mark252, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24021,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24102,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 59), (blockIndex 253), ByShape.mark59, ByShape.mark253, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24022,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24103,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 59), (blockIndex 255), ByShape.mark59, ByShape.mark255, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24061,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24117,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 59), (blockIndex 256), ByShape.mark59, ByShape.mark256, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24062,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24118,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 59), (blockIndex 257), ByShape.mark59, ByShape.mark257, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24064,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24119,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 59), (blockIndex 259), ByShape.mark59, ByShape.mark259, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24114,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 59), (blockIndex 260), ByShape.mark59, ByShape.mark260, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24068,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24123,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 59), (blockIndex 261), ByShape.mark59, ByShape.mark261, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24065,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24120,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4448
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4480


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 262), ByShape.mark59, ByShape.mark262, ByShape.template262, [
      (EN.Certificate.SharedKeys.v24066,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
      (EN.Certificate.SharedKeys.v24121,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 59), (blockIndex 263), ByShape.mark59, ByShape.mark263, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24067,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24122,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 61), (blockIndex 61), ByShape.mark61, ByShape.mark61, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17908,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v21615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove649)]⟩,
     ⟨(blockIndex 61), (blockIndex 62), ByShape.mark61, ByShape.mark62, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17909,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v21616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove649)]⟩,
     ⟨(blockIndex 61), (blockIndex 63), ByShape.mark61, ByShape.mark63, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17904,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v21612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 61), (blockIndex 64), ByShape.mark61, ByShape.mark64, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17910,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v21617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove649)]⟩,
     ⟨(blockIndex 61), (blockIndex 65), ByShape.mark61, ByShape.mark65, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v21617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove652)]⟩,
     ⟨(blockIndex 61), (blockIndex 67), ByShape.mark61, ByShape.mark67, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04654,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 61), (blockIndex 68), ByShape.mark61, ByShape.mark68, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21668,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v22406,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 61), (blockIndex 71), ByShape.mark61, ByShape.mark71, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04671,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 61), (blockIndex 72), ByShape.mark61, ByShape.mark72, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21667,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v22413,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 61), (blockIndex 73), ByShape.mark61, ByShape.mark73, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04675,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 61), (blockIndex 74), ByShape.mark61, ByShape.mark74, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21669,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v22414,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 61), (blockIndex 75), ByShape.mark61, ByShape.mark75, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04680,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 61), (blockIndex 76), ByShape.mark61, ByShape.mark76, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21671,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v22418,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 61), (blockIndex 77), ByShape.mark61, ByShape.mark77, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21670,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v22416,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 61), (blockIndex 78), ByShape.mark61, ByShape.mark78, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21734,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v22454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 61), (blockIndex 80), ByShape.mark61, ByShape.mark80, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21733,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v22461,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 61), (blockIndex 81), ByShape.mark61, ByShape.mark81, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21736,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v22462,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 61), (blockIndex 82), ByShape.mark61, ByShape.mark82, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21735,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v22438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 61), (blockIndex 83), ByShape.mark61, ByShape.mark83, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v22466,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 61), (blockIndex 84), ByShape.mark61, ByShape.mark84, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21737,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v22464,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 61), (blockIndex 85), ByShape.mark61, ByShape.mark85, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22398,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23079,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 61), (blockIndex 86), ByShape.mark61, ByShape.mark86, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22406,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23088,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 61), (blockIndex 87), ByShape.mark61, ByShape.mark87, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22413,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23094,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 61), (blockIndex 88), ByShape.mark61, ByShape.mark88, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22414,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23095,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 61), (blockIndex 89), ByShape.mark61, ByShape.mark89, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22417,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23099,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 61), (blockIndex 90), ByShape.mark61, ByShape.mark90, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22415,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23096,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 61), (blockIndex 91), ByShape.mark61, ByShape.mark91, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22416,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23097,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 61), (blockIndex 92), ByShape.mark61, ByShape.mark92, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22446,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23130,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 61), (blockIndex 93), ByShape.mark61, ByShape.mark93, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23139,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 61), (blockIndex 94), ByShape.mark61, ByShape.mark94, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22461,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23145,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4480
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4512


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 95), ByShape.mark61, ByShape.mark95, ByShape.template250, [
      (EN.Certificate.SharedKeys.v22462,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
      (EN.Certificate.SharedKeys.v23146,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 61), (blockIndex 96), ByShape.mark61, ByShape.mark96, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23121,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 61), (blockIndex 97), ByShape.mark61, ByShape.mark97, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22465,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23150,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 61), (blockIndex 98), ByShape.mark61, ByShape.mark98, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22463,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23147,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 61), (blockIndex 99), ByShape.mark61, ByShape.mark99, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22464,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23148,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 61), (blockIndex 115), ByShape.mark61, ByShape.mark115, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23079,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23423,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 61), (blockIndex 117), ByShape.mark61, ByShape.mark117, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23094,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23430,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 61), (blockIndex 118), ByShape.mark61, ByShape.mark118, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23095,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23431,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 61), (blockIndex 119), ByShape.mark61, ByShape.mark119, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23098,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23434,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 61), (blockIndex 120), ByShape.mark61, ByShape.mark120, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23096,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23432,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 61), (blockIndex 122), ByShape.mark61, ByShape.mark122, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23097,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23433,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 61), (blockIndex 123), ByShape.mark61, ByShape.mark123, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23130,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23457,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 61), (blockIndex 125), ByShape.mark61, ByShape.mark125, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23145,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23464,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 61), (blockIndex 126), ByShape.mark61, ByShape.mark126, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23146,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23465,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 61), (blockIndex 127), ByShape.mark61, ByShape.mark127, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23121,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23450,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 61), (blockIndex 128), ByShape.mark61, ByShape.mark128, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23149,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23468,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 61), (blockIndex 129), ByShape.mark61, ByShape.mark129, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23147,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23466,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 61), (blockIndex 131), ByShape.mark61, ByShape.mark131, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23148,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23467,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 61), (blockIndex 132), ByShape.mark61, ByShape.mark132, ByShape.template263, [
       (EN.Certificate.SharedKeys.v04653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 61), (blockIndex 133), ByShape.mark61, ByShape.mark133, ByShape.template264, [
       (EN.Certificate.SharedKeys.v21674,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v22407,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 61), (blockIndex 136), ByShape.mark61, ByShape.mark136, ByShape.template263, [
       (EN.Certificate.SharedKeys.v04670,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 61), (blockIndex 137), ByShape.mark61, ByShape.mark137, ByShape.template264, [
       (EN.Certificate.SharedKeys.v21678,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v22419,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 61), (blockIndex 138), ByShape.mark61, ByShape.mark138, ByShape.template263, [
       (EN.Certificate.SharedKeys.v04675,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 61), (blockIndex 139), ByShape.mark61, ByShape.mark139, ByShape.template264, [
       (EN.Certificate.SharedKeys.v21669,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v22414,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 61), (blockIndex 140), ByShape.mark61, ByShape.mark140, ByShape.template263, [
       (EN.Certificate.SharedKeys.v04679,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 61), (blockIndex 141), ByShape.mark61, ByShape.mark141, ByShape.template264, [
       (EN.Certificate.SharedKeys.v21680,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v22423,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 61), (blockIndex 142), ByShape.mark61, ByShape.mark142, ByShape.template264, [
       (EN.Certificate.SharedKeys.v21679,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v22421,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 61), (blockIndex 143), ByShape.mark61, ByShape.mark143, ByShape.template265, [
       (EN.Certificate.SharedKeys.v21741,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v22455,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 61), (blockIndex 145), ByShape.mark61, ByShape.mark145, ByShape.template265, [
       (EN.Certificate.SharedKeys.v21745,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v22467,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 61), (blockIndex 146), ByShape.mark61, ByShape.mark146, ByShape.template265, [
       (EN.Certificate.SharedKeys.v21736,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v22462,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 61), (blockIndex 147), ByShape.mark61, ByShape.mark147, ByShape.template265, [
       (EN.Certificate.SharedKeys.v21736,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v22439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 61), (blockIndex 148), ByShape.mark61, ByShape.mark148, ByShape.template265, [
       (EN.Certificate.SharedKeys.v21747,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v22471,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove798)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4512
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4544


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 149), ByShape.mark61, ByShape.mark149, ByShape.template265, [
      (EN.Certificate.SharedKeys.v21746,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove309),
      (EN.Certificate.SharedKeys.v22469,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 61), (blockIndex 150), ByShape.mark61, ByShape.mark150, ByShape.template266, [
       (EN.Certificate.SharedKeys.v22399,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v23080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 61), (blockIndex 151), ByShape.mark61, ByShape.mark151, ByShape.template266, [
       (EN.Certificate.SharedKeys.v22407,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v23089,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 61), (blockIndex 152), ByShape.mark61, ByShape.mark152, ByShape.template266, [
       (EN.Certificate.SharedKeys.v22419,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v23100,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 61), (blockIndex 153), ByShape.mark61, ByShape.mark153, ByShape.template266, [
       (EN.Certificate.SharedKeys.v22414,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v23095,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 61), (blockIndex 154), ByShape.mark61, ByShape.mark154, ByShape.template266, [
       (EN.Certificate.SharedKeys.v22422,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v23104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 61), (blockIndex 155), ByShape.mark61, ByShape.mark155, ByShape.template266, [
       (EN.Certificate.SharedKeys.v22420,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v23101,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 61), (blockIndex 156), ByShape.mark61, ByShape.mark156, ByShape.template266, [
       (EN.Certificate.SharedKeys.v22421,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v23102,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 61), (blockIndex 157), ByShape.mark61, ByShape.mark157, ByShape.template267, [
       (EN.Certificate.SharedKeys.v22447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v23131,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 61), (blockIndex 158), ByShape.mark61, ByShape.mark158, ByShape.template267, [
       (EN.Certificate.SharedKeys.v22455,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v23140,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 61), (blockIndex 159), ByShape.mark61, ByShape.mark159, ByShape.template267, [
       (EN.Certificate.SharedKeys.v22467,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v23151,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 61), (blockIndex 160), ByShape.mark61, ByShape.mark160, ByShape.template267, [
       (EN.Certificate.SharedKeys.v22462,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v23146,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 61), (blockIndex 161), ByShape.mark61, ByShape.mark161, ByShape.template267, [
       (EN.Certificate.SharedKeys.v22439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v23122,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 61), (blockIndex 162), ByShape.mark61, ByShape.mark162, ByShape.template267, [
       (EN.Certificate.SharedKeys.v22470,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v23155,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 61), (blockIndex 163), ByShape.mark61, ByShape.mark163, ByShape.template267, [
       (EN.Certificate.SharedKeys.v22468,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v23152,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 61), (blockIndex 164), ByShape.mark61, ByShape.mark164, ByShape.template267, [
       (EN.Certificate.SharedKeys.v22469,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v23153,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 61), (blockIndex 180), ByShape.mark61, ByShape.mark180, ByShape.template268, [
       (EN.Certificate.SharedKeys.v23080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v23424,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 61), (blockIndex 182), ByShape.mark61, ByShape.mark182, ByShape.template268, [
       (EN.Certificate.SharedKeys.v23100,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v23435,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 61), (blockIndex 183), ByShape.mark61, ByShape.mark183, ByShape.template268, [
       (EN.Certificate.SharedKeys.v23095,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v23431,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 61), (blockIndex 184), ByShape.mark61, ByShape.mark184, ByShape.template268, [
       (EN.Certificate.SharedKeys.v23103,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v23438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 61), (blockIndex 185), ByShape.mark61, ByShape.mark185, ByShape.template268, [
       (EN.Certificate.SharedKeys.v23101,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v23436,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 61), (blockIndex 187), ByShape.mark61, ByShape.mark187, ByShape.template268, [
       (EN.Certificate.SharedKeys.v23102,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v23437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove814)]⟩,
     ⟨(blockIndex 61), (blockIndex 188), ByShape.mark61, ByShape.mark188, ByShape.template269, [
       (EN.Certificate.SharedKeys.v23131,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v23458,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove816)]⟩,
     ⟨(blockIndex 61), (blockIndex 190), ByShape.mark61, ByShape.mark190, ByShape.template269, [
       (EN.Certificate.SharedKeys.v23151,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v23469,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove816)]⟩,
     ⟨(blockIndex 61), (blockIndex 191), ByShape.mark61, ByShape.mark191, ByShape.template269, [
       (EN.Certificate.SharedKeys.v23146,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v23465,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove816)]⟩,
     ⟨(blockIndex 61), (blockIndex 192), ByShape.mark61, ByShape.mark192, ByShape.template269, [
       (EN.Certificate.SharedKeys.v23122,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v23451,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove816)]⟩,
     ⟨(blockIndex 61), (blockIndex 193), ByShape.mark61, ByShape.mark193, ByShape.template269, [
       (EN.Certificate.SharedKeys.v23154,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v23472,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove816)]⟩,
     ⟨(blockIndex 61), (blockIndex 194), ByShape.mark61, ByShape.mark194, ByShape.template269, [
       (EN.Certificate.SharedKeys.v23152,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v23470,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove816)]⟩,
     ⟨(blockIndex 61), (blockIndex 196), ByShape.mark61, ByShape.mark196, ByShape.template269, [
       (EN.Certificate.SharedKeys.v23153,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v23471,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove816)]⟩,
     ⟨(blockIndex 61), (blockIndex 197), ByShape.mark61, ByShape.mark197, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v23846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 61), (blockIndex 199), ByShape.mark61, ByShape.mark199, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23580,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v23852,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 61), (blockIndex 200), ByShape.mark61, ByShape.mark200, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v23853,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4544
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4576


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 201), ByShape.mark61, ByShape.mark201, ByShape.template255, [
      (EN.Certificate.SharedKeys.v23584,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove413),
      (EN.Certificate.SharedKeys.v23858,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 61), (blockIndex 202), ByShape.mark61, ByShape.mark202, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v23855,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 61), (blockIndex 203), ByShape.mark61, ByShape.mark203, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v23856,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 61), (blockIndex 204), ByShape.mark61, ByShape.mark204, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23888,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 61), (blockIndex 206), ByShape.mark61, ByShape.mark206, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23894,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 61), (blockIndex 207), ByShape.mark61, ByShape.mark207, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23895,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 61), (blockIndex 208), ByShape.mark61, ByShape.mark208, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23592,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23874,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 61), (blockIndex 209), ByShape.mark61, ByShape.mark209, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23900,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 61), (blockIndex 210), ByShape.mark61, ByShape.mark210, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23897,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 61), (blockIndex 211), ByShape.mark61, ByShape.mark211, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23898,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 61), (blockIndex 212), ByShape.mark61, ByShape.mark212, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23839,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 61), (blockIndex 213), ByShape.mark61, ByShape.mark213, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24027,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 61), (blockIndex 214), ByShape.mark61, ByShape.mark214, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23852,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24032,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 61), (blockIndex 215), ByShape.mark61, ByShape.mark215, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23853,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 61), (blockIndex 216), ByShape.mark61, ByShape.mark216, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24038,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 61), (blockIndex 217), ByShape.mark61, ByShape.mark217, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23854,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 61), (blockIndex 218), ByShape.mark61, ByShape.mark218, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23855,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 61), (blockIndex 219), ByShape.mark61, ByShape.mark219, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23856,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 61), (blockIndex 220), ByShape.mark61, ByShape.mark220, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24064,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 61), (blockIndex 221), ByShape.mark61, ByShape.mark221, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23888,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24072,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 61), (blockIndex 222), ByShape.mark61, ByShape.mark222, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23894,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24077,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 61), (blockIndex 223), ByShape.mark61, ByShape.mark223, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23895,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24078,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 61), (blockIndex 224), ByShape.mark61, ByShape.mark224, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23874,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24056,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 61), (blockIndex 225), ByShape.mark61, ByShape.mark225, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23899,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24083,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 61), (blockIndex 226), ByShape.mark61, ByShape.mark226, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23896,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24079,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 61), (blockIndex 227), ByShape.mark61, ByShape.mark227, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23897,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 61), (blockIndex 228), ByShape.mark61, ByShape.mark228, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23898,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24081,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 61), (blockIndex 246), ByShape.mark61, ByShape.mark246, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24100,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 61), (blockIndex 248), ByShape.mark61, ByShape.mark248, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24032,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24106,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 61), (blockIndex 249), ByShape.mark61, ByShape.mark249, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24107,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 61), (blockIndex 250), ByShape.mark61, ByShape.mark250, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24037,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24110,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 61), (blockIndex 251), ByShape.mark61, ByShape.mark251, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24103,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove950)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4576
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4608


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 253), ByShape.mark61, ByShape.mark253, ByShape.template261, [
      (EN.Certificate.SharedKeys.v24035,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
      (EN.Certificate.SharedKeys.v24108,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 61), (blockIndex 254), ByShape.mark61, ByShape.mark254, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24109,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 61), (blockIndex 255), ByShape.mark61, ByShape.mark255, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24064,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24119,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 61), (blockIndex 257), ByShape.mark61, ByShape.mark257, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24077,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24125,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 61), (blockIndex 258), ByShape.mark61, ByShape.mark258, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24078,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24126,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 61), (blockIndex 259), ByShape.mark61, ByShape.mark259, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24056,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24115,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 61), (blockIndex 260), ByShape.mark61, ByShape.mark260, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24082,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24129,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 61), (blockIndex 261), ByShape.mark61, ByShape.mark261, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24079,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24122,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 61), (blockIndex 263), ByShape.mark61, ByShape.mark263, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24127,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 61), (blockIndex 264), ByShape.mark61, ByShape.mark264, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24081,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24128,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 63), (blockIndex 63), ByShape.mark63, ByShape.mark63, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17903,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v21611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove657)]⟩,
     ⟨(blockIndex 63), (blockIndex 64), ByShape.mark63, ByShape.mark64, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17905,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v21614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove654)]⟩,
     ⟨(blockIndex 63), (blockIndex 65), ByShape.mark63, ByShape.mark65, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v21614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove656)]⟩,
     ⟨(blockIndex 63), (blockIndex 67), ByShape.mark63, ByShape.mark67, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 63), (blockIndex 68), ByShape.mark63, ByShape.mark68, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21673,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v22397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 63), (blockIndex 71), ByShape.mark63, ByShape.mark71, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04654,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 63), (blockIndex 72), ByShape.mark63, ByShape.mark72, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21668,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v22398,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 63), (blockIndex 73), ByShape.mark63, ByShape.mark73, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 63), (blockIndex 74), ByShape.mark63, ByShape.mark74, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21674,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v22399,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 63), (blockIndex 75), ByShape.mark63, ByShape.mark75, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04665,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 63), (blockIndex 76), ByShape.mark63, ByShape.mark76, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21677,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v22403,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 63), (blockIndex 77), ByShape.mark63, ByShape.mark77, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21675,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v22401,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 63), (blockIndex 78), ByShape.mark63, ByShape.mark78, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21740,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v22445,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 63), (blockIndex 80), ByShape.mark63, ByShape.mark80, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21734,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v22446,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 63), (blockIndex 81), ByShape.mark63, ByShape.mark81, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21741,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v22447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 63), (blockIndex 82), ByShape.mark63, ByShape.mark82, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21734,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v22436,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 63), (blockIndex 83), ByShape.mark63, ByShape.mark83, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21744,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v22451,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 63), (blockIndex 84), ByShape.mark63, ByShape.mark84, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v22449,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 63), (blockIndex 85), ByShape.mark63, ByShape.mark85, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v23077,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 63), (blockIndex 86), ByShape.mark63, ByShape.mark86, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23078,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove688)]⟩,
     ⟨(blockIndex 63), (blockIndex 87), ByShape.mark63, ByShape.mark87, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22406,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v23079,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove688)]⟩,
     ⟨(blockIndex 63), (blockIndex 88), ByShape.mark63, ByShape.mark88, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22407,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v23080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove688)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4608
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4640


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 89), ByShape.mark63, ByShape.mark89, ByShape.template249, [
      (EN.Certificate.SharedKeys.v22411,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove204),
      (EN.Certificate.SharedKeys.v23086,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove688)]⟩,
     ⟨(blockIndex 63), (blockIndex 90), ByShape.mark63, ByShape.mark90, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22408,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v23082,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove688)]⟩,
     ⟨(blockIndex 63), (blockIndex 91), ByShape.mark63, ByShape.mark91, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22409,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v23083,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove688)]⟩,
     ⟨(blockIndex 63), (blockIndex 92), ByShape.mark63, ByShape.mark92, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22445,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v23128,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 63), (blockIndex 93), ByShape.mark63, ByShape.mark93, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22453,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23129,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 63), (blockIndex 94), ByShape.mark63, ByShape.mark94, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v23130,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 63), (blockIndex 95), ByShape.mark63, ByShape.mark95, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22455,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v23131,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 63), (blockIndex 96), ByShape.mark63, ByShape.mark96, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v23119,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 63), (blockIndex 97), ByShape.mark63, ByShape.mark97, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v23137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 63), (blockIndex 98), ByShape.mark63, ByShape.mark98, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22456,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v23133,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 63), (blockIndex 99), ByShape.mark63, ByShape.mark99, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22457,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v23134,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 63), (blockIndex 115), ByShape.mark63, ByShape.mark115, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23078,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23422,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 63), (blockIndex 117), ByShape.mark63, ByShape.mark117, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23088,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23423,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 63), (blockIndex 118), ByShape.mark63, ByShape.mark118, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23089,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23424,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 63), (blockIndex 119), ByShape.mark63, ByShape.mark119, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23092,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23429,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 63), (blockIndex 120), ByShape.mark63, ByShape.mark120, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23090,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23426,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 63), (blockIndex 122), ByShape.mark63, ByShape.mark122, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23091,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23427,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 63), (blockIndex 123), ByShape.mark63, ByShape.mark123, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23129,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23456,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 63), (blockIndex 125), ByShape.mark63, ByShape.mark125, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23139,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23457,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 63), (blockIndex 126), ByShape.mark63, ByShape.mark126, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23140,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23458,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 63), (blockIndex 127), ByShape.mark63, ByShape.mark127, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23120,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23449,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 63), (blockIndex 128), ByShape.mark63, ByShape.mark128, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23463,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 63), (blockIndex 129), ByShape.mark63, ByShape.mark129, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23141,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23460,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 63), (blockIndex 131), ByShape.mark63, ByShape.mark131, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23142,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23461,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 63), (blockIndex 197), ByShape.mark63, ByShape.mark197, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v23838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 63), (blockIndex 199), ByShape.mark63, ByShape.mark199, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v23839,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 63), (blockIndex 201), ByShape.mark63, ByShape.mark201, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v23843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 63), (blockIndex 202), ByShape.mark63, ByShape.mark202, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v23841,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 63), (blockIndex 204), ByShape.mark63, ByShape.mark204, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23596,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v23880,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 63), (blockIndex 206), ByShape.mark63, ByShape.mark206, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v23881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 63), (blockIndex 208), ByShape.mark63, ByShape.mark208, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23591,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v23872,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 63), (blockIndex 209), ByShape.mark63, ByShape.mark209, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v23885,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4640
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4672


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 210), ByShape.mark63, ByShape.mark210, ByShape.template256, [
      (EN.Certificate.SharedKeys.v23598,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove422),
      (EN.Certificate.SharedKeys.v23883,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 63), (blockIndex 212), ByShape.mark63, ByShape.mark212, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove425),
       (EN.Certificate.SharedKeys.v24017,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 63), (blockIndex 213), ByShape.mark63, ByShape.mark213, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23845,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24018,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 63), (blockIndex 214), ByShape.mark63, ByShape.mark214, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove425),
       (EN.Certificate.SharedKeys.v24019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 63), (blockIndex 216), ByShape.mark63, ByShape.mark216, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23850,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove425),
       (EN.Certificate.SharedKeys.v24025,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 63), (blockIndex 217), ByShape.mark63, ByShape.mark217, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23847,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove425),
       (EN.Certificate.SharedKeys.v24021,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 63), (blockIndex 218), ByShape.mark63, ByShape.mark218, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove425),
       (EN.Certificate.SharedKeys.v24022,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 63), (blockIndex 220), ByShape.mark63, ByShape.mark220, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23880,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v24062,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 63), (blockIndex 221), ByShape.mark63, ByShape.mark221, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23887,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24063,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 63), (blockIndex 222), ByShape.mark63, ByShape.mark222, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23888,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v24064,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 63), (blockIndex 224), ByShape.mark63, ByShape.mark224, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23873,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v24054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 63), (blockIndex 225), ByShape.mark63, ByShape.mark225, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23892,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v24070,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 63), (blockIndex 226), ByShape.mark63, ByShape.mark226, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23889,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v24066,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 63), (blockIndex 227), ByShape.mark63, ByShape.mark227, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23890,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v24067,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 63), (blockIndex 246), ByShape.mark63, ByShape.mark246, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24018,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24099,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove947)]⟩,
     ⟨(blockIndex 63), (blockIndex 248), ByShape.mark63, ByShape.mark248, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24027,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24100,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 63), (blockIndex 250), ByShape.mark63, ByShape.mark250, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24030,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24105,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 63), (blockIndex 251), ByShape.mark63, ByShape.mark251, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24028,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24102,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 63), (blockIndex 253), ByShape.mark63, ByShape.mark253, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24029,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24103,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 63), (blockIndex 255), ByShape.mark63, ByShape.mark255, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24063,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24118,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 63), (blockIndex 257), ByShape.mark63, ByShape.mark257, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24072,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24119,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 63), (blockIndex 259), ByShape.mark63, ByShape.mark259, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24055,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24114,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 63), (blockIndex 260), ByShape.mark63, ByShape.mark260, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24075,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24124,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 63), (blockIndex 261), ByShape.mark63, ByShape.mark261, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24073,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24121,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 63), (blockIndex 263), ByShape.mark63, ByShape.mark263, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24074,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24122,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 64), (blockIndex 64), ByShape.mark64, ByShape.mark64, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17912,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v21618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove649)]⟩,
     ⟨(blockIndex 64), (blockIndex 65), ByShape.mark64, ByShape.mark65, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17913,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v21619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove650)]⟩,
     ⟨(blockIndex 64), (blockIndex 67), ByShape.mark64, ByShape.mark67, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04659,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 64), (blockIndex 68), ByShape.mark64, ByShape.mark68, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21676,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v22412,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 64), (blockIndex 71), ByShape.mark64, ByShape.mark71, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04680,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 64), (blockIndex 72), ByShape.mark64, ByShape.mark72, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21671,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v22418,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 64), (blockIndex 73), ByShape.mark64, ByShape.mark73, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04679,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove27)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4672
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4704


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 74), ByShape.mark64, ByShape.mark74, ByShape.template247, [
      (EN.Certificate.SharedKeys.v21680,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove188),
      (EN.Certificate.SharedKeys.v22423,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 64), (blockIndex 75), ByShape.mark64, ByShape.mark75, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04685,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 64), (blockIndex 76), ByShape.mark64, ByShape.mark76, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21683,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v22434,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 64), (blockIndex 77), ByShape.mark64, ByShape.mark77, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21682,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v22430,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 64), (blockIndex 78), ByShape.mark64, ByShape.mark78, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v22460,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 64), (blockIndex 80), ByShape.mark64, ByShape.mark80, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v22466,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 64), (blockIndex 81), ByShape.mark64, ByShape.mark81, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21747,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v22471,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 64), (blockIndex 82), ByShape.mark64, ByShape.mark82, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v22443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 64), (blockIndex 83), ByShape.mark64, ByShape.mark83, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21750,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v22482,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 64), (blockIndex 84), ByShape.mark64, ByShape.mark84, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21749,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v22478,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 64), (blockIndex 85), ByShape.mark64, ByShape.mark85, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22402,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23085,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 64), (blockIndex 86), ByShape.mark64, ByShape.mark86, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22410,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23093,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 64), (blockIndex 87), ByShape.mark64, ByShape.mark87, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22417,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23099,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 64), (blockIndex 88), ByShape.mark64, ByShape.mark88, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22422,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 64), (blockIndex 89), ByShape.mark64, ByShape.mark89, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22431,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23116,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 64), (blockIndex 90), ByShape.mark64, ByShape.mark90, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22426,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23109,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 64), (blockIndex 91), ByShape.mark64, ByShape.mark91, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22429,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23113,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 64), (blockIndex 92), ByShape.mark64, ByShape.mark92, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22450,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23136,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 64), (blockIndex 93), ByShape.mark64, ByShape.mark93, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22458,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23144,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 64), (blockIndex 94), ByShape.mark64, ByShape.mark94, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22465,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23150,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 64), (blockIndex 95), ByShape.mark64, ByShape.mark95, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22470,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23155,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 64), (blockIndex 96), ByShape.mark64, ByShape.mark96, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22442,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23126,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 64), (blockIndex 97), ByShape.mark64, ByShape.mark97, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22479,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 64), (blockIndex 98), ByShape.mark64, ByShape.mark98, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22474,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 64), (blockIndex 99), ByShape.mark64, ByShape.mark99, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22477,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23164,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 64), (blockIndex 115), ByShape.mark64, ByShape.mark115, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23084,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23428,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 64), (blockIndex 117), ByShape.mark64, ByShape.mark117, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23098,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23434,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 64), (blockIndex 118), ByShape.mark64, ByShape.mark118, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23103,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 64), (blockIndex 119), ByShape.mark64, ByShape.mark119, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23114,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23446,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 64), (blockIndex 120), ByShape.mark64, ByShape.mark120, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23108,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23442,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 64), (blockIndex 122), ByShape.mark64, ByShape.mark122, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23112,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23445,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 64), (blockIndex 123), ByShape.mark64, ByShape.mark123, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23135,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23462,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4704
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4736


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 125), ByShape.mark64, ByShape.mark125, ByShape.template254, [
      (EN.Certificate.SharedKeys.v23149,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
      (EN.Certificate.SharedKeys.v23468,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 64), (blockIndex 126), ByShape.mark64, ByShape.mark126, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23154,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23472,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 64), (blockIndex 127), ByShape.mark64, ByShape.mark127, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23125,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 64), (blockIndex 128), ByShape.mark64, ByShape.mark128, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23165,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23480,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 64), (blockIndex 129), ByShape.mark64, ByShape.mark129, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23159,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23476,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 64), (blockIndex 131), ByShape.mark64, ByShape.mark131, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23479,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 64), (blockIndex 197), ByShape.mark64, ByShape.mark197, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v23851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 64), (blockIndex 199), ByShape.mark64, ByShape.mark199, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v23858,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 64), (blockIndex 201), ByShape.mark64, ByShape.mark201, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23588,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v23870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 64), (blockIndex 202), ByShape.mark64, ByShape.mark202, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23587,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v23866,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 64), (blockIndex 204), ByShape.mark64, ByShape.mark204, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23599,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23893,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 64), (blockIndex 206), ByShape.mark64, ByShape.mark206, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23900,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 64), (blockIndex 208), ByShape.mark64, ByShape.mark208, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 64), (blockIndex 209), ByShape.mark64, ByShape.mark209, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23912,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 64), (blockIndex 210), ByShape.mark64, ByShape.mark210, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23908,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 64), (blockIndex 212), ByShape.mark64, ByShape.mark212, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24024,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 64), (blockIndex 213), ByShape.mark64, ByShape.mark213, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23849,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24031,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 64), (blockIndex 214), ByShape.mark64, ByShape.mark214, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24038,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 64), (blockIndex 216), ByShape.mark64, ByShape.mark216, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23867,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24051,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 64), (blockIndex 217), ByShape.mark64, ByShape.mark217, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23861,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24043,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 64), (blockIndex 218), ByShape.mark64, ByShape.mark218, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24048,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 64), (blockIndex 220), ByShape.mark64, ByShape.mark220, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24069,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 64), (blockIndex 221), ByShape.mark64, ByShape.mark221, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23891,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24076,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 64), (blockIndex 222), ByShape.mark64, ByShape.mark222, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23899,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24083,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 64), (blockIndex 224), ByShape.mark64, ByShape.mark224, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23877,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24060,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 64), (blockIndex 225), ByShape.mark64, ByShape.mark225, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23909,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24096,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 64), (blockIndex 226), ByShape.mark64, ByShape.mark226, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23903,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24088,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 64), (blockIndex 227), ByShape.mark64, ByShape.mark227, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24093,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 64), (blockIndex 246), ByShape.mark64, ByShape.mark246, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24023,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 64), (blockIndex 248), ByShape.mark64, ByShape.mark248, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24037,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24110,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 64), (blockIndex 250), ByShape.mark64, ByShape.mark250, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24049,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24111,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 64), (blockIndex 251), ByShape.mark64, ByShape.mark251, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24042,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove950)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4736
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4768


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 253), ByShape.mark64, ByShape.mark253, ByShape.template261, [
      (EN.Certificate.SharedKeys.v24047,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
      (EN.Certificate.SharedKeys.v24110,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove950)]⟩,
     ⟨(blockIndex 64), (blockIndex 255), ByShape.mark64, ByShape.mark255, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24068,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24123,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 64), (blockIndex 257), ByShape.mark64, ByShape.mark257, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24082,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24129,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 64), (blockIndex 259), ByShape.mark64, ByShape.mark259, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24059,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24116,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 64), (blockIndex 260), ByShape.mark64, ByShape.mark260, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24094,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24130,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 64), (blockIndex 261), ByShape.mark64, ByShape.mark261, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24087,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24123,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 64), (blockIndex 263), ByShape.mark64, ByShape.mark263, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24092,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24129,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 65), (blockIndex 65), ByShape.mark65, ByShape.mark65, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17915,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v21619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 65), (blockIndex 66), ByShape.mark65, ByShape.mark66, ByShape.template245, [
       (EN.Certificate.SharedKeys.v17917,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v21620,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 65), (blockIndex 67), ByShape.mark65, ByShape.mark67, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04659,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 65), (blockIndex 68), ByShape.mark65, ByShape.mark68, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21676,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v22410,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 65), (blockIndex 69), ByShape.mark65, ByShape.mark69, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04665,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 65), (blockIndex 70), ByShape.mark65, ByShape.mark70, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21677,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v22411,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove681)]⟩,
     ⟨(blockIndex 65), (blockIndex 71), ByShape.mark65, ByShape.mark71, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04680,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 65), (blockIndex 72), ByShape.mark65, ByShape.mark72, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21671,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v22417,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 65), (blockIndex 73), ByShape.mark65, ByShape.mark73, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04679,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 65), (blockIndex 74), ByShape.mark65, ByShape.mark74, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21680,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v22422,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 65), (blockIndex 75), ByShape.mark65, ByShape.mark75, ByShape.template246, [
       (EN.Certificate.SharedKeys.v04690,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 65), (blockIndex 76), ByShape.mark65, ByShape.mark76, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21684,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v22433,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 65), (blockIndex 77), ByShape.mark65, ByShape.mark77, ByShape.template247, [
       (EN.Certificate.SharedKeys.v21682,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove189),
       (EN.Certificate.SharedKeys.v22429,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove680)]⟩,
     ⟨(blockIndex 65), (blockIndex 78), ByShape.mark65, ByShape.mark78, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v22458,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 65), (blockIndex 79), ByShape.mark65, ByShape.mark79, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21744,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v22459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove685)]⟩,
     ⟨(blockIndex 65), (blockIndex 80), ByShape.mark65, ByShape.mark80, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v22465,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 65), (blockIndex 81), ByShape.mark65, ByShape.mark81, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21747,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v22470,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 65), (blockIndex 82), ByShape.mark65, ByShape.mark82, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v22442,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 65), (blockIndex 83), ByShape.mark65, ByShape.mark83, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v22481,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 65), (blockIndex 84), ByShape.mark65, ByShape.mark84, ByShape.template248, [
       (EN.Certificate.SharedKeys.v21749,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v22477,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 65), (blockIndex 85), ByShape.mark65, ByShape.mark85, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22402,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v23084,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 65), (blockIndex 86), ByShape.mark65, ByShape.mark86, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22411,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23092,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 65), (blockIndex 87), ByShape.mark65, ByShape.mark87, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22417,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v23098,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 65), (blockIndex 88), ByShape.mark65, ByShape.mark88, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22422,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v23103,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 65), (blockIndex 89), ByShape.mark65, ByShape.mark89, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22432,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v23115,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4768
end
end
end

/- ENReplay.Batches.ProofsBlock316.B0021 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4800


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 90), ByShape.mark65, ByShape.mark90, ByShape.template249, [
      (EN.Certificate.SharedKeys.v22426,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove204),
      (EN.Certificate.SharedKeys.v23108,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 65), (blockIndex 91), ByShape.mark65, ByShape.mark91, ByShape.template249, [
       (EN.Certificate.SharedKeys.v22429,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v23112,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 65), (blockIndex 92), ByShape.mark65, ByShape.mark92, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22450,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v23135,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 65), (blockIndex 93), ByShape.mark65, ByShape.mark93, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 65), (blockIndex 94), ByShape.mark65, ByShape.mark94, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22465,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v23149,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 65), (blockIndex 95), ByShape.mark65, ByShape.mark95, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22470,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v23154,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 65), (blockIndex 96), ByShape.mark65, ByShape.mark96, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22442,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v23125,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 65), (blockIndex 97), ByShape.mark65, ByShape.mark97, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22480,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v23166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 65), (blockIndex 98), ByShape.mark65, ByShape.mark98, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22474,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v23159,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 65), (blockIndex 99), ByShape.mark65, ByShape.mark99, ByShape.template250, [
       (EN.Certificate.SharedKeys.v22477,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v23163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 65), (blockIndex 100), ByShape.mark65, ByShape.mark100, ByShape.template251, [
       (EN.Certificate.SharedKeys.v22412,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v23093,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 65), (blockIndex 101), ByShape.mark65, ByShape.mark101, ByShape.template251, [
       (EN.Certificate.SharedKeys.v22403,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v23086,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 65), (blockIndex 102), ByShape.mark65, ByShape.mark102, ByShape.template251, [
       (EN.Certificate.SharedKeys.v22418,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v23099,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 65), (blockIndex 103), ByShape.mark65, ByShape.mark103, ByShape.template251, [
       (EN.Certificate.SharedKeys.v22423,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v23104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 65), (blockIndex 104), ByShape.mark65, ByShape.mark104, ByShape.template251, [
       (EN.Certificate.SharedKeys.v22433,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v23117,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 65), (blockIndex 105), ByShape.mark65, ByShape.mark105, ByShape.template251, [
       (EN.Certificate.SharedKeys.v22427,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v23110,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove711)]⟩,
     ⟨(blockIndex 65), (blockIndex 106), ByShape.mark65, ByShape.mark106, ByShape.template251, [
       (EN.Certificate.SharedKeys.v22430,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v23113,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 65), (blockIndex 107), ByShape.mark65, ByShape.mark107, ByShape.template252, [
       (EN.Certificate.SharedKeys.v22460,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v23144,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 65), (blockIndex 108), ByShape.mark65, ByShape.mark108, ByShape.template252, [
       (EN.Certificate.SharedKeys.v22451,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v23137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 65), (blockIndex 109), ByShape.mark65, ByShape.mark109, ByShape.template252, [
       (EN.Certificate.SharedKeys.v22466,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v23150,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 65), (blockIndex 110), ByShape.mark65, ByShape.mark110, ByShape.template252, [
       (EN.Certificate.SharedKeys.v22471,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v23155,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 65), (blockIndex 111), ByShape.mark65, ByShape.mark111, ByShape.template252, [
       (EN.Certificate.SharedKeys.v22443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v23126,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 65), (blockIndex 112), ByShape.mark65, ByShape.mark112, ByShape.template252, [
       (EN.Certificate.SharedKeys.v22481,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v23168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 65), (blockIndex 113), ByShape.mark65, ByShape.mark113, ByShape.template252, [
       (EN.Certificate.SharedKeys.v22475,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v23161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove714)]⟩,
     ⟨(blockIndex 65), (blockIndex 114), ByShape.mark65, ByShape.mark114, ByShape.template252, [
       (EN.Certificate.SharedKeys.v22478,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v23164,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 65), (blockIndex 115), ByShape.mark65, ByShape.mark115, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23085,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23428,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 65), (blockIndex 116), ByShape.mark65, ByShape.mark116, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23086,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v23429,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove720)]⟩,
     ⟨(blockIndex 65), (blockIndex 117), ByShape.mark65, ByShape.mark117, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23099,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23434,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 65), (blockIndex 118), ByShape.mark65, ByShape.mark118, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 65), (blockIndex 119), ByShape.mark65, ByShape.mark119, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23115,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 65), (blockIndex 120), ByShape.mark65, ByShape.mark120, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23109,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v23442,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 65), (blockIndex 121), ByShape.mark65, ByShape.mark121, ByShape.template253, [
       (EN.Certificate.SharedKeys.v23110,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v23443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove720)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4800
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4832


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 122), ByShape.mark65, ByShape.mark122, ByShape.template253, [
      (EN.Certificate.SharedKeys.v23113,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove231),
      (EN.Certificate.SharedKeys.v23445,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 65), (blockIndex 123), ByShape.mark65, ByShape.mark123, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23136,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23462,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 65), (blockIndex 124), ByShape.mark65, ByShape.mark124, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v23463,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 65), (blockIndex 125), ByShape.mark65, ByShape.mark125, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23150,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23468,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 65), (blockIndex 126), ByShape.mark65, ByShape.mark126, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23155,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23472,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 65), (blockIndex 127), ByShape.mark65, ByShape.mark127, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23126,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 65), (blockIndex 128), ByShape.mark65, ByShape.mark128, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23481,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 65), (blockIndex 129), ByShape.mark65, ByShape.mark129, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23476,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 65), (blockIndex 130), ByShape.mark65, ByShape.mark130, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v23477,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 65), (blockIndex 131), ByShape.mark65, ByShape.mark131, ByShape.template254, [
       (EN.Certificate.SharedKeys.v23164,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v23479,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 65), (blockIndex 197), ByShape.mark65, ByShape.mark197, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v23849,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 65), (blockIndex 198), ByShape.mark65, ByShape.mark198, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v23850,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 65), (blockIndex 199), ByShape.mark65, ByShape.mark199, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v23857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 65), (blockIndex 201), ByShape.mark65, ByShape.mark201, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v23869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 65), (blockIndex 202), ByShape.mark65, ByShape.mark202, ByShape.template255, [
       (EN.Certificate.SharedKeys.v23587,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v23865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 65), (blockIndex 204), ByShape.mark65, ByShape.mark204, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23599,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v23891,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 65), (blockIndex 205), ByShape.mark65, ByShape.mark205, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v23892,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove894)]⟩,
     ⟨(blockIndex 65), (blockIndex 206), ByShape.mark65, ByShape.mark206, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v23899,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 65), (blockIndex 208), ByShape.mark65, ByShape.mark208, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v23877,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 65), (blockIndex 209), ByShape.mark65, ByShape.mark209, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove419),
       (EN.Certificate.SharedKeys.v23911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 65), (blockIndex 210), ByShape.mark65, ByShape.mark210, ByShape.template256, [
       (EN.Certificate.SharedKeys.v23608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove420),
       (EN.Certificate.SharedKeys.v23907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 65), (blockIndex 212), ByShape.mark65, ByShape.mark212, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove425),
       (EN.Certificate.SharedKeys.v24023,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 65), (blockIndex 213), ByShape.mark65, ByShape.mark213, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23850,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24030,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 65), (blockIndex 214), ByShape.mark65, ByShape.mark214, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove425),
       (EN.Certificate.SharedKeys.v24037,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 65), (blockIndex 216), ByShape.mark65, ByShape.mark216, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v24050,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 65), (blockIndex 217), ByShape.mark65, ByShape.mark217, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23861,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove425),
       (EN.Certificate.SharedKeys.v24042,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 65), (blockIndex 218), ByShape.mark65, ByShape.mark218, ByShape.template257, [
       (EN.Certificate.SharedKeys.v23865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove425),
       (EN.Certificate.SharedKeys.v24047,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove897)]⟩,
     ⟨(blockIndex 65), (blockIndex 220), ByShape.mark65, ByShape.mark220, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v24068,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 65), (blockIndex 221), ByShape.mark65, ByShape.mark221, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23892,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24075,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 65), (blockIndex 222), ByShape.mark65, ByShape.mark222, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23899,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v24082,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 65), (blockIndex 224), ByShape.mark65, ByShape.mark224, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23877,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v24059,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 65), (blockIndex 225), ByShape.mark65, ByShape.mark225, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23910,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v24095,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4832
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4864


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 226), ByShape.mark65, ByShape.mark226, ByShape.template258, [
      (EN.Certificate.SharedKeys.v23903,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove428),
      (EN.Certificate.SharedKeys.v24087,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 65), (blockIndex 227), ByShape.mark65, ByShape.mark227, ByShape.template258, [
       (EN.Certificate.SharedKeys.v23907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v24092,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 65), (blockIndex 229), ByShape.mark65, ByShape.mark229, ByShape.template259, [
       (EN.Certificate.SharedKeys.v23851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove444),
       (EN.Certificate.SharedKeys.v24031,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 65), (blockIndex 230), ByShape.mark65, ByShape.mark230, ByShape.template259, [
       (EN.Certificate.SharedKeys.v23843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove444),
       (EN.Certificate.SharedKeys.v24025,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 65), (blockIndex 231), ByShape.mark65, ByShape.mark231, ByShape.template259, [
       (EN.Certificate.SharedKeys.v23858,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove444),
       (EN.Certificate.SharedKeys.v24038,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 65), (blockIndex 233), ByShape.mark65, ByShape.mark233, ByShape.template259, [
       (EN.Certificate.SharedKeys.v23869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove444),
       (EN.Certificate.SharedKeys.v24052,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 65), (blockIndex 234), ByShape.mark65, ByShape.mark234, ByShape.template259, [
       (EN.Certificate.SharedKeys.v23862,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove444),
       (EN.Certificate.SharedKeys.v24044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 65), (blockIndex 235), ByShape.mark65, ByShape.mark235, ByShape.template259, [
       (EN.Certificate.SharedKeys.v23866,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove444),
       (EN.Certificate.SharedKeys.v24048,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 65), (blockIndex 237), ByShape.mark65, ByShape.mark237, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23893,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove446),
       (EN.Certificate.SharedKeys.v24076,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove942)]⟩,
     ⟨(blockIndex 65), (blockIndex 238), ByShape.mark65, ByShape.mark238, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23885,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove446),
       (EN.Certificate.SharedKeys.v24070,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 65), (blockIndex 239), ByShape.mark65, ByShape.mark239, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23900,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove446),
       (EN.Certificate.SharedKeys.v24083,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove942)]⟩,
     ⟨(blockIndex 65), (blockIndex 241), ByShape.mark65, ByShape.mark241, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove446),
       (EN.Certificate.SharedKeys.v24060,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove942)]⟩,
     ⟨(blockIndex 65), (blockIndex 242), ByShape.mark65, ByShape.mark242, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove446),
       (EN.Certificate.SharedKeys.v24097,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 65), (blockIndex 243), ByShape.mark65, ByShape.mark243, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23904,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove446),
       (EN.Certificate.SharedKeys.v24089,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove941)]⟩,
     ⟨(blockIndex 65), (blockIndex 244), ByShape.mark65, ByShape.mark244, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23908,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove446),
       (EN.Certificate.SharedKeys.v24093,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove942)]⟩,
     ⟨(blockIndex 65), (blockIndex 246), ByShape.mark65, ByShape.mark246, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24024,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove947)]⟩,
     ⟨(blockIndex 65), (blockIndex 247), ByShape.mark65, ByShape.mark247, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24025,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove452),
       (EN.Certificate.SharedKeys.v24105,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 65), (blockIndex 248), ByShape.mark65, ByShape.mark248, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24038,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24110,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove947)]⟩,
     ⟨(blockIndex 65), (blockIndex 250), ByShape.mark65, ByShape.mark250, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24050,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24112,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove946)]⟩,
     ⟨(blockIndex 65), (blockIndex 251), ByShape.mark65, ByShape.mark251, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24043,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 65), (blockIndex 252), ByShape.mark65, ByShape.mark252, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove452),
       (EN.Certificate.SharedKeys.v24105,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 65), (blockIndex 253), ByShape.mark65, ByShape.mark253, ByShape.template261, [
       (EN.Certificate.SharedKeys.v24048,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove451),
       (EN.Certificate.SharedKeys.v24110,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 65), (blockIndex 255), ByShape.mark65, ByShape.mark255, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24069,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24123,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 65), (blockIndex 256), ByShape.mark65, ByShape.mark256, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24070,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove458),
       (EN.Certificate.SharedKeys.v24124,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 65), (blockIndex 257), ByShape.mark65, ByShape.mark257, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24083,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24129,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 65), (blockIndex 259), ByShape.mark65, ByShape.mark259, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24060,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24116,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 65), (blockIndex 260), ByShape.mark65, ByShape.mark260, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24095,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24131,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 65), (blockIndex 261), ByShape.mark65, ByShape.mark261, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24088,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24123,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 65), (blockIndex 262), ByShape.mark65, ByShape.mark262, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24089,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove458),
       (EN.Certificate.SharedKeys.v24124,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove962)]⟩,
     ⟨(blockIndex 65), (blockIndex 263), ByShape.mark65, ByShape.mark263, ByShape.template262, [
       (EN.Certificate.SharedKeys.v24093,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove457),
       (EN.Certificate.SharedKeys.v24129,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 67), (blockIndex 67), ByShape.mark67, ByShape.mark67, ByShape.template270, [
       (EN.Certificate.SharedKeys.v00878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 67), (blockIndex 68), ByShape.mark67, ByShape.mark68, ByShape.template271, [
       (EN.Certificate.SharedKeys.v04787,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4864
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4896


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 69), ByShape.mark67, ByShape.mark69, ByShape.template270, [
      (EN.Certificate.SharedKeys.v00894,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 67), (blockIndex 70), ByShape.mark67, ByShape.mark70, ByShape.template271, [
       (EN.Certificate.SharedKeys.v04793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 67), (blockIndex 71), ByShape.mark67, ByShape.mark71, ByShape.template270, [
       (EN.Certificate.SharedKeys.v00909,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 67), (blockIndex 72), ByShape.mark67, ByShape.mark72, ByShape.template271, [
       (EN.Certificate.SharedKeys.v04762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 67), (blockIndex 73), ByShape.mark67, ByShape.mark73, ByShape.template270, [
       (EN.Certificate.SharedKeys.v00906,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 67), (blockIndex 74), ByShape.mark67, ByShape.mark74, ByShape.template271, [
       (EN.Certificate.SharedKeys.v04800,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 67), (blockIndex 75), ByShape.mark67, ByShape.mark75, ByShape.template270, [
       (EN.Certificate.SharedKeys.v00927,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 67), (blockIndex 76), ByShape.mark67, ByShape.mark76, ByShape.template271, [
       (EN.Certificate.SharedKeys.v04814,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 67), (blockIndex 77), ByShape.mark67, ByShape.mark77, ByShape.template271, [
       (EN.Certificate.SharedKeys.v04807,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 67), (blockIndex 78), ByShape.mark67, ByShape.mark78, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04855,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 67), (blockIndex 79), ByShape.mark67, ByShape.mark79, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04866,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 67), (blockIndex 80), ByShape.mark67, ByShape.mark80, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04861,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 67), (blockIndex 81), ByShape.mark67, ByShape.mark81, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04871,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 67), (blockIndex 82), ByShape.mark67, ByShape.mark82, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04860,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 67), (blockIndex 83), ByShape.mark67, ByShape.mark83, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04877,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 67), (blockIndex 84), ByShape.mark67, ByShape.mark84, ByShape.template272, [
       (EN.Certificate.SharedKeys.v04883,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 67), (blockIndex 85), ByShape.mark67, ByShape.mark85, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 67), (blockIndex 86), ByShape.mark67, ByShape.mark86, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05507,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 67), (blockIndex 87), ByShape.mark67, ByShape.mark87, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05500,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 67), (blockIndex 88), ByShape.mark67, ByShape.mark88, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05514,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 67), (blockIndex 89), ByShape.mark67, ByShape.mark89, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05528,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 67), (blockIndex 90), ByShape.mark67, ByShape.mark90, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05521,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 67), (blockIndex 91), ByShape.mark67, ByShape.mark91, ByShape.template273, [
       (EN.Certificate.SharedKeys.v05535,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 67), (blockIndex 92), ByShape.mark67, ByShape.mark92, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05689,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 67), (blockIndex 93), ByShape.mark67, ByShape.mark93, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 67), (blockIndex 94), ByShape.mark67, ByShape.mark94, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 67), (blockIndex 95), ByShape.mark67, ByShape.mark95, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 67), (blockIndex 96), ByShape.mark67, ByShape.mark96, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 67), (blockIndex 97), ByShape.mark67, ByShape.mark97, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05729,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 67), (blockIndex 98), ByShape.mark67, ByShape.mark98, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 67), (blockIndex 99), ByShape.mark67, ByShape.mark99, ByShape.template274, [
       (EN.Certificate.SharedKeys.v05736,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 67), (blockIndex 100), ByShape.mark67, ByShape.mark100, ByShape.template275, [
       (EN.Certificate.SharedKeys.v05584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4896
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4928


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 101), ByShape.mark67, ByShape.mark101, ByShape.template275, [
      (EN.Certificate.SharedKeys.v05507,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 67), (blockIndex 102), ByShape.mark67, ByShape.mark102, ByShape.template275, [
       (EN.Certificate.SharedKeys.v05549,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 67), (blockIndex 103), ByShape.mark67, ByShape.mark103, ByShape.template275, [
       (EN.Certificate.SharedKeys.v05591,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 67), (blockIndex 104), ByShape.mark67, ByShape.mark104, ByShape.template275, [
       (EN.Certificate.SharedKeys.v05605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 67), (blockIndex 105), ByShape.mark67, ByShape.mark105, ByShape.template275, [
       (EN.Certificate.SharedKeys.v05598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 67), (blockIndex 106), ByShape.mark67, ByShape.mark106, ByShape.template275, [
       (EN.Certificate.SharedKeys.v05612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 67), (blockIndex 107), ByShape.mark67, ByShape.mark107, ByShape.template276, [
       (EN.Certificate.SharedKeys.v05742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 67), (blockIndex 108), ByShape.mark67, ByShape.mark108, ByShape.template276, [
       (EN.Certificate.SharedKeys.v05708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 67), (blockIndex 109), ByShape.mark67, ByShape.mark109, ByShape.template276, [
       (EN.Certificate.SharedKeys.v05749,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 67), (blockIndex 110), ByShape.mark67, ByShape.mark110, ByShape.template276, [
       (EN.Certificate.SharedKeys.v05754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 67), (blockIndex 111), ByShape.mark67, ByShape.mark111, ByShape.template276, [
       (EN.Certificate.SharedKeys.v05700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 67), (blockIndex 112), ByShape.mark67, ByShape.mark112, ByShape.template276, [
       (EN.Certificate.SharedKeys.v05775,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 67), (blockIndex 113), ByShape.mark67, ByShape.mark113, ByShape.template276, [
       (EN.Certificate.SharedKeys.v05761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 67), (blockIndex 114), ByShape.mark67, ByShape.mark114, ByShape.template276, [
       (EN.Certificate.SharedKeys.v05768,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 67), (blockIndex 115), ByShape.mark67, ByShape.mark115, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 67), (blockIndex 116), ByShape.mark67, ByShape.mark116, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06664,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 67), (blockIndex 117), ByShape.mark67, ByShape.mark117, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06670,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 67), (blockIndex 118), ByShape.mark67, ByShape.mark118, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06677,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 67), (blockIndex 119), ByShape.mark67, ByShape.mark119, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06705,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 67), (blockIndex 120), ByShape.mark67, ByShape.mark120, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06684,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 67), (blockIndex 121), ByShape.mark67, ByShape.mark121, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06691,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 67), (blockIndex 122), ByShape.mark67, ByShape.mark122, ByShape.template277, [
       (EN.Certificate.SharedKeys.v06698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 67), (blockIndex 123), ByShape.mark67, ByShape.mark123, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 67), (blockIndex 124), ByShape.mark67, ByShape.mark124, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06864,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 67), (blockIndex 125), ByShape.mark67, ByShape.mark125, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 67), (blockIndex 126), ByShape.mark67, ByShape.mark126, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06877,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 67), (blockIndex 127), ByShape.mark67, ByShape.mark127, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 67), (blockIndex 128), ByShape.mark67, ByShape.mark128, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06905,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 67), (blockIndex 129), ByShape.mark67, ByShape.mark129, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 67), (blockIndex 130), ByShape.mark67, ByShape.mark130, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06891,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 67), (blockIndex 131), ByShape.mark67, ByShape.mark131, ByShape.template278, [
       (EN.Certificate.SharedKeys.v06898,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 67), (blockIndex 132), ByShape.mark67, ByShape.mark132, ByShape.template279, [
       (EN.Certificate.SharedKeys.v00879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4928
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4960


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 133), ByShape.mark67, ByShape.mark133, ByShape.template280, [
      (EN.Certificate.SharedKeys.v04783,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 67), (blockIndex 134), ByShape.mark67, ByShape.mark134, ByShape.template279, [
       (EN.Certificate.SharedKeys.v00895,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 67), (blockIndex 135), ByShape.mark67, ByShape.mark135, ByShape.template280, [
       (EN.Certificate.SharedKeys.v04790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 67), (blockIndex 136), ByShape.mark67, ByShape.mark136, ByShape.template279, [
       (EN.Certificate.SharedKeys.v00908,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 67), (blockIndex 137), ByShape.mark67, ByShape.mark137, ByShape.template280, [
       (EN.Certificate.SharedKeys.v04796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 67), (blockIndex 138), ByShape.mark67, ByShape.mark138, ByShape.template279, [
       (EN.Certificate.SharedKeys.v00908,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 67), (blockIndex 139), ByShape.mark67, ByShape.mark139, ByShape.template280, [
       (EN.Certificate.SharedKeys.v04758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 67), (blockIndex 140), ByShape.mark67, ByShape.mark140, ByShape.template279, [
       (EN.Certificate.SharedKeys.v00928,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 67), (blockIndex 141), ByShape.mark67, ByShape.mark141, ByShape.template280, [
       (EN.Certificate.SharedKeys.v04810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 67), (blockIndex 142), ByShape.mark67, ByShape.mark142, ByShape.template280, [
       (EN.Certificate.SharedKeys.v04803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 67), (blockIndex 143), ByShape.mark67, ByShape.mark143, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04853,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 67), (blockIndex 144), ByShape.mark67, ByShape.mark144, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04864,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 67), (blockIndex 145), ByShape.mark67, ByShape.mark145, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 67), (blockIndex 146), ByShape.mark67, ByShape.mark146, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04859,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 67), (blockIndex 147), ByShape.mark67, ByShape.mark147, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04859,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 67), (blockIndex 148), ByShape.mark67, ByShape.mark148, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 67), (blockIndex 149), ByShape.mark67, ByShape.mark149, ByShape.template281, [
       (EN.Certificate.SharedKeys.v04881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 67), (blockIndex 150), ByShape.mark67, ByShape.mark150, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05491,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 67), (blockIndex 151), ByShape.mark67, ByShape.mark151, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05505,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 67), (blockIndex 152), ByShape.mark67, ByShape.mark152, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05512,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 67), (blockIndex 153), ByShape.mark67, ByShape.mark153, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 67), (blockIndex 154), ByShape.mark67, ByShape.mark154, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05526,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 67), (blockIndex 155), ByShape.mark67, ByShape.mark155, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05519,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 67), (blockIndex 156), ByShape.mark67, ByShape.mark156, ByShape.template282, [
       (EN.Certificate.SharedKeys.v05533,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 67), (blockIndex 157), ByShape.mark67, ByShape.mark157, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05687,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 67), (blockIndex 158), ByShape.mark67, ByShape.mark158, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05706,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 67), (blockIndex 159), ByShape.mark67, ByShape.mark159, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 67), (blockIndex 160), ByShape.mark67, ByShape.mark160, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 67), (blockIndex 161), ByShape.mark67, ByShape.mark161, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05694,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 67), (blockIndex 162), ByShape.mark67, ByShape.mark162, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05727,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 67), (blockIndex 163), ByShape.mark67, ByShape.mark163, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05720,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 67), (blockIndex 164), ByShape.mark67, ByShape.mark164, ByShape.template283, [
       (EN.Certificate.SharedKeys.v05734,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4960
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4992


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 165), ByShape.mark67, ByShape.mark165, ByShape.template284, [
      (EN.Certificate.SharedKeys.v05582,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 67), (blockIndex 166), ByShape.mark67, ByShape.mark166, ByShape.template284, [
       (EN.Certificate.SharedKeys.v05505,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 67), (blockIndex 167), ByShape.mark67, ByShape.mark167, ByShape.template284, [
       (EN.Certificate.SharedKeys.v05589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 67), (blockIndex 168), ByShape.mark67, ByShape.mark168, ByShape.template284, [
       (EN.Certificate.SharedKeys.v05547,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 67), (blockIndex 169), ByShape.mark67, ByShape.mark169, ByShape.template284, [
       (EN.Certificate.SharedKeys.v05603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 67), (blockIndex 170), ByShape.mark67, ByShape.mark170, ByShape.template284, [
       (EN.Certificate.SharedKeys.v05596,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 67), (blockIndex 171), ByShape.mark67, ByShape.mark171, ByShape.template284, [
       (EN.Certificate.SharedKeys.v05610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 67), (blockIndex 172), ByShape.mark67, ByShape.mark172, ByShape.template285, [
       (EN.Certificate.SharedKeys.v05741,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 67), (blockIndex 173), ByShape.mark67, ByShape.mark173, ByShape.template285, [
       (EN.Certificate.SharedKeys.v05706,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 67), (blockIndex 174), ByShape.mark67, ByShape.mark174, ByShape.template285, [
       (EN.Certificate.SharedKeys.v05753,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 67), (blockIndex 175), ByShape.mark67, ByShape.mark175, ByShape.template285, [
       (EN.Certificate.SharedKeys.v05748,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 67), (blockIndex 176), ByShape.mark67, ByShape.mark176, ByShape.template285, [
       (EN.Certificate.SharedKeys.v05699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 67), (blockIndex 177), ByShape.mark67, ByShape.mark177, ByShape.template285, [
       (EN.Certificate.SharedKeys.v05774,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 67), (blockIndex 178), ByShape.mark67, ByShape.mark178, ByShape.template285, [
       (EN.Certificate.SharedKeys.v05760,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 67), (blockIndex 179), ByShape.mark67, ByShape.mark179, ByShape.template285, [
       (EN.Certificate.SharedKeys.v05767,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 67), (blockIndex 180), ByShape.mark67, ByShape.mark180, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06656,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 67), (blockIndex 181), ByShape.mark67, ByShape.mark181, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 67), (blockIndex 182), ByShape.mark67, ByShape.mark182, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06676,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 67), (blockIndex 183), ByShape.mark67, ByShape.mark183, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06669,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 67), (blockIndex 184), ByShape.mark67, ByShape.mark184, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 67), (blockIndex 185), ByShape.mark67, ByShape.mark185, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06683,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 67), (blockIndex 186), ByShape.mark67, ByShape.mark186, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06690,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 67), (blockIndex 187), ByShape.mark67, ByShape.mark187, ByShape.template286, [
       (EN.Certificate.SharedKeys.v06697,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 67), (blockIndex 188), ByShape.mark67, ByShape.mark188, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06856,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 67), (blockIndex 189), ByShape.mark67, ByShape.mark189, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06863,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 67), (blockIndex 190), ByShape.mark67, ByShape.mark190, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06876,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 67), (blockIndex 191), ByShape.mark67, ByShape.mark191, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 67), (blockIndex 192), ByShape.mark67, ByShape.mark192, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 67), (blockIndex 193), ByShape.mark67, ByShape.mark193, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06904,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 67), (blockIndex 194), ByShape.mark67, ByShape.mark194, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06883,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 67), (blockIndex 195), ByShape.mark67, ByShape.mark195, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06890,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 67), (blockIndex 196), ByShape.mark67, ByShape.mark196, ByShape.template287, [
       (EN.Certificate.SharedKeys.v06897,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4992
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5024


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 197), ByShape.mark67, ByShape.mark197, ByShape.template288, [
      (EN.Certificate.SharedKeys.v07216,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 67), (blockIndex 198), ByShape.mark67, ByShape.mark198, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07222,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 67), (blockIndex 199), ByShape.mark67, ByShape.mark199, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07228,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 67), (blockIndex 200), ByShape.mark67, ByShape.mark200, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07227,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 67), (blockIndex 201), ByShape.mark67, ByShape.mark201, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07241,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 67), (blockIndex 202), ByShape.mark67, ByShape.mark202, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07235,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 67), (blockIndex 203), ByShape.mark67, ByShape.mark203, ByShape.template288, [
       (EN.Certificate.SharedKeys.v07234,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 67), (blockIndex 204), ByShape.mark67, ByShape.mark204, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07326,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 67), (blockIndex 205), ByShape.mark67, ByShape.mark205, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07332,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 67), (blockIndex 206), ByShape.mark67, ByShape.mark206, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07338,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 67), (blockIndex 207), ByShape.mark67, ByShape.mark207, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07337,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 67), (blockIndex 208), ByShape.mark67, ByShape.mark208, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07303,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 67), (blockIndex 209), ByShape.mark67, ByShape.mark209, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07351,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 67), (blockIndex 210), ByShape.mark67, ByShape.mark210, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 67), (blockIndex 211), ByShape.mark67, ByShape.mark211, ByShape.template289, [
       (EN.Certificate.SharedKeys.v07344,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 67), (blockIndex 212), ByShape.mark67, ByShape.mark212, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 67), (blockIndex 213), ByShape.mark67, ByShape.mark213, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07718,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 67), (blockIndex 214), ByShape.mark67, ByShape.mark214, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07725,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 67), (blockIndex 215), ByShape.mark67, ByShape.mark215, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07724,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 67), (blockIndex 216), ByShape.mark67, ByShape.mark216, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07744,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 67), (blockIndex 217), ByShape.mark67, ByShape.mark217, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07731,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 67), (blockIndex 218), ByShape.mark67, ByShape.mark218, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 67), (blockIndex 219), ByShape.mark67, ByShape.mark219, ByShape.template290, [
       (EN.Certificate.SharedKeys.v07737,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 67), (blockIndex 220), ByShape.mark67, ByShape.mark220, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07912,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 67), (blockIndex 221), ByShape.mark67, ByShape.mark221, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07918,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 67), (blockIndex 222), ByShape.mark67, ByShape.mark222, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07925,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 67), (blockIndex 223), ByShape.mark67, ByShape.mark223, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07924,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 67), (blockIndex 224), ByShape.mark67, ByShape.mark224, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07874,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 67), (blockIndex 225), ByShape.mark67, ByShape.mark225, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07944,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 67), (blockIndex 226), ByShape.mark67, ByShape.mark226, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07931,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 67), (blockIndex 227), ByShape.mark67, ByShape.mark227, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07938,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 67), (blockIndex 228), ByShape.mark67, ByShape.mark228, ByShape.template291, [
       (EN.Certificate.SharedKeys.v07937,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove84)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5024
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5056


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 229), ByShape.mark67, ByShape.mark229, ByShape.template292, [
      (EN.Certificate.SharedKeys.v07750,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 67), (blockIndex 230), ByShape.mark67, ByShape.mark230, ByShape.template292, [
       (EN.Certificate.SharedKeys.v07718,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 67), (blockIndex 231), ByShape.mark67, ByShape.mark231, ByShape.template292, [
       (EN.Certificate.SharedKeys.v07757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 67), (blockIndex 232), ByShape.mark67, ByShape.mark232, ByShape.template292, [
       (EN.Certificate.SharedKeys.v07756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 67), (blockIndex 233), ByShape.mark67, ByShape.mark233, ByShape.template292, [
       (EN.Certificate.SharedKeys.v07776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 67), (blockIndex 234), ByShape.mark67, ByShape.mark234, ByShape.template292, [
       (EN.Certificate.SharedKeys.v07763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 67), (blockIndex 235), ByShape.mark67, ByShape.mark235, ByShape.template292, [
       (EN.Certificate.SharedKeys.v07770,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 67), (blockIndex 236), ByShape.mark67, ByShape.mark236, ByShape.template292, [
       (EN.Certificate.SharedKeys.v07769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 67), (blockIndex 237), ByShape.mark67, ByShape.mark237, ByShape.template293, [
       (EN.Certificate.SharedKeys.v07950,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 67), (blockIndex 238), ByShape.mark67, ByShape.mark238, ByShape.template293, [
       (EN.Certificate.SharedKeys.v07918,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 67), (blockIndex 239), ByShape.mark67, ByShape.mark239, ByShape.template293, [
       (EN.Certificate.SharedKeys.v07957,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 67), (blockIndex 240), ByShape.mark67, ByShape.mark240, ByShape.template293, [
       (EN.Certificate.SharedKeys.v07956,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 67), (blockIndex 241), ByShape.mark67, ByShape.mark241, ByShape.template293, [
       (EN.Certificate.SharedKeys.v07880,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 67), (blockIndex 242), ByShape.mark67, ByShape.mark242, ByShape.template293, [
       (EN.Certificate.SharedKeys.v07976,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 67), (blockIndex 243), ByShape.mark67, ByShape.mark243, ByShape.template293, [
       (EN.Certificate.SharedKeys.v07963,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 67), (blockIndex 244), ByShape.mark67, ByShape.mark244, ByShape.template293, [
       (EN.Certificate.SharedKeys.v07970,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 67), (blockIndex 245), ByShape.mark67, ByShape.mark245, ByShape.template293, [
       (EN.Certificate.SharedKeys.v07969,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 67), (blockIndex 246), ByShape.mark67, ByShape.mark246, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08068,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 67), (blockIndex 247), ByShape.mark67, ByShape.mark247, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08074,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 67), (blockIndex 248), ByShape.mark67, ByShape.mark248, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 67), (blockIndex 249), ByShape.mark67, ByShape.mark249, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08079,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 67), (blockIndex 250), ByShape.mark67, ByShape.mark250, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08102,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 67), (blockIndex 251), ByShape.mark67, ByShape.mark251, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08086,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 67), (blockIndex 252), ByShape.mark67, ByShape.mark252, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08091,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 67), (blockIndex 253), ByShape.mark67, ByShape.mark253, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08096,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 67), (blockIndex 254), ByShape.mark67, ByShape.mark254, ByShape.template294, [
       (EN.Certificate.SharedKeys.v08095,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 67), (blockIndex 255), ByShape.mark67, ByShape.mark255, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08158,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 67), (blockIndex 256), ByShape.mark67, ByShape.mark256, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08164,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 67), (blockIndex 257), ByShape.mark67, ByShape.mark257, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08170,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 67), (blockIndex 258), ByShape.mark67, ByShape.mark258, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 67), (blockIndex 259), ByShape.mark67, ByShape.mark259, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08142,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 67), (blockIndex 260), ByShape.mark67, ByShape.mark260, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5056
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5088


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 261), ByShape.mark67, ByShape.mark261, ByShape.template295, [
      (EN.Certificate.SharedKeys.v08176,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 67), (blockIndex 262), ByShape.mark67, ByShape.mark262, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 67), (blockIndex 263), ByShape.mark67, ByShape.mark263, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08186,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 67), (blockIndex 264), ByShape.mark67, ByShape.mark264, ByShape.template295, [
       (EN.Certificate.SharedKeys.v08185,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 68), (blockIndex 68), ByShape.mark68, ByShape.mark68, ByShape.template296, [
       (EN.Certificate.SharedKeys.v16408,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v21685,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 68), (blockIndex 70), ByShape.mark68, ByShape.mark70, ByShape.template296, [
       (EN.Certificate.SharedKeys.v16409,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v21687,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 68), (blockIndex 71), ByShape.mark68, ByShape.mark71, ByShape.template297, [
       (EN.Certificate.SharedKeys.v04762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 68), (blockIndex 72), ByShape.mark68, ByShape.mark72, ByShape.template296, [
       (EN.Certificate.SharedKeys.v16400,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v21686,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 68), (blockIndex 73), ByShape.mark68, ByShape.mark73, ByShape.template297, [
       (EN.Certificate.SharedKeys.v04800,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 68), (blockIndex 74), ByShape.mark68, ByShape.mark74, ByShape.template296, [
       (EN.Certificate.SharedKeys.v16410,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v21688,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 68), (blockIndex 75), ByShape.mark68, ByShape.mark75, ByShape.template297, [
       (EN.Certificate.SharedKeys.v04814,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 68), (blockIndex 76), ByShape.mark68, ByShape.mark76, ByShape.template296, [
       (EN.Certificate.SharedKeys.v16411,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v21689,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 68), (blockIndex 77), ByShape.mark68, ByShape.mark77, ByShape.template296, [
       (EN.Certificate.SharedKeys.v16405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v21690,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 68), (blockIndex 78), ByShape.mark68, ByShape.mark78, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 68), (blockIndex 79), ByShape.mark68, ByShape.mark79, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 68), (blockIndex 80), ByShape.mark68, ByShape.mark80, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16745,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 68), (blockIndex 81), ByShape.mark68, ByShape.mark81, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 68), (blockIndex 82), ByShape.mark68, ByShape.mark82, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16753,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove731)]⟩,
     ⟨(blockIndex 68), (blockIndex 83), ByShape.mark68, ByShape.mark83, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 68), (blockIndex 84), ByShape.mark68, ByShape.mark84, ByShape.template298, [
       (EN.Certificate.SharedKeys.v16755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v21713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove730)]⟩,
     ⟨(blockIndex 68), (blockIndex 85), ByShape.mark68, ByShape.mark85, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18027,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 68), (blockIndex 86), ByShape.mark68, ByShape.mark86, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18028,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22183,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 68), (blockIndex 87), ByShape.mark68, ByShape.mark87, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18020,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 68), (blockIndex 88), ByShape.mark68, ByShape.mark88, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18029,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22184,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 68), (blockIndex 89), ByShape.mark68, ByShape.mark89, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22186,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 68), (blockIndex 90), ByShape.mark68, ByShape.mark90, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18032,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22185,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 68), (blockIndex 91), ByShape.mark68, ByShape.mark91, ByShape.template299, [
       (EN.Certificate.SharedKeys.v18030,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v22187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 68), (blockIndex 92), ByShape.mark68, ByShape.mark92, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18164,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22271,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 68), (blockIndex 93), ByShape.mark68, ByShape.mark93, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22274,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 68), (blockIndex 94), ByShape.mark68, ByShape.mark94, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18156,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22273,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 68), (blockIndex 95), ByShape.mark68, ByShape.mark95, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22275,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 68), (blockIndex 96), ByShape.mark68, ByShape.mark96, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18165,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22272,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5088
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives5120


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 97), ByShape.mark68, ByShape.mark97, ByShape.template300, [
      (EN.Certificate.SharedKeys.v18171,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
      (EN.Certificate.SharedKeys.v22277,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 68), (blockIndex 98), ByShape.mark68, ByShape.mark98, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18170,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22276,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 68), (blockIndex 99), ByShape.mark68, ByShape.mark99, ByShape.template300, [
       (EN.Certificate.SharedKeys.v18168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v22278,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 68), (blockIndex 100), ByShape.mark68, ByShape.mark100, ByShape.template301, [
       (EN.Certificate.SharedKeys.v18034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v22198,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 68), (blockIndex 101), ByShape.mark68, ByShape.mark101, ByShape.template301, [
       (EN.Certificate.SharedKeys.v18028,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v22183,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 68), (blockIndex 102), ByShape.mark68, ByShape.mark102, ByShape.template301, [
       (EN.Certificate.SharedKeys.v18021,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v22191,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 68), (blockIndex 103), ByShape.mark68, ByShape.mark103, ByShape.template301, [
       (EN.Certificate.SharedKeys.v18035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v22199,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 68), (blockIndex 104), ByShape.mark68, ByShape.mark104, ByShape.template301, [
       (EN.Certificate.SharedKeys.v18039,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v22201,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 68), (blockIndex 105), ByShape.mark68, ByShape.mark105, ByShape.template301, [
       (EN.Certificate.SharedKeys.v18038,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v22200,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 68), (blockIndex 106), ByShape.mark68, ByShape.mark106, ByShape.template301, [
       (EN.Certificate.SharedKeys.v18036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v22202,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 68), (blockIndex 107), ByShape.mark68, ByShape.mark107, ByShape.template302, [
       (EN.Certificate.SharedKeys.v18179,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v22298,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 68), (blockIndex 108), ByShape.mark68, ByShape.mark108, ByShape.template302, [
       (EN.Certificate.SharedKeys.v18166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v22274,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 68), (blockIndex 109), ByShape.mark68, ByShape.mark109, ByShape.template302, [
       (EN.Certificate.SharedKeys.v18158,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v22291,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 68), (blockIndex 110), ByShape.mark68, ByShape.mark110, ByShape.template302, [
       (EN.Certificate.SharedKeys.v18180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v22299,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 68), (blockIndex 111), ByShape.mark68, ByShape.mark111, ByShape.template302, [
       (EN.Certificate.SharedKeys.v18173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v22283,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 68), (blockIndex 112), ByShape.mark68, ByShape.mark112, ByShape.template302, [
       (EN.Certificate.SharedKeys.v18184,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v22301,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 68), (blockIndex 113), ByShape.mark68, ByShape.mark113, ByShape.template302, [
       (EN.Certificate.SharedKeys.v18183,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v22300,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 68), (blockIndex 114), ByShape.mark68, ByShape.mark114, ByShape.template302, [
       (EN.Certificate.SharedKeys.v18181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v22302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 68), (blockIndex 115), ByShape.mark68, ByShape.mark115, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21934,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24333,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 68), (blockIndex 116), ByShape.mark68, ByShape.mark116, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21935,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24334,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 68), (blockIndex 117), ByShape.mark68, ByShape.mark117, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21928,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24326,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 68), (blockIndex 118), ByShape.mark68, ByShape.mark118, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21936,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24335,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 68), (blockIndex 119), ByShape.mark68, ByShape.mark119, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21941,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24341,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 68), (blockIndex 120), ByShape.mark68, ByShape.mark120, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21939,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24337,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 68), (blockIndex 121), ByShape.mark68, ByShape.mark121, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21940,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24338,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 68), (blockIndex 122), ByShape.mark68, ByShape.mark122, ByShape.template303, [
       (EN.Certificate.SharedKeys.v21937,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v24336,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 68), (blockIndex 123), ByShape.mark68, ByShape.mark123, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22004,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 68), (blockIndex 124), ByShape.mark68, ByShape.mark124, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22005,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 68), (blockIndex 125), ByShape.mark68, ByShape.mark125, ByShape.template304, [
       (EN.Certificate.SharedKeys.v21991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24374,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 68), (blockIndex 126), ByShape.mark68, ByShape.mark126, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22006,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 68), (blockIndex 127), ByShape.mark68, ByShape.mark127, ByShape.template304, [
       (EN.Certificate.SharedKeys.v21998,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 68), (blockIndex 128), ByShape.mark68, ByShape.mark128, ByShape.template304, [
       (EN.Certificate.SharedKeys.v22011,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v24389,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove762)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives5120
end
end
end
