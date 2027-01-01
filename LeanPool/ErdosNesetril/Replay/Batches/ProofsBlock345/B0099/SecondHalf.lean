/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock345.B0099.FirstHalf

public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block345
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.ActionData
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock345MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock345MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P076
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P077
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P051

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
section
section
section
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives33120


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 311), (blockIndex 313), ByShape.mark311, ByShape.mark313, ByShape.template442,
      [(EN.Certificate.SharedKeys.v43253,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove718),
      (EN.Certificate.SharedKeys.v47020,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1459)]⟩,
     ⟨(blockIndex 314), (blockIndex 315), ByShape.mark314, ByShape.mark315, ByShape.template442,
       [(EN.Certificate.SharedKeys.v43264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove718),
       (EN.Certificate.SharedKeys.v47040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1459)]⟩,
     ⟨(blockIndex 316), (blockIndex 316), ByShape.mark316, ByShape.mark316, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43559,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove719),
       (EN.Certificate.SharedKeys.v47640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 316), (blockIndex 317), ByShape.mark316, ByShape.mark317, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43561,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove719),
       (EN.Certificate.SharedKeys.v47641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 316), (blockIndex 318), ByShape.mark316, ByShape.mark318, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43563,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove719),
       (EN.Certificate.SharedKeys.v47642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 316), (blockIndex 319), ByShape.mark316, ByShape.mark319, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43565,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove719),
       (EN.Certificate.SharedKeys.v47643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 316), (blockIndex 320), ByShape.mark316, ByShape.mark320, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43551,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove719),
       (EN.Certificate.SharedKeys.v47644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 316), (blockIndex 321), ByShape.mark316, ByShape.mark321, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43554,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove719),
       (EN.Certificate.SharedKeys.v47645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 316), (blockIndex 322), ByShape.mark316, ByShape.mark322, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43560,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove720),
       (EN.Certificate.SharedKeys.v47622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1461)]⟩,
     ⟨(blockIndex 316), (blockIndex 323), ByShape.mark316, ByShape.mark323, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43556,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove721),
       (EN.Certificate.SharedKeys.v47646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 316), (blockIndex 324), ByShape.mark316, ByShape.mark324, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43562,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove720),
       (EN.Certificate.SharedKeys.v47623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1462)]⟩,
     ⟨(blockIndex 316), (blockIndex 325), ByShape.mark316, ByShape.mark325, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43564,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove720),
       (EN.Certificate.SharedKeys.v47633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1461)]⟩,
     ⟨(blockIndex 316), (blockIndex 326), ByShape.mark316, ByShape.mark326, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43566,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove720),
       (EN.Certificate.SharedKeys.v47634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1462)]⟩,
     ⟨(blockIndex 316), (blockIndex 327), ByShape.mark316, ByShape.mark327, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 316), (blockIndex 328), ByShape.mark316, ByShape.mark328, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 316), (blockIndex 329), ByShape.mark316, ByShape.mark329, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 316), (blockIndex 330), ByShape.mark316, ByShape.mark330, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47689,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 316), (blockIndex 331), ByShape.mark316, ByShape.mark331, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47660,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 316), (blockIndex 332), ByShape.mark316, ByShape.mark332, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 316), (blockIndex 333), ByShape.mark316, ByShape.mark333, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 316), (blockIndex 334), ByShape.mark316, ByShape.mark334, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 316), (blockIndex 335), ByShape.mark316, ByShape.mark335, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 316), (blockIndex 336), ByShape.mark316, ByShape.mark336, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47671,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1464)]⟩,
     ⟨(blockIndex 316), (blockIndex 337), ByShape.mark316, ByShape.mark337, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 316), (blockIndex 338), ByShape.mark316, ByShape.mark338, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1464)]⟩,
     ⟨(blockIndex 318), (blockIndex 318), ByShape.mark318, ByShape.mark318, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43567,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove719),
       (EN.Certificate.SharedKeys.v47647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 318), (blockIndex 319), ByShape.mark318, ByShape.mark319, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43569,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove719),
       (EN.Certificate.SharedKeys.v47648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 318), (blockIndex 320), ByShape.mark318, ByShape.mark320, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43552,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove719),
       (EN.Certificate.SharedKeys.v47649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 318), (blockIndex 321), ByShape.mark318, ByShape.mark321, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43557,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove719),
       (EN.Certificate.SharedKeys.v47650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 318), (blockIndex 322), ByShape.mark318, ByShape.mark322, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43564,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove722),
       (EN.Certificate.SharedKeys.v47624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1461)]⟩,
     ⟨(blockIndex 318), (blockIndex 323), ByShape.mark318, ByShape.mark323, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43558,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove721),
       (EN.Certificate.SharedKeys.v47651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 318), (blockIndex 324), ByShape.mark318, ByShape.mark324, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43566,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove724),
       (EN.Certificate.SharedKeys.v47625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1462)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives33120
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives33152


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 318), (blockIndex 325), ByShape.mark318, ByShape.mark325, ByShape.template443,
      [(EN.Certificate.SharedKeys.v43568,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove720),
      (EN.Certificate.SharedKeys.v47635,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1461)]⟩,
     ⟨(blockIndex 318), (blockIndex 326), ByShape.mark318, ByShape.mark326, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43570,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove720),
       (EN.Certificate.SharedKeys.v47636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1462)]⟩,
     ⟨(blockIndex 318), (blockIndex 327), ByShape.mark318, ByShape.mark327, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 318), (blockIndex 328), ByShape.mark318, ByShape.mark328, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove728),
       (EN.Certificate.SharedKeys.v47689,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1464)]⟩,
     ⟨(blockIndex 318), (blockIndex 329), ByShape.mark318, ByShape.mark329, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 318), (blockIndex 330), ByShape.mark318, ByShape.mark330, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 318), (blockIndex 331), ByShape.mark318, ByShape.mark331, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 318), (blockIndex 332), ByShape.mark318, ByShape.mark332, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 318), (blockIndex 333), ByShape.mark318, ByShape.mark333, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 318), (blockIndex 334), ByShape.mark318, ByShape.mark334, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove729),
       (EN.Certificate.SharedKeys.v47672,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 318), (blockIndex 335), ByShape.mark318, ByShape.mark335, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 318), (blockIndex 336), ByShape.mark318, ByShape.mark336, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove730),
       (EN.Certificate.SharedKeys.v47673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1464)]⟩,
     ⟨(blockIndex 318), (blockIndex 337), ByShape.mark318, ByShape.mark337, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 318), (blockIndex 338), ByShape.mark318, ByShape.mark338, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47682,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1464)]⟩,
     ⟨(blockIndex 320), (blockIndex 320), ByShape.mark320, ByShape.mark320, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43549,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove719),
       (EN.Certificate.SharedKeys.v47652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 320), (blockIndex 321), ByShape.mark320, ByShape.mark321, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43550,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove719),
       (EN.Certificate.SharedKeys.v47653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 320), (blockIndex 322), ByShape.mark320, ByShape.mark322, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43551,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove722),
       (EN.Certificate.SharedKeys.v47626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1461)]⟩,
     ⟨(blockIndex 320), (blockIndex 325), ByShape.mark320, ByShape.mark325, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43552,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove722),
       (EN.Certificate.SharedKeys.v47637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1461)]⟩,
     ⟨(blockIndex 320), (blockIndex 327), ByShape.mark320, ByShape.mark327, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 320), (blockIndex 329), ByShape.mark320, ByShape.mark329, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 320), (blockIndex 331), ByShape.mark320, ByShape.mark331, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 320), (blockIndex 332), ByShape.mark320, ByShape.mark332, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 320), (blockIndex 333), ByShape.mark320, ByShape.mark333, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 320), (blockIndex 334), ByShape.mark320, ByShape.mark334, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove729),
       (EN.Certificate.SharedKeys.v47674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 320), (blockIndex 337), ByShape.mark320, ByShape.mark337, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove729),
       (EN.Certificate.SharedKeys.v47683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 321), (blockIndex 321), ByShape.mark321, ByShape.mark321, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43553,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove719),
       (EN.Certificate.SharedKeys.v47654,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 321), (blockIndex 322), ByShape.mark321, ByShape.mark322, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43554,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove722),
       (EN.Certificate.SharedKeys.v47627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1461)]⟩,
     ⟨(blockIndex 321), (blockIndex 323), ByShape.mark321, ByShape.mark323, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove719),
       (EN.Certificate.SharedKeys.v47655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 321), (blockIndex 324), ByShape.mark321, ByShape.mark324, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43556,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove722),
       (EN.Certificate.SharedKeys.v47628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1462)]⟩,
     ⟨(blockIndex 321), (blockIndex 325), ByShape.mark321, ByShape.mark325, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43557,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove722),
       (EN.Certificate.SharedKeys.v47638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1461)]⟩,
     ⟨(blockIndex 321), (blockIndex 326), ByShape.mark321, ByShape.mark326, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43558,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove722),
       (EN.Certificate.SharedKeys.v47639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1462)]⟩,
     ⟨(blockIndex 321), (blockIndex 327), ByShape.mark321, ByShape.mark327, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives33152
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives33184


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 321), (blockIndex 328), ByShape.mark321, ByShape.mark328, ByShape.template444,
      [(EN.Certificate.SharedKeys.v47628,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove728),
      (EN.Certificate.SharedKeys.v47696,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1464)]⟩,
     ⟨(blockIndex 321), (blockIndex 329), ByShape.mark321, ByShape.mark329, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 321), (blockIndex 330), ByShape.mark321, ByShape.mark330, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove728),
       (EN.Certificate.SharedKeys.v47703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1464)]⟩,
     ⟨(blockIndex 321), (blockIndex 331), ByShape.mark321, ByShape.mark331, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47665,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 321), (blockIndex 332), ByShape.mark321, ByShape.mark332, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 321), (blockIndex 333), ByShape.mark321, ByShape.mark333, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47654,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 321), (blockIndex 334), ByShape.mark321, ByShape.mark334, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove729),
       (EN.Certificate.SharedKeys.v47675,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 321), (blockIndex 335), ByShape.mark321, ByShape.mark335, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 321), (blockIndex 336), ByShape.mark321, ByShape.mark336, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove730),
       (EN.Certificate.SharedKeys.v47676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1464)]⟩,
     ⟨(blockIndex 321), (blockIndex 337), ByShape.mark321, ByShape.mark337, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove729),
       (EN.Certificate.SharedKeys.v47684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 321), (blockIndex 338), ByShape.mark321, ByShape.mark338, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove730),
       (EN.Certificate.SharedKeys.v47685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1464)]⟩,
     ⟨(blockIndex 322), (blockIndex 322), ByShape.mark322, ByShape.mark322, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43560,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove726),
       (EN.Certificate.SharedKeys.v47618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 322), (blockIndex 323), ByShape.mark322, ByShape.mark323, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43556,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove723),
       (EN.Certificate.SharedKeys.v47628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 322), (blockIndex 324), ByShape.mark322, ByShape.mark324, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43562,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove725),
       (EN.Certificate.SharedKeys.v47619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 322), (blockIndex 325), ByShape.mark322, ByShape.mark325, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43564,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove725),
       (EN.Certificate.SharedKeys.v47620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 322), (blockIndex 326), ByShape.mark322, ByShape.mark326, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43566,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove725),
       (EN.Certificate.SharedKeys.v47621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 322), (blockIndex 327), ByShape.mark322, ByShape.mark327, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47690,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 322), (blockIndex 328), ByShape.mark322, ByShape.mark328, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove728),
       (EN.Certificate.SharedKeys.v47691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1464)]⟩,
     ⟨(blockIndex 322), (blockIndex 329), ByShape.mark322, ByShape.mark329, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1465)]⟩,
     ⟨(blockIndex 322), (blockIndex 330), ByShape.mark322, ByShape.mark330, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove728),
       (EN.Certificate.SharedKeys.v47693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1465)]⟩,
     ⟨(blockIndex 322), (blockIndex 331), ByShape.mark322, ByShape.mark331, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47662,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 322), (blockIndex 332), ByShape.mark322, ByShape.mark332, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1465)]⟩,
     ⟨(blockIndex 322), (blockIndex 333), ByShape.mark322, ByShape.mark333, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1465)]⟩,
     ⟨(blockIndex 322), (blockIndex 334), ByShape.mark322, ByShape.mark334, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove729),
       (EN.Certificate.SharedKeys.v47670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1465)]⟩,
     ⟨(blockIndex 322), (blockIndex 335), ByShape.mark322, ByShape.mark335, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1465)]⟩,
     ⟨(blockIndex 322), (blockIndex 336), ByShape.mark322, ByShape.mark336, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove730),
       (EN.Certificate.SharedKeys.v47671,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1466)]⟩,
     ⟨(blockIndex 322), (blockIndex 337), ByShape.mark322, ByShape.mark337, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove729),
       (EN.Certificate.SharedKeys.v47679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1465)]⟩,
     ⟨(blockIndex 322), (blockIndex 338), ByShape.mark322, ByShape.mark338, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove730),
       (EN.Certificate.SharedKeys.v47680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1466)]⟩,
     ⟨(blockIndex 325), (blockIndex 325), ByShape.mark325, ByShape.mark325, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43568,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove726),
       (EN.Certificate.SharedKeys.v47631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 325), (blockIndex 326), ByShape.mark325, ByShape.mark326, ByShape.template443,
       [(EN.Certificate.SharedKeys.v43570,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove725),
       (EN.Certificate.SharedKeys.v47632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1460)]⟩,
     ⟨(blockIndex 325), (blockIndex 327), ByShape.mark325, ByShape.mark327, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 325), (blockIndex 328), ByShape.mark325, ByShape.mark328, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove728),
       (EN.Certificate.SharedKeys.v47693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1464)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives33184
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives33216


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 325), (blockIndex 329), ByShape.mark325, ByShape.mark329, ByShape.template444,
      [(EN.Certificate.SharedKeys.v47635,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
      (EN.Certificate.SharedKeys.v47699,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 325), (blockIndex 330), ByShape.mark325, ByShape.mark330, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove728),
       (EN.Certificate.SharedKeys.v47700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1464)]⟩,
     ⟨(blockIndex 325), (blockIndex 331), ByShape.mark325, ByShape.mark331, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47663,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1463)]⟩,
     ⟨(blockIndex 325), (blockIndex 332), ByShape.mark325, ByShape.mark332, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1465)]⟩,
     ⟨(blockIndex 325), (blockIndex 333), ByShape.mark325, ByShape.mark333, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1465)]⟩,
     ⟨(blockIndex 325), (blockIndex 334), ByShape.mark325, ByShape.mark334, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove729),
       (EN.Certificate.SharedKeys.v47672,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1465)]⟩,
     ⟨(blockIndex 325), (blockIndex 335), ByShape.mark325, ByShape.mark335, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove727),
       (EN.Certificate.SharedKeys.v47703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1465)]⟩,
     ⟨(blockIndex 325), (blockIndex 336), ByShape.mark325, ByShape.mark336, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove730),
       (EN.Certificate.SharedKeys.v47673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1466)]⟩,
     ⟨(blockIndex 325), (blockIndex 337), ByShape.mark325, ByShape.mark337, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove729),
       (EN.Certificate.SharedKeys.v47681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1465)]⟩,
     ⟨(blockIndex 325), (blockIndex 338), ByShape.mark325, ByShape.mark338, ByShape.template444,
       [(EN.Certificate.SharedKeys.v47636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove730),
       (EN.Certificate.SharedKeys.v47682,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1466)]⟩,
     ⟨(blockIndex 327), (blockIndex 327), ByShape.mark327, ByShape.mark327, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47666,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47716,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 327), (blockIndex 328), ByShape.mark327, ByShape.mark328, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47717,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 327), (blockIndex 329), ByShape.mark327, ByShape.mark329, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 327), (blockIndex 330), ByShape.mark327, ByShape.mark330, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47719,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 327), (blockIndex 331), ByShape.mark327, ByShape.mark331, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove732),
       (EN.Certificate.SharedKeys.v47710,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1468)]⟩,
     ⟨(blockIndex 327), (blockIndex 332), ByShape.mark327, ByShape.mark332, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 327), (blockIndex 333), ByShape.mark327, ByShape.mark333, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47675,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 327), (blockIndex 334), ByShape.mark327, ByShape.mark334, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove732),
       (EN.Certificate.SharedKeys.v47720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1468)]⟩,
     ⟨(blockIndex 327), (blockIndex 335), ByShape.mark327, ByShape.mark335, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 327), (blockIndex 336), ByShape.mark327, ByShape.mark336, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47671,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove732),
       (EN.Certificate.SharedKeys.v47721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1468)]⟩,
     ⟨(blockIndex 327), (blockIndex 337), ByShape.mark327, ByShape.mark337, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47672,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove732),
       (EN.Certificate.SharedKeys.v47722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1468)]⟩,
     ⟨(blockIndex 327), (blockIndex 338), ByShape.mark327, ByShape.mark338, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove732),
       (EN.Certificate.SharedKeys.v47723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1468)]⟩,
     ⟨(blockIndex 329), (blockIndex 329), ByShape.mark329, ByShape.mark329, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47677,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 329), (blockIndex 330), ByShape.mark329, ByShape.mark330, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 329), (blockIndex 331), ByShape.mark329, ByShape.mark331, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47659,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove732),
       (EN.Certificate.SharedKeys.v47711,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1468)]⟩,
     ⟨(blockIndex 329), (blockIndex 332), ByShape.mark329, ByShape.mark332, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 329), (blockIndex 333), ByShape.mark329, ByShape.mark333, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 329), (blockIndex 334), ByShape.mark329, ByShape.mark334, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove732),
       (EN.Certificate.SharedKeys.v47722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1470)]⟩,
     ⟨(blockIndex 329), (blockIndex 335), ByShape.mark329, ByShape.mark335, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 329), (blockIndex 336), ByShape.mark329, ByShape.mark336, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove732),
       (EN.Certificate.SharedKeys.v47723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1471)]⟩,
     ⟨(blockIndex 329), (blockIndex 337), ByShape.mark329, ByShape.mark337, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove732),
       (EN.Certificate.SharedKeys.v47729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1468)]⟩,
     ⟨(blockIndex 329), (blockIndex 338), ByShape.mark329, ByShape.mark338, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47682,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove732),
       (EN.Certificate.SharedKeys.v47730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1468)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives33216
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives33248


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 331), (blockIndex 331), ByShape.mark331, ByShape.mark331, ByShape.template445,
      [(EN.Certificate.SharedKeys.v47657,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
      (EN.Certificate.SharedKeys.v47709,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 331), (blockIndex 332), ByShape.mark331, ByShape.mark332, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47714,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 331), (blockIndex 333), ByShape.mark331, ByShape.mark333, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47665,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 331), (blockIndex 334), ByShape.mark331, ByShape.mark334, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47662,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47712,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 331), (blockIndex 337), ByShape.mark331, ByShape.mark337, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47663,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 332), (blockIndex 332), ByShape.mark332, ByShape.mark332, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 332), (blockIndex 333), ByShape.mark332, ByShape.mark333, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 332), (blockIndex 334), ByShape.mark332, ByShape.mark334, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove732),
       (EN.Certificate.SharedKeys.v47724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1470)]⟩,
     ⟨(blockIndex 332), (blockIndex 337), ByShape.mark332, ByShape.mark337, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove732),
       (EN.Certificate.SharedKeys.v47731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1470)]⟩,
     ⟨(blockIndex 333), (blockIndex 333), ByShape.mark333, ByShape.mark333, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 333), (blockIndex 334), ByShape.mark333, ByShape.mark334, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove732),
       (EN.Certificate.SharedKeys.v47725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1470)]⟩,
     ⟨(blockIndex 333), (blockIndex 335), ByShape.mark333, ByShape.mark335, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1467)]⟩,
     ⟨(blockIndex 333), (blockIndex 336), ByShape.mark333, ByShape.mark336, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove733),
       (EN.Certificate.SharedKeys.v47726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1471)]⟩,
     ⟨(blockIndex 333), (blockIndex 337), ByShape.mark333, ByShape.mark337, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove732),
       (EN.Certificate.SharedKeys.v47732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1470)]⟩,
     ⟨(blockIndex 333), (blockIndex 338), ByShape.mark333, ByShape.mark338, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove733),
       (EN.Certificate.SharedKeys.v47733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1471)]⟩,
     ⟨(blockIndex 334), (blockIndex 334), ByShape.mark334, ByShape.mark334, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47690,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1473)]⟩,
     ⟨(blockIndex 334), (blockIndex 335), ByShape.mark334, ByShape.mark335, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1469)]⟩,
     ⟨(blockIndex 334), (blockIndex 336), ByShape.mark334, ByShape.mark336, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1474)]⟩,
     ⟨(blockIndex 334), (blockIndex 337), ByShape.mark334, ByShape.mark337, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1472)]⟩,
     ⟨(blockIndex 334), (blockIndex 338), ByShape.mark334, ByShape.mark338, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1472)]⟩,
     ⟨(blockIndex 337), (blockIndex 337), ByShape.mark337, ByShape.mark337, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47699,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1473)]⟩,
     ⟨(blockIndex 337), (blockIndex 338), ByShape.mark337, ByShape.mark338, ByShape.template445,
       [(EN.Certificate.SharedKeys.v47700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove731),
       (EN.Certificate.SharedKeys.v47730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0011.maskMove1474)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives33248
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3328


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 23), ByShape.mark19, ByShape.mark23, ByShape.template220, [
      (EN.Certificate.SharedKeys.v16975,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove76),
      (EN.Certificate.SharedKeys.v24938,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 19), (blockIndex 24), ByShape.mark19, ByShape.mark24, ByShape.template219, [
       (EN.Certificate.SharedKeys.v05737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 19), (blockIndex 25), ByShape.mark19, ByShape.mark25, ByShape.template220, [
       (EN.Certificate.SharedKeys.v16983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24947,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 19), (blockIndex 26), ByShape.mark19, ByShape.mark26, ByShape.template219, [
       (EN.Certificate.SharedKeys.v05771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 27), ByShape.mark19, ByShape.mark27, ByShape.template220, [
       (EN.Certificate.SharedKeys.v16990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24962,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 19), (blockIndex 28), ByShape.mark19, ByShape.mark28, ByShape.template219, [
       (EN.Certificate.SharedKeys.v05777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 19), (blockIndex 29), ByShape.mark19, ByShape.mark29, ByShape.template220, [
       (EN.Certificate.SharedKeys.v16996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 19), (blockIndex 30), ByShape.mark19, ByShape.mark30, ByShape.template219, [
       (EN.Certificate.SharedKeys.v05807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 31), ByShape.mark19, ByShape.mark31, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17005,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24973,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 19), (blockIndex 32), ByShape.mark19, ByShape.mark32, ByShape.template219, [
       (EN.Certificate.SharedKeys.v05814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 33), ByShape.mark19, ByShape.mark33, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 19), (blockIndex 34), ByShape.mark19, ByShape.mark34, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24977,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 19), (blockIndex 35), ByShape.mark19, ByShape.mark35, ByShape.template219, [
       (EN.Certificate.SharedKeys.v05819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 19), (blockIndex 36), ByShape.mark19, ByShape.mark36, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 19), (blockIndex 37), ByShape.mark19, ByShape.mark37, ByShape.template221, [
       (EN.Certificate.SharedKeys.v17203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v25022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 19), (blockIndex 38), ByShape.mark19, ByShape.mark38, ByShape.template221, [
       (EN.Certificate.SharedKeys.v17210,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v25031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 19), (blockIndex 39), ByShape.mark19, ByShape.mark39, ByShape.template221, [
       (EN.Certificate.SharedKeys.v17216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v25039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 19), (blockIndex 40), ByShape.mark19, ByShape.mark40, ByShape.template221, [
       (EN.Certificate.SharedKeys.v17222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v25044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 19), (blockIndex 41), ByShape.mark19, ByShape.mark41, ByShape.template221, [
       (EN.Certificate.SharedKeys.v17223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove78),
       (EN.Certificate.SharedKeys.v25031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 19), (blockIndex 42), ByShape.mark19, ByShape.mark42, ByShape.template221, [
       (EN.Certificate.SharedKeys.v17230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v25048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 19), (blockIndex 43), ByShape.mark19, ByShape.mark43, ByShape.template221, [
       (EN.Certificate.SharedKeys.v17232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v25051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 19), (blockIndex 44), ByShape.mark19, ByShape.mark44, ByShape.template221, [
       (EN.Certificate.SharedKeys.v17233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v25048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 19), (blockIndex 45), ByShape.mark19, ByShape.mark45, ByShape.template221, [
       (EN.Certificate.SharedKeys.v17234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v25052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 19), (blockIndex 46), ByShape.mark19, ByShape.mark46, ByShape.template222, [
       (EN.Certificate.SharedKeys.v05730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 47), ByShape.mark19, ByShape.mark47, ByShape.template223, [
       (EN.Certificate.SharedKeys.v16985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24948,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 19), (blockIndex 48), ByShape.mark19, ByShape.mark48, ByShape.template222, [
       (EN.Certificate.SharedKeys.v05738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 19), (blockIndex 49), ByShape.mark19, ByShape.mark49, ByShape.template223, [
       (EN.Certificate.SharedKeys.v16977,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24939,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 19), (blockIndex 50), ByShape.mark19, ByShape.mark50, ByShape.template222, [
       (EN.Certificate.SharedKeys.v05770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 51), ByShape.mark19, ByShape.mark51, ByShape.template223, [
       (EN.Certificate.SharedKeys.v16998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 19), (blockIndex 52), ByShape.mark19, ByShape.mark52, ByShape.template222, [
       (EN.Certificate.SharedKeys.v05778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 19), (blockIndex 53), ByShape.mark19, ByShape.mark53, ByShape.template223, [
       (EN.Certificate.SharedKeys.v16992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24963,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 19), (blockIndex 54), ByShape.mark19, ByShape.mark54, ByShape.template222, [
       (EN.Certificate.SharedKeys.v05806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3328
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3360


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 55), ByShape.mark19, ByShape.mark55, ByShape.template223, [
      (EN.Certificate.SharedKeys.v17007,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove89),
      (EN.Certificate.SharedKeys.v24974,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 19), (blockIndex 56), ByShape.mark19, ByShape.mark56, ByShape.template222, [
       (EN.Certificate.SharedKeys.v05813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 57), ByShape.mark19, ByShape.mark57, ByShape.template223, [
       (EN.Certificate.SharedKeys.v17013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 19), (blockIndex 58), ByShape.mark19, ByShape.mark58, ByShape.template222, [
       (EN.Certificate.SharedKeys.v05819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 59), ByShape.mark19, ByShape.mark59, ByShape.template223, [
       (EN.Certificate.SharedKeys.v17010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 19), (blockIndex 60), ByShape.mark19, ByShape.mark60, ByShape.template223, [
       (EN.Certificate.SharedKeys.v17012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24978,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 19), (blockIndex 61), ByShape.mark19, ByShape.mark61, ByShape.template224, [
       (EN.Certificate.SharedKeys.v17211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v25032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 19), (blockIndex 62), ByShape.mark19, ByShape.mark62, ByShape.template224, [
       (EN.Certificate.SharedKeys.v17204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v25023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 19), (blockIndex 63), ByShape.mark19, ByShape.mark63, ByShape.template224, [
       (EN.Certificate.SharedKeys.v17224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v25045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 19), (blockIndex 64), ByShape.mark19, ByShape.mark64, ByShape.template224, [
       (EN.Certificate.SharedKeys.v17217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v25041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove747)]⟩,
     ⟨(blockIndex 19), (blockIndex 65), ByShape.mark19, ByShape.mark65, ByShape.template224, [
       (EN.Certificate.SharedKeys.v17224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v25033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove747)]⟩,
     ⟨(blockIndex 19), (blockIndex 66), ByShape.mark19, ByShape.mark66, ByShape.template224, [
       (EN.Certificate.SharedKeys.v17231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v25049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 19), (blockIndex 67), ByShape.mark19, ByShape.mark67, ByShape.template224, [
       (EN.Certificate.SharedKeys.v17235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v25053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 19), (blockIndex 68), ByShape.mark19, ByShape.mark68, ByShape.template224, [
       (EN.Certificate.SharedKeys.v17234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v25052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 19), (blockIndex 69), ByShape.mark19, ByShape.mark69, ByShape.template224, [
       (EN.Certificate.SharedKeys.v17234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v25050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove747)]⟩,
     ⟨(blockIndex 19), (blockIndex 70), ByShape.mark19, ByShape.mark70, ByShape.template225, [
       (EN.Certificate.SharedKeys.v18685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v27343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 19), (blockIndex 71), ByShape.mark19, ByShape.mark71, ByShape.template225, [
       (EN.Certificate.SharedKeys.v18687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v27345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 19), (blockIndex 72), ByShape.mark19, ByShape.mark72, ByShape.template225, [
       (EN.Certificate.SharedKeys.v18693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v27357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 19), (blockIndex 73), ByShape.mark19, ByShape.mark73, ByShape.template225, [
       (EN.Certificate.SharedKeys.v18695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v27359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 19), (blockIndex 74), ByShape.mark19, ByShape.mark74, ByShape.template225, [
       (EN.Certificate.SharedKeys.v18702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v27363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 19), (blockIndex 75), ByShape.mark19, ByShape.mark75, ByShape.template225, [
       (EN.Certificate.SharedKeys.v18707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v27370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 19), (blockIndex 76), ByShape.mark19, ByShape.mark76, ByShape.template225, [
       (EN.Certificate.SharedKeys.v18704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v27366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 19), (blockIndex 77), ByShape.mark19, ByShape.mark77, ByShape.template225, [
       (EN.Certificate.SharedKeys.v18708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v27371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 19), (blockIndex 78), ByShape.mark19, ByShape.mark78, ByShape.template225, [
       (EN.Certificate.SharedKeys.v18706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v27368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 19), (blockIndex 79), ByShape.mark19, ByShape.mark79, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v27379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 19), (blockIndex 80), ByShape.mark19, ByShape.mark80, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 19), (blockIndex 81), ByShape.mark19, ByShape.mark81, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v27386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 19), (blockIndex 82), ByShape.mark19, ByShape.mark82, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 19), (blockIndex 83), ByShape.mark19, ByShape.mark83, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v27381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 19), (blockIndex 84), ByShape.mark19, ByShape.mark84, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v27390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 19), (blockIndex 85), ByShape.mark19, ByShape.mark85, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v27392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 19), (blockIndex 86), ByShape.mark19, ByShape.mark86, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v27390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove757)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3360
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3392


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 87), ByShape.mark19, ByShape.mark87, ByShape.template226, [
      (EN.Certificate.SharedKeys.v18828,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove108),
      (EN.Certificate.SharedKeys.v27393,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 19), (blockIndex 88), ByShape.mark19, ByShape.mark88, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27391,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 19), (blockIndex 89), ByShape.mark19, ByShape.mark89, ByShape.template227, [
       (EN.Certificate.SharedKeys.v05729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 90), ByShape.mark19, ByShape.mark90, ByShape.template228, [
       (EN.Certificate.SharedKeys.v18171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 19), (blockIndex 91), ByShape.mark19, ByShape.mark91, ByShape.template227, [
       (EN.Certificate.SharedKeys.v05735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 19), (blockIndex 92), ByShape.mark19, ByShape.mark92, ByShape.template228, [
       (EN.Certificate.SharedKeys.v18178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 19), (blockIndex 93), ByShape.mark19, ByShape.mark93, ByShape.template227, [
       (EN.Certificate.SharedKeys.v05769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 94), ByShape.mark19, ByShape.mark94, ByShape.template228, [
       (EN.Certificate.SharedKeys.v18163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 19), (blockIndex 95), ByShape.mark19, ByShape.mark95, ByShape.template227, [
       (EN.Certificate.SharedKeys.v05775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 19), (blockIndex 96), ByShape.mark19, ByShape.mark96, ByShape.template228, [
       (EN.Certificate.SharedKeys.v18184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27671,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 19), (blockIndex 97), ByShape.mark19, ByShape.mark97, ByShape.template227, [
       (EN.Certificate.SharedKeys.v05805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 98), ByShape.mark19, ByShape.mark98, ByShape.template228, [
       (EN.Certificate.SharedKeys.v18198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 19), (blockIndex 99), ByShape.mark19, ByShape.mark99, ByShape.template227, [
       (EN.Certificate.SharedKeys.v05812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 100), ByShape.mark19, ByShape.mark100, ByShape.template228, [
       (EN.Certificate.SharedKeys.v18199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 19), (blockIndex 101), ByShape.mark19, ByShape.mark101, ByShape.template227, [
       (EN.Certificate.SharedKeys.v05818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 19), (blockIndex 102), ByShape.mark19, ByShape.mark102, ByShape.template228, [
       (EN.Certificate.SharedKeys.v18193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 19), (blockIndex 103), ByShape.mark19, ByShape.mark103, ByShape.template228, [
       (EN.Certificate.SharedKeys.v18196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 19), (blockIndex 104), ByShape.mark19, ByShape.mark104, ByShape.template229, [
       (EN.Certificate.SharedKeys.v18350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 19), (blockIndex 105), ByShape.mark19, ByShape.mark105, ByShape.template229, [
       (EN.Certificate.SharedKeys.v18357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 19), (blockIndex 106), ByShape.mark19, ByShape.mark106, ByShape.template229, [
       (EN.Certificate.SharedKeys.v18352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove138),
       (EN.Certificate.SharedKeys.v27706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 19), (blockIndex 107), ByShape.mark19, ByShape.mark107, ByShape.template229, [
       (EN.Certificate.SharedKeys.v18364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove138),
       (EN.Certificate.SharedKeys.v27715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 19), (blockIndex 108), ByShape.mark19, ByShape.mark108, ByShape.template229, [
       (EN.Certificate.SharedKeys.v18362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27699,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 19), (blockIndex 109), ByShape.mark19, ByShape.mark109, ByShape.template229, [
       (EN.Certificate.SharedKeys.v18369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 19), (blockIndex 110), ByShape.mark19, ByShape.mark110, ByShape.template229, [
       (EN.Certificate.SharedKeys.v18372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 19), (blockIndex 111), ByShape.mark19, ByShape.mark111, ByShape.template229, [
       (EN.Certificate.SharedKeys.v18371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove138),
       (EN.Certificate.SharedKeys.v27724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 19), (blockIndex 112), ByShape.mark19, ByShape.mark112, ByShape.template229, [
       (EN.Certificate.SharedKeys.v18373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 19), (blockIndex 113), ByShape.mark19, ByShape.mark113, ByShape.template230, [
       (EN.Certificate.SharedKeys.v19150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v27972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 19), (blockIndex 114), ByShape.mark19, ByShape.mark114, ByShape.template230, [
       (EN.Certificate.SharedKeys.v19167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v27991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 19), (blockIndex 115), ByShape.mark19, ByShape.mark115, ByShape.template230, [
       (EN.Certificate.SharedKeys.v19159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v27982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 19), (blockIndex 116), ByShape.mark19, ByShape.mark116, ByShape.template230, [
       (EN.Certificate.SharedKeys.v19174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v28006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 19), (blockIndex 117), ByShape.mark19, ByShape.mark117, ByShape.template230, [
       (EN.Certificate.SharedKeys.v19185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v28017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 19), (blockIndex 118), ByShape.mark19, ByShape.mark118, ByShape.template230, [
       (EN.Certificate.SharedKeys.v19192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v28021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove786)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3392
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3424


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 119), ByShape.mark19, ByShape.mark119, ByShape.template230, [
      (EN.Certificate.SharedKeys.v19189,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove145),
      (EN.Certificate.SharedKeys.v28012,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 19), (blockIndex 120), ByShape.mark19, ByShape.mark120, ByShape.template230, [
       (EN.Certificate.SharedKeys.v19193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v28024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 19), (blockIndex 121), ByShape.mark19, ByShape.mark121, ByShape.template230, [
       (EN.Certificate.SharedKeys.v19194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v28022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 19), (blockIndex 122), ByShape.mark19, ByShape.mark122, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 19), (blockIndex 123), ByShape.mark19, ByShape.mark123, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 19), (blockIndex 124), ByShape.mark19, ByShape.mark124, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 19), (blockIndex 125), ByShape.mark19, ByShape.mark125, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 19), (blockIndex 126), ByShape.mark19, ByShape.mark126, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v28041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 19), (blockIndex 127), ByShape.mark19, ByShape.mark127, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 19), (blockIndex 128), ByShape.mark19, ByShape.mark128, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 19), (blockIndex 129), ByShape.mark19, ByShape.mark129, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v28063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 19), (blockIndex 130), ByShape.mark19, ByShape.mark130, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 19), (blockIndex 131), ByShape.mark19, ByShape.mark131, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v28068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 19), (blockIndex 132), ByShape.mark19, ByShape.mark132, ByShape.template232, [
       (EN.Certificate.SharedKeys.v22277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 19), (blockIndex 133), ByShape.mark19, ByShape.mark133, ByShape.template232, [
       (EN.Certificate.SharedKeys.v22286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 19), (blockIndex 134), ByShape.mark19, ByShape.mark134, ByShape.template232, [
       (EN.Certificate.SharedKeys.v22294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 19), (blockIndex 135), ByShape.mark19, ByShape.mark135, ByShape.template232, [
       (EN.Certificate.SharedKeys.v22301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 19), (blockIndex 136), ByShape.mark19, ByShape.mark136, ByShape.template232, [
       (EN.Certificate.SharedKeys.v22312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 19), (blockIndex 137), ByShape.mark19, ByShape.mark137, ByShape.template232, [
       (EN.Certificate.SharedKeys.v22316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 19), (blockIndex 138), ByShape.mark19, ByShape.mark138, ByShape.template232, [
       (EN.Certificate.SharedKeys.v22317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 19), (blockIndex 139), ByShape.mark19, ByShape.mark139, ByShape.template232, [
       (EN.Certificate.SharedKeys.v22318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 19), (blockIndex 140), ByShape.mark19, ByShape.mark140, ByShape.template232, [
       (EN.Certificate.SharedKeys.v22319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 19), (blockIndex 141), ByShape.mark19, ByShape.mark141, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22441,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 19), (blockIndex 142), ByShape.mark19, ByShape.mark142, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 19), (blockIndex 143), ByShape.mark19, ByShape.mark143, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 19), (blockIndex 144), ByShape.mark19, ByShape.mark144, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22464,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 19), (blockIndex 145), ByShape.mark19, ByShape.mark145, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v28851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 19), (blockIndex 146), ByShape.mark19, ByShape.mark146, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22473,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 19), (blockIndex 147), ByShape.mark19, ByShape.mark147, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22476,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 19), (blockIndex 148), ByShape.mark19, ByShape.mark148, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22477,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 19), (blockIndex 149), ByShape.mark19, ByShape.mark149, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22477,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v28902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 19), (blockIndex 150), ByShape.mark19, ByShape.mark150, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3424
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3456


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 151), ByShape.mark19, ByShape.mark151, ByShape.template234, [
      (EN.Certificate.SharedKeys.v23017,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove179),
      (EN.Certificate.SharedKeys.v29501,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 19), (blockIndex 152), ByShape.mark19, ByShape.mark152, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29512,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 19), (blockIndex 153), ByShape.mark19, ByShape.mark153, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29522,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 19), (blockIndex 154), ByShape.mark19, ByShape.mark154, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29531,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 19), (blockIndex 155), ByShape.mark19, ByShape.mark155, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29564,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 19), (blockIndex 156), ByShape.mark19, ByShape.mark156, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29566,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 19), (blockIndex 157), ByShape.mark19, ByShape.mark157, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29546,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 19), (blockIndex 158), ByShape.mark19, ByShape.mark158, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29567,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 19), (blockIndex 159), ByShape.mark19, ByShape.mark159, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29552,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 19), (blockIndex 160), ByShape.mark19, ByShape.mark160, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29557,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 19), (blockIndex 161), ByShape.mark19, ByShape.mark161, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove816)]⟩,
     ⟨(blockIndex 19), (blockIndex 162), ByShape.mark19, ByShape.mark162, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23134,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove816)]⟩,
     ⟨(blockIndex 19), (blockIndex 163), ByShape.mark19, ByShape.mark163, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove816)]⟩,
     ⟨(blockIndex 19), (blockIndex 164), ByShape.mark19, ByShape.mark164, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove816)]⟩,
     ⟨(blockIndex 19), (blockIndex 165), ByShape.mark19, ByShape.mark165, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23134,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v29580,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove816)]⟩,
     ⟨(blockIndex 19), (blockIndex 166), ByShape.mark19, ByShape.mark166, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove816)]⟩,
     ⟨(blockIndex 19), (blockIndex 167), ByShape.mark19, ByShape.mark167, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29657,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove816)]⟩,
     ⟨(blockIndex 19), (blockIndex 168), ByShape.mark19, ByShape.mark168, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v29637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove816)]⟩,
     ⟨(blockIndex 19), (blockIndex 169), ByShape.mark19, ByShape.mark169, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove816)]⟩,
     ⟨(blockIndex 19), (blockIndex 170), ByShape.mark19, ByShape.mark170, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove816)]⟩,
     ⟨(blockIndex 19), (blockIndex 171), ByShape.mark19, ByShape.mark171, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v29648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove816)]⟩,
     ⟨(blockIndex 19), (blockIndex 172), ByShape.mark19, ByShape.mark172, ByShape.template236, [
       (EN.Certificate.SharedKeys.v05728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 173), ByShape.mark19, ByShape.mark173, ByShape.template237, [
       (EN.Certificate.SharedKeys.v18175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v27661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 19), (blockIndex 174), ByShape.mark19, ByShape.mark174, ByShape.template236, [
       (EN.Certificate.SharedKeys.v05736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 19), (blockIndex 175), ByShape.mark19, ByShape.mark175, ByShape.template237, [
       (EN.Certificate.SharedKeys.v18168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v27644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 19), (blockIndex 176), ByShape.mark19, ByShape.mark176, ByShape.template236, [
       (EN.Certificate.SharedKeys.v05768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 177), ByShape.mark19, ByShape.mark177, ByShape.template237, [
       (EN.Certificate.SharedKeys.v18181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v27674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 19), (blockIndex 178), ByShape.mark19, ByShape.mark178, ByShape.template236, [
       (EN.Certificate.SharedKeys.v05776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 19), (blockIndex 179), ByShape.mark19, ByShape.mark179, ByShape.template237, [
       (EN.Certificate.SharedKeys.v18160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v27653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 19), (blockIndex 180), ByShape.mark19, ByShape.mark180, ByShape.template236, [
       (EN.Certificate.SharedKeys.v05804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 181), ByShape.mark19, ByShape.mark181, ByShape.template237, [
       (EN.Certificate.SharedKeys.v18192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v27679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 19), (blockIndex 182), ByShape.mark19, ByShape.mark182, ByShape.template236, [
       (EN.Certificate.SharedKeys.v05811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3456
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3488


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 183), ByShape.mark19, ByShape.mark183, ByShape.template237, [
      (EN.Certificate.SharedKeys.v18190,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove270),
      (EN.Certificate.SharedKeys.v27689,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 19), (blockIndex 184), ByShape.mark19, ByShape.mark184, ByShape.template236, [
       (EN.Certificate.SharedKeys.v05818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 185), ByShape.mark19, ByShape.mark185, ByShape.template237, [
       (EN.Certificate.SharedKeys.v18193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v27683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 19), (blockIndex 186), ByShape.mark19, ByShape.mark186, ByShape.template237, [
       (EN.Certificate.SharedKeys.v18191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v27686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 19), (blockIndex 187), ByShape.mark19, ByShape.mark187, ByShape.template238, [
       (EN.Certificate.SharedKeys.v18356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v27709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 19), (blockIndex 188), ByShape.mark19, ByShape.mark188, ByShape.template238, [
       (EN.Certificate.SharedKeys.v18351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v27700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 19), (blockIndex 189), ByShape.mark19, ByShape.mark189, ByShape.template238, [
       (EN.Certificate.SharedKeys.v18361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v27716,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 19), (blockIndex 190), ByShape.mark19, ByShape.mark190, ByShape.template238, [
       (EN.Certificate.SharedKeys.v18349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v27709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 19), (blockIndex 191), ByShape.mark19, ByShape.mark191, ByShape.template238, [
       (EN.Certificate.SharedKeys.v18363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v27700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 19), (blockIndex 192), ByShape.mark19, ByShape.mark192, ByShape.template238, [
       (EN.Certificate.SharedKeys.v18370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove271),
       (EN.Certificate.SharedKeys.v27721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 19), (blockIndex 193), ByShape.mark19, ByShape.mark193, ByShape.template238, [
       (EN.Certificate.SharedKeys.v18368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v27725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 19), (blockIndex 194), ByShape.mark19, ByShape.mark194, ByShape.template238, [
       (EN.Certificate.SharedKeys.v18371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v27724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 19), (blockIndex 195), ByShape.mark19, ByShape.mark195, ByShape.template238, [
       (EN.Certificate.SharedKeys.v18369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove272),
       (EN.Certificate.SharedKeys.v27721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 19), (blockIndex 196), ByShape.mark19, ByShape.mark196, ByShape.template239, [
       (EN.Certificate.SharedKeys.v22287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v28795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 19), (blockIndex 197), ByShape.mark19, ByShape.mark197, ByShape.template239, [
       (EN.Certificate.SharedKeys.v22278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v28785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 19), (blockIndex 198), ByShape.mark19, ByShape.mark198, ByShape.template239, [
       (EN.Certificate.SharedKeys.v22302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v28812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 19), (blockIndex 199), ByShape.mark19, ByShape.mark199, ByShape.template239, [
       (EN.Certificate.SharedKeys.v22295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v28804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 19), (blockIndex 200), ByShape.mark19, ByShape.mark200, ByShape.template239, [
       (EN.Certificate.SharedKeys.v22313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v28837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 19), (blockIndex 201), ByShape.mark19, ByShape.mark201, ByShape.template239, [
       (EN.Certificate.SharedKeys.v22320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v28840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 19), (blockIndex 202), ByShape.mark19, ByShape.mark202, ByShape.template239, [
       (EN.Certificate.SharedKeys.v22321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v28825,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 19), (blockIndex 203), ByShape.mark19, ByShape.mark203, ByShape.template239, [
       (EN.Certificate.SharedKeys.v22317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v28839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 19), (blockIndex 204), ByShape.mark19, ByShape.mark204, ByShape.template239, [
       (EN.Certificate.SharedKeys.v22322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v28830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 19), (blockIndex 205), ByShape.mark19, ByShape.mark205, ByShape.template240, [
       (EN.Certificate.SharedKeys.v22450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v28873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove924)]⟩,
     ⟨(blockIndex 19), (blockIndex 206), ByShape.mark19, ByShape.mark206, ByShape.template240, [
       (EN.Certificate.SharedKeys.v22442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v28863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove924)]⟩,
     ⟨(blockIndex 19), (blockIndex 207), ByShape.mark19, ByShape.mark207, ByShape.template240, [
       (EN.Certificate.SharedKeys.v22465,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v28890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove924)]⟩,
     ⟨(blockIndex 19), (blockIndex 208), ByShape.mark19, ByShape.mark208, ByShape.template240, [
       (EN.Certificate.SharedKeys.v22458,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v28882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove924)]⟩,
     ⟨(blockIndex 19), (blockIndex 209), ByShape.mark19, ByShape.mark209, ByShape.template240, [
       (EN.Certificate.SharedKeys.v22459,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v28852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove924)]⟩,
     ⟨(blockIndex 19), (blockIndex 210), ByShape.mark19, ByShape.mark210, ByShape.template240, [
       (EN.Certificate.SharedKeys.v22474,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v28915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove924)]⟩,
     ⟨(blockIndex 19), (blockIndex 211), ByShape.mark19, ByShape.mark211, ByShape.template240, [
       (EN.Certificate.SharedKeys.v22479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v28918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove924)]⟩,
     ⟨(blockIndex 19), (blockIndex 212), ByShape.mark19, ByShape.mark212, ByShape.template240, [
       (EN.Certificate.SharedKeys.v22480,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v28903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove924)]⟩,
     ⟨(blockIndex 19), (blockIndex 213), ByShape.mark19, ByShape.mark213, ByShape.template240, [
       (EN.Certificate.SharedKeys.v22477,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v28917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove924)]⟩,
     ⟨(blockIndex 19), (blockIndex 214), ByShape.mark19, ByShape.mark214, ByShape.template240, [
       (EN.Certificate.SharedKeys.v22481,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v28908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove924)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3488
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3520


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 215), ByShape.mark19, ByShape.mark215, ByShape.template241, [
      (EN.Certificate.SharedKeys.v19168,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove302),
      (EN.Certificate.SharedKeys.v27994,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove942)]⟩,
     ⟨(blockIndex 19), (blockIndex 216), ByShape.mark19, ByShape.mark216, ByShape.template241, [
       (EN.Certificate.SharedKeys.v19151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v27975,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove942)]⟩,
     ⟨(blockIndex 19), (blockIndex 217), ByShape.mark19, ByShape.mark217, ByShape.template241, [
       (EN.Certificate.SharedKeys.v19175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v28009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove942)]⟩,
     ⟨(blockIndex 19), (blockIndex 218), ByShape.mark19, ByShape.mark218, ByShape.template241, [
       (EN.Certificate.SharedKeys.v19160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v27985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove942)]⟩,
     ⟨(blockIndex 19), (blockIndex 219), ByShape.mark19, ByShape.mark219, ByShape.template241, [
       (EN.Certificate.SharedKeys.v19186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v28020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove942)]⟩,
     ⟨(blockIndex 19), (blockIndex 220), ByShape.mark19, ByShape.mark220, ByShape.template241, [
       (EN.Certificate.SharedKeys.v19195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v28030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove942)]⟩,
     ⟨(blockIndex 19), (blockIndex 221), ByShape.mark19, ByShape.mark221, ByShape.template241, [
       (EN.Certificate.SharedKeys.v19193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v28024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove942)]⟩,
     ⟨(blockIndex 19), (blockIndex 222), ByShape.mark19, ByShape.mark222, ByShape.template241, [
       (EN.Certificate.SharedKeys.v19190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v28015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove942)]⟩,
     ⟨(blockIndex 19), (blockIndex 223), ByShape.mark19, ByShape.mark223, ByShape.template241, [
       (EN.Certificate.SharedKeys.v19196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v28027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove942)]⟩,
     ⟨(blockIndex 19), (blockIndex 224), ByShape.mark19, ByShape.mark224, ByShape.template259, [
       (EN.Certificate.SharedKeys.v19315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v28052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 19), (blockIndex 225), ByShape.mark19, ByShape.mark225, ByShape.template259, [
       (EN.Certificate.SharedKeys.v19300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v28042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove944)]⟩,
     ⟨(blockIndex 19), (blockIndex 226), ByShape.mark19, ByShape.mark226, ByShape.template259, [
       (EN.Certificate.SharedKeys.v19321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v28060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 19), (blockIndex 227), ByShape.mark19, ByShape.mark227, ByShape.template259, [
       (EN.Certificate.SharedKeys.v19307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v28052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove944)]⟩,
     ⟨(blockIndex 19), (blockIndex 228), ByShape.mark19, ByShape.mark228, ByShape.template259, [
       (EN.Certificate.SharedKeys.v19316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v28042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 19), (blockIndex 229), ByShape.mark19, ByShape.mark229, ByShape.template259, [
       (EN.Certificate.SharedKeys.v19329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v28069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove944)]⟩,
     ⟨(blockIndex 19), (blockIndex 230), ByShape.mark19, ByShape.mark230, ByShape.template259, [
       (EN.Certificate.SharedKeys.v19333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v28073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove944)]⟩,
     ⟨(blockIndex 19), (blockIndex 231), ByShape.mark19, ByShape.mark231, ByShape.template259, [
       (EN.Certificate.SharedKeys.v19332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v28072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove944)]⟩,
     ⟨(blockIndex 19), (blockIndex 232), ByShape.mark19, ByShape.mark232, ByShape.template259, [
       (EN.Certificate.SharedKeys.v19330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v28064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove944)]⟩,
     ⟨(blockIndex 19), (blockIndex 233), ByShape.mark19, ByShape.mark233, ByShape.template259, [
       (EN.Certificate.SharedKeys.v19334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v28069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 19), (blockIndex 234), ByShape.mark19, ByShape.mark234, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v29513,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove954)]⟩,
     ⟨(blockIndex 19), (blockIndex 235), ByShape.mark19, ByShape.mark235, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v29502,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove954)]⟩,
     ⟨(blockIndex 19), (blockIndex 236), ByShape.mark19, ByShape.mark236, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v29532,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove954)]⟩,
     ⟨(blockIndex 19), (blockIndex 237), ByShape.mark19, ByShape.mark237, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v29523,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove954)]⟩,
     ⟨(blockIndex 19), (blockIndex 238), ByShape.mark19, ByShape.mark238, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v29565,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove954)]⟩,
     ⟨(blockIndex 19), (blockIndex 239), ByShape.mark19, ByShape.mark239, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v29568,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove954)]⟩,
     ⟨(blockIndex 19), (blockIndex 240), ByShape.mark19, ByShape.mark240, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v29553,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove954)]⟩,
     ⟨(blockIndex 19), (blockIndex 241), ByShape.mark19, ByShape.mark241, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v29567,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove954)]⟩,
     ⟨(blockIndex 19), (blockIndex 242), ByShape.mark19, ByShape.mark242, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v29547,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove954)]⟩,
     ⟨(blockIndex 19), (blockIndex 243), ByShape.mark19, ByShape.mark243, ByShape.template260, [
       (EN.Certificate.SharedKeys.v23074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v29558,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove954)]⟩,
     ⟨(blockIndex 19), (blockIndex 244), ByShape.mark19, ByShape.mark244, ByShape.template261, [
       (EN.Certificate.SharedKeys.v23136,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v29604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove955)]⟩,
     ⟨(blockIndex 19), (blockIndex 245), ByShape.mark19, ByShape.mark245, ByShape.template261, [
       (EN.Certificate.SharedKeys.v23126,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v29593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove955)]⟩,
     ⟨(blockIndex 19), (blockIndex 246), ByShape.mark19, ByShape.mark246, ByShape.template261, [
       (EN.Certificate.SharedKeys.v23150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v29623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove955)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3520
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3552


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 247), ByShape.mark19, ByShape.mark247, ByShape.template261, [
      (EN.Certificate.SharedKeys.v23144,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove311),
      (EN.Certificate.SharedKeys.v29614,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove955)]⟩,
     ⟨(blockIndex 19), (blockIndex 248), ByShape.mark19, ByShape.mark248, ByShape.template261, [
       (EN.Certificate.SharedKeys.v23137,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v29581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove955)]⟩,
     ⟨(blockIndex 19), (blockIndex 249), ByShape.mark19, ByShape.mark249, ByShape.template261, [
       (EN.Certificate.SharedKeys.v23160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v29656,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove955)]⟩,
     ⟨(blockIndex 19), (blockIndex 250), ByShape.mark19, ByShape.mark250, ByShape.template261, [
       (EN.Certificate.SharedKeys.v23167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v29659,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove955)]⟩,
     ⟨(blockIndex 19), (blockIndex 251), ByShape.mark19, ByShape.mark251, ByShape.template261, [
       (EN.Certificate.SharedKeys.v23166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v29644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove955)]⟩,
     ⟨(blockIndex 19), (blockIndex 252), ByShape.mark19, ByShape.mark252, ByShape.template261, [
       (EN.Certificate.SharedKeys.v23164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v29658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove955)]⟩,
     ⟨(blockIndex 19), (blockIndex 253), ByShape.mark19, ByShape.mark253, ByShape.template261, [
       (EN.Certificate.SharedKeys.v23161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v29638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove955)]⟩,
     ⟨(blockIndex 19), (blockIndex 254), ByShape.mark19, ByShape.mark254, ByShape.template261, [
       (EN.Certificate.SharedKeys.v23168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v29649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove955)]⟩,
     ⟨(blockIndex 19), (blockIndex 255), ByShape.mark19, ByShape.mark255, ByShape.template269, [
       (EN.Certificate.SharedKeys.v25710,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove455),
       (EN.Certificate.SharedKeys.v29829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1114)]⟩,
     ⟨(blockIndex 19), (blockIndex 256), ByShape.mark19, ByShape.mark256, ByShape.template269, [
       (EN.Certificate.SharedKeys.v25708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove456),
       (EN.Certificate.SharedKeys.v29830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1115)]⟩,
     ⟨(blockIndex 19), (blockIndex 257), ByShape.mark19, ByShape.mark257, ByShape.template269, [
       (EN.Certificate.SharedKeys.v25702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove455),
       (EN.Certificate.SharedKeys.v29838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1114)]⟩,
     ⟨(blockIndex 19), (blockIndex 258), ByShape.mark19, ByShape.mark258, ByShape.template269, [
       (EN.Certificate.SharedKeys.v25700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove456),
       (EN.Certificate.SharedKeys.v29839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1115)]⟩,
     ⟨(blockIndex 19), (blockIndex 259), ByShape.mark19, ByShape.mark259, ByShape.template269, [
       (EN.Certificate.SharedKeys.v25721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove456),
       (EN.Certificate.SharedKeys.v29855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1114)]⟩,
     ⟨(blockIndex 19), (blockIndex 260), ByShape.mark19, ByShape.mark260, ByShape.template269, [
       (EN.Certificate.SharedKeys.v25717,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove456),
       (EN.Certificate.SharedKeys.v29856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1114)]⟩,
     ⟨(blockIndex 19), (blockIndex 261), ByShape.mark19, ByShape.mark261, ByShape.template269, [
       (EN.Certificate.SharedKeys.v25719,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove455),
       (EN.Certificate.SharedKeys.v29857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1114)]⟩,
     ⟨(blockIndex 19), (blockIndex 262), ByShape.mark19, ByShape.mark262, ByShape.template269, [
       (EN.Certificate.SharedKeys.v25720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove456),
       (EN.Certificate.SharedKeys.v29849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1114)]⟩,
     ⟨(blockIndex 19), (blockIndex 263), ByShape.mark19, ByShape.mark263, ByShape.template269, [
       (EN.Certificate.SharedKeys.v25718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove456),
       (EN.Certificate.SharedKeys.v29850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1115)]⟩,
     ⟨(blockIndex 19), (blockIndex 264), ByShape.mark19, ByShape.mark264, ByShape.template270, [
       (EN.Certificate.SharedKeys.v25730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove458),
       (EN.Certificate.SharedKeys.v29875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1116)]⟩,
     ⟨(blockIndex 19), (blockIndex 265), ByShape.mark19, ByShape.mark265, ByShape.template270, [
       (EN.Certificate.SharedKeys.v25732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v29876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1117)]⟩,
     ⟨(blockIndex 19), (blockIndex 266), ByShape.mark19, ByShape.mark266, ByShape.template270, [
       (EN.Certificate.SharedKeys.v25731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v29884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1116)]⟩,
     ⟨(blockIndex 19), (blockIndex 267), ByShape.mark19, ByShape.mark267, ByShape.template270, [
       (EN.Certificate.SharedKeys.v25730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v29885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1117)]⟩,
     ⟨(blockIndex 19), (blockIndex 268), ByShape.mark19, ByShape.mark268, ByShape.template270, [
       (EN.Certificate.SharedKeys.v25732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove459),
       (EN.Certificate.SharedKeys.v29865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1116)]⟩,
     ⟨(blockIndex 19), (blockIndex 269), ByShape.mark19, ByShape.mark269, ByShape.template270, [
       (EN.Certificate.SharedKeys.v25736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove458),
       (EN.Certificate.SharedKeys.v29901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1116)]⟩,
     ⟨(blockIndex 19), (blockIndex 270), ByShape.mark19, ByShape.mark270, ByShape.template270, [
       (EN.Certificate.SharedKeys.v25735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v29902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1116)]⟩,
     ⟨(blockIndex 19), (blockIndex 271), ByShape.mark19, ByShape.mark271, ByShape.template270, [
       (EN.Certificate.SharedKeys.v25737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v29903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1116)]⟩,
     ⟨(blockIndex 19), (blockIndex 272), ByShape.mark19, ByShape.mark272, ByShape.template270, [
       (EN.Certificate.SharedKeys.v25737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v29895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1116)]⟩,
     ⟨(blockIndex 19), (blockIndex 273), ByShape.mark19, ByShape.mark273, ByShape.template270, [
       (EN.Certificate.SharedKeys.v25736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove462),
       (EN.Certificate.SharedKeys.v29896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1117)]⟩,
     ⟨(blockIndex 19), (blockIndex 274), ByShape.mark19, ByShape.mark274, ByShape.template271, [
       (EN.Certificate.SharedKeys.v26323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v30077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1127)]⟩,
     ⟨(blockIndex 19), (blockIndex 275), ByShape.mark19, ByShape.mark275, ByShape.template271, [
       (EN.Certificate.SharedKeys.v26342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v30088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1127)]⟩,
     ⟨(blockIndex 19), (blockIndex 276), ByShape.mark19, ByShape.mark276, ByShape.template271, [
       (EN.Certificate.SharedKeys.v26333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v30098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1127)]⟩,
     ⟨(blockIndex 19), (blockIndex 277), ByShape.mark19, ByShape.mark277, ByShape.template271, [
       (EN.Certificate.SharedKeys.v26350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v30107,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1127)]⟩,
     ⟨(blockIndex 19), (blockIndex 278), ByShape.mark19, ByShape.mark278, ByShape.template271, [
       (EN.Certificate.SharedKeys.v26368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v30140,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1127)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3552
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3584


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 279), ByShape.mark19, ByShape.mark279, ByShape.template271, [
      (EN.Certificate.SharedKeys.v26372,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove470),
      (EN.Certificate.SharedKeys.v30142,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1127)]⟩,
     ⟨(blockIndex 19), (blockIndex 280), ByShape.mark19, ByShape.mark280, ByShape.template271, [
       (EN.Certificate.SharedKeys.v26363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v30122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1127)]⟩,
     ⟨(blockIndex 19), (blockIndex 281), ByShape.mark19, ByShape.mark281, ByShape.template271, [
       (EN.Certificate.SharedKeys.v26375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v30143,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1127)]⟩,
     ⟨(blockIndex 19), (blockIndex 282), ByShape.mark19, ByShape.mark282, ByShape.template271, [
       (EN.Certificate.SharedKeys.v26373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v30128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1127)]⟩,
     ⟨(blockIndex 19), (blockIndex 283), ByShape.mark19, ByShape.mark283, ByShape.template271, [
       (EN.Certificate.SharedKeys.v26374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove470),
       (EN.Certificate.SharedKeys.v30133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1127)]⟩,
     ⟨(blockIndex 19), (blockIndex 284), ByShape.mark19, ByShape.mark284, ByShape.template272, [
       (EN.Certificate.SharedKeys.v26390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v30168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1128)]⟩,
     ⟨(blockIndex 19), (blockIndex 285), ByShape.mark19, ByShape.mark285, ByShape.template272, [
       (EN.Certificate.SharedKeys.v26402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v30179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1128)]⟩,
     ⟨(blockIndex 19), (blockIndex 286), ByShape.mark19, ByShape.mark286, ByShape.template272, [
       (EN.Certificate.SharedKeys.v26400,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v30189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1128)]⟩,
     ⟨(blockIndex 19), (blockIndex 287), ByShape.mark19, ByShape.mark287, ByShape.template272, [
       (EN.Certificate.SharedKeys.v26408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v30198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1128)]⟩,
     ⟨(blockIndex 19), (blockIndex 288), ByShape.mark19, ByShape.mark288, ByShape.template272, [
       (EN.Certificate.SharedKeys.v26392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v30156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1128)]⟩,
     ⟨(blockIndex 19), (blockIndex 289), ByShape.mark19, ByShape.mark289, ByShape.template272, [
       (EN.Certificate.SharedKeys.v26420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v30231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1128)]⟩,
     ⟨(blockIndex 19), (blockIndex 290), ByShape.mark19, ByShape.mark290, ByShape.template272, [
       (EN.Certificate.SharedKeys.v26424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v30233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1128)]⟩,
     ⟨(blockIndex 19), (blockIndex 291), ByShape.mark19, ByShape.mark291, ByShape.template272, [
       (EN.Certificate.SharedKeys.v26417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v30213,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1128)]⟩,
     ⟨(blockIndex 19), (blockIndex 292), ByShape.mark19, ByShape.mark292, ByShape.template272, [
       (EN.Certificate.SharedKeys.v26426,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v30234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1128)]⟩,
     ⟨(blockIndex 19), (blockIndex 293), ByShape.mark19, ByShape.mark293, ByShape.template272, [
       (EN.Certificate.SharedKeys.v26422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove472),
       (EN.Certificate.SharedKeys.v30219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1128)]⟩,
     ⟨(blockIndex 19), (blockIndex 294), ByShape.mark19, ByShape.mark294, ByShape.template272, [
       (EN.Certificate.SharedKeys.v26425,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove471),
       (EN.Certificate.SharedKeys.v30224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1128)]⟩,
     ⟨(blockIndex 19), (blockIndex 295), ByShape.mark19, ByShape.mark295, ByShape.template273, [
       (EN.Certificate.SharedKeys.v26345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove491),
       (EN.Certificate.SharedKeys.v30089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1156)]⟩,
     ⟨(blockIndex 19), (blockIndex 296), ByShape.mark19, ByShape.mark296, ByShape.template273, [
       (EN.Certificate.SharedKeys.v26326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove491),
       (EN.Certificate.SharedKeys.v30078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1156)]⟩,
     ⟨(blockIndex 19), (blockIndex 297), ByShape.mark19, ByShape.mark297, ByShape.template273, [
       (EN.Certificate.SharedKeys.v26353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove491),
       (EN.Certificate.SharedKeys.v30108,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1156)]⟩,
     ⟨(blockIndex 19), (blockIndex 298), ByShape.mark19, ByShape.mark298, ByShape.template273, [
       (EN.Certificate.SharedKeys.v26336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove491),
       (EN.Certificate.SharedKeys.v30099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1156)]⟩,
     ⟨(blockIndex 19), (blockIndex 299), ByShape.mark19, ByShape.mark299, ByShape.template273, [
       (EN.Certificate.SharedKeys.v26371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove491),
       (EN.Certificate.SharedKeys.v30141,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1156)]⟩,
     ⟨(blockIndex 19), (blockIndex 300), ByShape.mark19, ByShape.mark300, ByShape.template273, [
       (EN.Certificate.SharedKeys.v26381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove491),
       (EN.Certificate.SharedKeys.v30144,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1156)]⟩,
     ⟨(blockIndex 19), (blockIndex 301), ByShape.mark19, ByShape.mark301, ByShape.template273, [
       (EN.Certificate.SharedKeys.v26375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove491),
       (EN.Certificate.SharedKeys.v30143,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1156)]⟩,
     ⟨(blockIndex 19), (blockIndex 302), ByShape.mark19, ByShape.mark302, ByShape.template273, [
       (EN.Certificate.SharedKeys.v26366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove491),
       (EN.Certificate.SharedKeys.v30123,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1156)]⟩,
     ⟨(blockIndex 19), (blockIndex 303), ByShape.mark19, ByShape.mark303, ByShape.template273, [
       (EN.Certificate.SharedKeys.v26380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove491),
       (EN.Certificate.SharedKeys.v30134,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1156)]⟩,
     ⟨(blockIndex 19), (blockIndex 304), ByShape.mark19, ByShape.mark304, ByShape.template273, [
       (EN.Certificate.SharedKeys.v26378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove491),
       (EN.Certificate.SharedKeys.v30129,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1156)]⟩,
     ⟨(blockIndex 19), (blockIndex 305), ByShape.mark19, ByShape.mark305, ByShape.template274, [
       (EN.Certificate.SharedKeys.v26403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove492),
       (EN.Certificate.SharedKeys.v30180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1157)]⟩,
     ⟨(blockIndex 19), (blockIndex 306), ByShape.mark19, ByShape.mark306, ByShape.template274, [
       (EN.Certificate.SharedKeys.v26393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove493),
       (EN.Certificate.SharedKeys.v30169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1157)]⟩,
     ⟨(blockIndex 19), (blockIndex 307), ByShape.mark19, ByShape.mark307, ByShape.template274, [
       (EN.Certificate.SharedKeys.v26409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove493),
       (EN.Certificate.SharedKeys.v30199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1157)]⟩,
     ⟨(blockIndex 19), (blockIndex 308), ByShape.mark19, ByShape.mark308, ByShape.template274, [
       (EN.Certificate.SharedKeys.v26403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove493),
       (EN.Certificate.SharedKeys.v30190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1157)]⟩,
     ⟨(blockIndex 19), (blockIndex 309), ByShape.mark19, ByShape.mark309, ByShape.template274, [
       (EN.Certificate.SharedKeys.v26393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove492),
       (EN.Certificate.SharedKeys.v30157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1157)]⟩,
     ⟨(blockIndex 19), (blockIndex 310), ByShape.mark19, ByShape.mark310, ByShape.template274, [
       (EN.Certificate.SharedKeys.v26423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove493),
       (EN.Certificate.SharedKeys.v30232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1157)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3584
end
end
end

/- ENReplay.Batches.ProofsBlock345.B0105 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3616


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 311), ByShape.mark19, ByShape.mark311, ByShape.template274, [
      (EN.Certificate.SharedKeys.v26427,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove493),
      (EN.Certificate.SharedKeys.v30235,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1157)]⟩,
     ⟨(blockIndex 19), (blockIndex 312), ByShape.mark19, ByShape.mark312, ByShape.template274, [
       (EN.Certificate.SharedKeys.v26426,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove493),
       (EN.Certificate.SharedKeys.v30234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1157)]⟩,
     ⟨(blockIndex 19), (blockIndex 313), ByShape.mark19, ByShape.mark313, ByShape.template274, [
       (EN.Certificate.SharedKeys.v26418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove493),
       (EN.Certificate.SharedKeys.v30214,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1157)]⟩,
     ⟨(blockIndex 19), (blockIndex 314), ByShape.mark19, ByShape.mark314, ByShape.template274, [
       (EN.Certificate.SharedKeys.v26426,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove492),
       (EN.Certificate.SharedKeys.v30225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1157)]⟩,
     ⟨(blockIndex 19), (blockIndex 315), ByShape.mark19, ByShape.mark315, ByShape.template274, [
       (EN.Certificate.SharedKeys.v26423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove492),
       (EN.Certificate.SharedKeys.v30220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1157)]⟩,
     ⟨(blockIndex 19), (blockIndex 316), ByShape.mark19, ByShape.mark316, ByShape.template275, [
       (EN.Certificate.SharedKeys.v27206,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove498),
       (EN.Certificate.SharedKeys.v30247,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1164)]⟩,
     ⟨(blockIndex 19), (blockIndex 317), ByShape.mark19, ByShape.mark317, ByShape.template275, [
       (EN.Certificate.SharedKeys.v27207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30248,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1165)]⟩,
     ⟨(blockIndex 19), (blockIndex 318), ByShape.mark19, ByShape.mark318, ByShape.template275, [
       (EN.Certificate.SharedKeys.v27216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove498),
       (EN.Certificate.SharedKeys.v30256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1164)]⟩,
     ⟨(blockIndex 19), (blockIndex 319), ByShape.mark19, ByShape.mark319, ByShape.template275, [
       (EN.Certificate.SharedKeys.v27217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1165)]⟩,
     ⟨(blockIndex 19), (blockIndex 320), ByShape.mark19, ByShape.mark320, ByShape.template275, [
       (EN.Certificate.SharedKeys.v27236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove498),
       (EN.Certificate.SharedKeys.v30263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1164)]⟩,
     ⟨(blockIndex 19), (blockIndex 321), ByShape.mark19, ByShape.mark321, ByShape.template275, [
       (EN.Certificate.SharedKeys.v27237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove498),
       (EN.Certificate.SharedKeys.v30264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1164)]⟩,
     ⟨(blockIndex 19), (blockIndex 322), ByShape.mark19, ByShape.mark322, ByShape.template275, [
       (EN.Certificate.SharedKeys.v27228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove498),
       (EN.Certificate.SharedKeys.v30247,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1166)]⟩,
     ⟨(blockIndex 19), (blockIndex 323), ByShape.mark19, ByShape.mark323, ByShape.template275, [
       (EN.Certificate.SharedKeys.v27238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove498),
       (EN.Certificate.SharedKeys.v30265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1164)]⟩,
     ⟨(blockIndex 19), (blockIndex 324), ByShape.mark19, ByShape.mark324, ByShape.template275, [
       (EN.Certificate.SharedKeys.v27229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30248,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1167)]⟩,
     ⟨(blockIndex 19), (blockIndex 325), ByShape.mark19, ByShape.mark325, ByShape.template275, [
       (EN.Certificate.SharedKeys.v27233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove498),
       (EN.Certificate.SharedKeys.v30256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1166)]⟩,
     ⟨(blockIndex 19), (blockIndex 326), ByShape.mark19, ByShape.mark326, ByShape.template275, [
       (EN.Certificate.SharedKeys.v27234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove499),
       (EN.Certificate.SharedKeys.v30257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1167)]⟩,
     ⟨(blockIndex 19), (blockIndex 327), ByShape.mark19, ByShape.mark327, ByShape.template276, [
       (EN.Certificate.SharedKeys.v27257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1168)]⟩,
     ⟨(blockIndex 19), (blockIndex 328), ByShape.mark19, ByShape.mark328, ByShape.template276, [
       (EN.Certificate.SharedKeys.v27258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1169)]⟩,
     ⟨(blockIndex 19), (blockIndex 329), ByShape.mark19, ByShape.mark329, ByShape.template276, [
       (EN.Certificate.SharedKeys.v27267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1168)]⟩,
     ⟨(blockIndex 19), (blockIndex 330), ByShape.mark19, ByShape.mark330, ByShape.template276, [
       (EN.Certificate.SharedKeys.v27268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1169)]⟩,
     ⟨(blockIndex 19), (blockIndex 331), ByShape.mark19, ByShape.mark331, ByShape.template276, [
       (EN.Certificate.SharedKeys.v27246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1168)]⟩,
     ⟨(blockIndex 19), (blockIndex 332), ByShape.mark19, ByShape.mark332, ByShape.template276, [
       (EN.Certificate.SharedKeys.v27287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1168)]⟩,
     ⟨(blockIndex 19), (blockIndex 333), ByShape.mark19, ByShape.mark333, ByShape.template276, [
       (EN.Certificate.SharedKeys.v27288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1168)]⟩,
     ⟨(blockIndex 19), (blockIndex 334), ByShape.mark19, ByShape.mark334, ByShape.template276, [
       (EN.Certificate.SharedKeys.v27279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1170)]⟩,
     ⟨(blockIndex 19), (blockIndex 335), ByShape.mark19, ByShape.mark335, ByShape.template276, [
       (EN.Certificate.SharedKeys.v27289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1168)]⟩,
     ⟨(blockIndex 19), (blockIndex 336), ByShape.mark19, ByShape.mark336, ByShape.template276, [
       (EN.Certificate.SharedKeys.v27280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1171)]⟩,
     ⟨(blockIndex 19), (blockIndex 337), ByShape.mark19, ByShape.mark337, ByShape.template276, [
       (EN.Certificate.SharedKeys.v27284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove500),
       (EN.Certificate.SharedKeys.v30292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1170)]⟩,
     ⟨(blockIndex 19), (blockIndex 338), ByShape.mark19, ByShape.mark338, ByShape.template276, [
       (EN.Certificate.SharedKeys.v27285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove501),
       (EN.Certificate.SharedKeys.v30293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1171)]⟩,
     ⟨(blockIndex 22), (blockIndex 22), ByShape.mark22, ByShape.mark22, ByShape.template446, [
       (EN.Certificate.SharedKeys.v02799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 23), ByShape.mark22, ByShape.mark23, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 22), (blockIndex 24), ByShape.mark22, ByShape.mark24, ByShape.template446, [
       (EN.Certificate.SharedKeys.v02813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 22), (blockIndex 25), ByShape.mark22, ByShape.mark25, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3616
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3648


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 26), ByShape.mark22, ByShape.mark26, ByShape.template446, [
      (EN.Certificate.SharedKeys.v02833,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 27), ByShape.mark22, ByShape.mark27, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 22), (blockIndex 28), ByShape.mark22, ByShape.mark28, ByShape.template446, [
       (EN.Certificate.SharedKeys.v02854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 29), ByShape.mark22, ByShape.mark29, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06451,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 22), (blockIndex 30), ByShape.mark22, ByShape.mark30, ByShape.template446, [
       (EN.Certificate.SharedKeys.v02875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 31), ByShape.mark22, ByShape.mark31, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06416,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 22), (blockIndex 32), ByShape.mark22, ByShape.mark32, ByShape.template446, [
       (EN.Certificate.SharedKeys.v02896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 33), ByShape.mark22, ByShape.mark33, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 22), (blockIndex 34), ByShape.mark22, ByShape.mark34, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06430,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 22), (blockIndex 35), ByShape.mark22, ByShape.mark35, ByShape.template446, [
       (EN.Certificate.SharedKeys.v02917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 36), ByShape.mark22, ByShape.mark36, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06458,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 22), (blockIndex 37), ByShape.mark22, ByShape.mark37, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 22), (blockIndex 38), ByShape.mark22, ByShape.mark38, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 22), (blockIndex 39), ByShape.mark22, ByShape.mark39, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 22), (blockIndex 40), ByShape.mark22, ByShape.mark40, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 22), (blockIndex 41), ByShape.mark22, ByShape.mark41, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 22), (blockIndex 42), ByShape.mark22, ByShape.mark42, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 22), (blockIndex 43), ByShape.mark22, ByShape.mark43, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 22), (blockIndex 44), ByShape.mark22, ByShape.mark44, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 22), (blockIndex 45), ByShape.mark22, ByShape.mark45, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 22), (blockIndex 46), ByShape.mark22, ByShape.mark46, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 47), ByShape.mark22, ByShape.mark47, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 22), (blockIndex 48), ByShape.mark22, ByShape.mark48, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 22), (blockIndex 49), ByShape.mark22, ByShape.mark49, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 22), (blockIndex 50), ByShape.mark22, ByShape.mark50, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02832,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 51), ByShape.mark22, ByShape.mark51, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 22), (blockIndex 52), ByShape.mark22, ByShape.mark52, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 53), ByShape.mark22, ByShape.mark53, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 22), (blockIndex 54), ByShape.mark22, ByShape.mark54, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 55), ByShape.mark22, ByShape.mark55, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 22), (blockIndex 56), ByShape.mark22, ByShape.mark56, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 57), ByShape.mark22, ByShape.mark57, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3648
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3680


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 58), ByShape.mark22, ByShape.mark58, ByShape.template449, [
      (EN.Certificate.SharedKeys.v02916,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 59), ByShape.mark22, ByShape.mark59, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06526,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 22), (blockIndex 60), ByShape.mark22, ByShape.mark60, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06561,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 22), (blockIndex 61), ByShape.mark22, ByShape.mark61, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 22), (blockIndex 62), ByShape.mark22, ByShape.mark62, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 22), (blockIndex 63), ByShape.mark22, ByShape.mark63, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 22), (blockIndex 64), ByShape.mark22, ByShape.mark64, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07920,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 22), (blockIndex 65), ByShape.mark22, ByShape.mark65, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 22), (blockIndex 66), ByShape.mark22, ByShape.mark66, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07933,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 22), (blockIndex 67), ByShape.mark22, ByShape.mark67, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07946,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 22), (blockIndex 68), ByShape.mark22, ByShape.mark68, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07940,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 22), (blockIndex 69), ByShape.mark22, ByShape.mark69, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07940,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 22), (blockIndex 70), ByShape.mark22, ByShape.mark70, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 22), (blockIndex 71), ByShape.mark22, ByShape.mark71, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 22), (blockIndex 72), ByShape.mark22, ByShape.mark72, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 22), (blockIndex 73), ByShape.mark22, ByShape.mark73, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 22), (blockIndex 74), ByShape.mark22, ByShape.mark74, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 22), (blockIndex 75), ByShape.mark22, ByShape.mark75, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10239,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 22), (blockIndex 76), ByShape.mark22, ByShape.mark76, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 22), (blockIndex 77), ByShape.mark22, ByShape.mark77, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 22), (blockIndex 78), ByShape.mark22, ByShape.mark78, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10245,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 22), (blockIndex 79), ByShape.mark22, ByShape.mark79, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 22), (blockIndex 80), ByShape.mark22, ByShape.mark80, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 22), (blockIndex 81), ByShape.mark22, ByShape.mark81, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 22), (blockIndex 82), ByShape.mark22, ByShape.mark82, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 22), (blockIndex 83), ByShape.mark22, ByShape.mark83, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 22), (blockIndex 84), ByShape.mark22, ByShape.mark84, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 22), (blockIndex 85), ByShape.mark22, ByShape.mark85, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 22), (blockIndex 86), ByShape.mark22, ByShape.mark86, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 22), (blockIndex 87), ByShape.mark22, ByShape.mark87, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 22), (blockIndex 88), ByShape.mark22, ByShape.mark88, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 22), (blockIndex 89), ByShape.mark22, ByShape.mark89, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3680
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3712


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 90), ByShape.mark22, ByShape.mark90, ByShape.template455, [
      (EN.Certificate.SharedKeys.v08807,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 22), (blockIndex 91), ByShape.mark22, ByShape.mark91, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 22), (blockIndex 92), ByShape.mark22, ByShape.mark92, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 22), (blockIndex 93), ByShape.mark22, ByShape.mark93, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 94), ByShape.mark22, ByShape.mark94, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 22), (blockIndex 95), ByShape.mark22, ByShape.mark95, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 96), ByShape.mark22, ByShape.mark96, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 22), (blockIndex 97), ByShape.mark22, ByShape.mark97, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 98), ByShape.mark22, ByShape.mark98, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08828,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 22), (blockIndex 99), ByShape.mark22, ByShape.mark99, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 100), ByShape.mark22, ByShape.mark100, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 22), (blockIndex 101), ByShape.mark22, ByShape.mark101, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 102), ByShape.mark22, ByShape.mark102, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 22), (blockIndex 103), ByShape.mark22, ByShape.mark103, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 22), (blockIndex 104), ByShape.mark22, ByShape.mark104, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 22), (blockIndex 105), ByShape.mark22, ByShape.mark105, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 22), (blockIndex 106), ByShape.mark22, ByShape.mark106, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 22), (blockIndex 107), ByShape.mark22, ByShape.mark107, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 22), (blockIndex 108), ByShape.mark22, ByShape.mark108, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 22), (blockIndex 109), ByShape.mark22, ByShape.mark109, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 22), (blockIndex 110), ByShape.mark22, ByShape.mark110, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 22), (blockIndex 111), ByShape.mark22, ByShape.mark111, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10103,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 22), (blockIndex 112), ByShape.mark22, ByShape.mark112, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 22), (blockIndex 113), ByShape.mark22, ByShape.mark113, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 22), (blockIndex 114), ByShape.mark22, ByShape.mark114, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 22), (blockIndex 115), ByShape.mark22, ByShape.mark115, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 22), (blockIndex 116), ByShape.mark22, ByShape.mark116, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10459,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 22), (blockIndex 117), ByShape.mark22, ByShape.mark117, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 22), (blockIndex 118), ByShape.mark22, ByShape.mark118, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10438,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 22), (blockIndex 119), ByShape.mark22, ByShape.mark119, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 22), (blockIndex 120), ByShape.mark22, ByShape.mark120, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 22), (blockIndex 121), ByShape.mark22, ByShape.mark121, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10473,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3712
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3744


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 122), ByShape.mark22, ByShape.mark122, ByShape.template458, [
      (EN.Certificate.SharedKeys.v11260,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 22), (blockIndex 123), ByShape.mark22, ByShape.mark123, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 22), (blockIndex 124), ByShape.mark22, ByShape.mark124, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 22), (blockIndex 125), ByShape.mark22, ByShape.mark125, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 22), (blockIndex 126), ByShape.mark22, ByShape.mark126, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 22), (blockIndex 127), ByShape.mark22, ByShape.mark127, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 22), (blockIndex 128), ByShape.mark22, ByShape.mark128, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 22), (blockIndex 129), ByShape.mark22, ByShape.mark129, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 22), (blockIndex 130), ByShape.mark22, ByShape.mark130, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 22), (blockIndex 131), ByShape.mark22, ByShape.mark131, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 22), (blockIndex 132), ByShape.mark22, ByShape.mark132, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 22), (blockIndex 133), ByShape.mark22, ByShape.mark133, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 22), (blockIndex 134), ByShape.mark22, ByShape.mark134, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 22), (blockIndex 135), ByShape.mark22, ByShape.mark135, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 22), (blockIndex 136), ByShape.mark22, ByShape.mark136, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 22), (blockIndex 137), ByShape.mark22, ByShape.mark137, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 22), (blockIndex 138), ByShape.mark22, ByShape.mark138, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 22), (blockIndex 139), ByShape.mark22, ByShape.mark139, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 22), (blockIndex 140), ByShape.mark22, ByShape.mark140, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 22), (blockIndex 141), ByShape.mark22, ByShape.mark141, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13143,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 22), (blockIndex 142), ByShape.mark22, ByShape.mark142, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 22), (blockIndex 143), ByShape.mark22, ByShape.mark143, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 22), (blockIndex 144), ByShape.mark22, ByShape.mark144, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 22), (blockIndex 145), ByShape.mark22, ByShape.mark145, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 22), (blockIndex 146), ByShape.mark22, ByShape.mark146, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 22), (blockIndex 147), ByShape.mark22, ByShape.mark147, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 22), (blockIndex 148), ByShape.mark22, ByShape.mark148, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 22), (blockIndex 149), ByShape.mark22, ByShape.mark149, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 22), (blockIndex 150), ByShape.mark22, ByShape.mark150, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 22), (blockIndex 151), ByShape.mark22, ByShape.mark151, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 22), (blockIndex 152), ByShape.mark22, ByShape.mark152, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13633,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 22), (blockIndex 153), ByShape.mark22, ByShape.mark153, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3744
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3776


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 154), ByShape.mark22, ByShape.mark154, ByShape.template461, [
      (EN.Certificate.SharedKeys.v13647,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 22), (blockIndex 155), ByShape.mark22, ByShape.mark155, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 22), (blockIndex 156), ByShape.mark22, ByShape.mark156, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 22), (blockIndex 157), ByShape.mark22, ByShape.mark157, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 22), (blockIndex 158), ByShape.mark22, ByShape.mark158, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 22), (blockIndex 159), ByShape.mark22, ByShape.mark159, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13654,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 22), (blockIndex 160), ByShape.mark22, ByShape.mark160, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13660,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 22), (blockIndex 161), ByShape.mark22, ByShape.mark161, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 162), ByShape.mark22, ByShape.mark162, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 163), ByShape.mark22, ByShape.mark163, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 164), ByShape.mark22, ByShape.mark164, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 165), ByShape.mark22, ByShape.mark165, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 22), (blockIndex 166), ByShape.mark22, ByShape.mark166, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 167), ByShape.mark22, ByShape.mark167, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 168), ByShape.mark22, ByShape.mark168, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 22), (blockIndex 169), ByShape.mark22, ByShape.mark169, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 170), ByShape.mark22, ByShape.mark170, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 171), ByShape.mark22, ByShape.mark171, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 22), (blockIndex 172), ByShape.mark22, ByShape.mark172, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 173), ByShape.mark22, ByShape.mark173, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 22), (blockIndex 174), ByShape.mark22, ByShape.mark174, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 22), (blockIndex 175), ByShape.mark22, ByShape.mark175, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 22), (blockIndex 176), ByShape.mark22, ByShape.mark176, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 177), ByShape.mark22, ByShape.mark177, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 22), (blockIndex 178), ByShape.mark22, ByShape.mark178, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 179), ByShape.mark22, ByShape.mark179, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 22), (blockIndex 180), ByShape.mark22, ByShape.mark180, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 181), ByShape.mark22, ByShape.mark181, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 22), (blockIndex 182), ByShape.mark22, ByShape.mark182, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 183), ByShape.mark22, ByShape.mark183, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 22), (blockIndex 184), ByShape.mark22, ByShape.mark184, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 185), ByShape.mark22, ByShape.mark185, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3776
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3808


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 186), ByShape.mark22, ByShape.mark186, ByShape.template464, [
      (EN.Certificate.SharedKeys.v08778,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 22), (blockIndex 187), ByShape.mark22, ByShape.mark187, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 22), (blockIndex 188), ByShape.mark22, ByShape.mark188, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 22), (blockIndex 189), ByShape.mark22, ByShape.mark189, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10120,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 22), (blockIndex 190), ByShape.mark22, ByShape.mark190, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 22), (blockIndex 191), ByShape.mark22, ByShape.mark191, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10120,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 22), (blockIndex 192), ByShape.mark22, ByShape.mark192, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10127,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 22), (blockIndex 193), ByShape.mark22, ByShape.mark193, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10127,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 22), (blockIndex 194), ByShape.mark22, ByShape.mark194, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10134,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 22), (blockIndex 195), ByShape.mark22, ByShape.mark195, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10134,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 22), (blockIndex 196), ByShape.mark22, ByShape.mark196, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 22), (blockIndex 197), ByShape.mark22, ByShape.mark197, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 22), (blockIndex 198), ByShape.mark22, ByShape.mark198, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 22), (blockIndex 199), ByShape.mark22, ByShape.mark199, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12654,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 22), (blockIndex 200), ByShape.mark22, ByShape.mark200, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12656,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 22), (blockIndex 201), ByShape.mark22, ByShape.mark201, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 22), (blockIndex 202), ByShape.mark22, ByShape.mark202, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12663,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 22), (blockIndex 203), ByShape.mark22, ByShape.mark203, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 22), (blockIndex 204), ByShape.mark22, ByShape.mark204, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 22), (blockIndex 205), ByShape.mark22, ByShape.mark205, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 22), (blockIndex 206), ByShape.mark22, ByShape.mark206, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 22), (blockIndex 207), ByShape.mark22, ByShape.mark207, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 22), (blockIndex 208), ByShape.mark22, ByShape.mark208, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 22), (blockIndex 209), ByShape.mark22, ByShape.mark209, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 22), (blockIndex 210), ByShape.mark22, ByShape.mark210, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 22), (blockIndex 211), ByShape.mark22, ByShape.mark211, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 22), (blockIndex 212), ByShape.mark22, ByShape.mark212, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 22), (blockIndex 213), ByShape.mark22, ByShape.mark213, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 22), (blockIndex 214), ByShape.mark22, ByShape.mark214, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 22), (blockIndex 215), ByShape.mark22, ByShape.mark215, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10659,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 22), (blockIndex 216), ByShape.mark22, ByShape.mark216, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 22), (blockIndex 217), ByShape.mark22, ByShape.mark217, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10666,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3808
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3840


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 218), ByShape.mark22, ByShape.mark218, ByShape.template468, [
      (EN.Certificate.SharedKeys.v10631,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 22), (blockIndex 219), ByShape.mark22, ByShape.mark219, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10505,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 22), (blockIndex 220), ByShape.mark22, ByShape.mark220, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 22), (blockIndex 221), ByShape.mark22, ByShape.mark221, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 22), (blockIndex 222), ByShape.mark22, ByShape.mark222, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10554,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 22), (blockIndex 223), ByShape.mark22, ByShape.mark223, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 22), (blockIndex 224), ByShape.mark22, ByShape.mark224, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 22), (blockIndex 225), ByShape.mark22, ByShape.mark225, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 22), (blockIndex 226), ByShape.mark22, ByShape.mark226, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 22), (blockIndex 227), ByShape.mark22, ByShape.mark227, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 22), (blockIndex 228), ByShape.mark22, ByShape.mark228, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 22), (blockIndex 229), ByShape.mark22, ByShape.mark229, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 22), (blockIndex 230), ByShape.mark22, ByShape.mark230, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 22), (blockIndex 231), ByShape.mark22, ByShape.mark231, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 22), (blockIndex 232), ByShape.mark22, ByShape.mark232, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 22), (blockIndex 233), ByShape.mark22, ByShape.mark233, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11391,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 22), (blockIndex 234), ByShape.mark22, ByShape.mark234, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13665,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 22), (blockIndex 235), ByShape.mark22, ByShape.mark235, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 22), (blockIndex 236), ByShape.mark22, ByShape.mark236, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 22), (blockIndex 237), ByShape.mark22, ByShape.mark237, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13672,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 22), (blockIndex 238), ByShape.mark22, ByShape.mark238, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 22), (blockIndex 239), ByShape.mark22, ByShape.mark239, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13712,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 22), (blockIndex 240), ByShape.mark22, ByShape.mark240, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 22), (blockIndex 241), ByShape.mark22, ByShape.mark241, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 22), (blockIndex 242), ByShape.mark22, ByShape.mark242, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 22), (blockIndex 243), ByShape.mark22, ByShape.mark243, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13719,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 22), (blockIndex 244), ByShape.mark22, ByShape.mark244, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 22), (blockIndex 245), ByShape.mark22, ByShape.mark245, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 22), (blockIndex 246), ByShape.mark22, ByShape.mark246, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14126,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 22), (blockIndex 247), ByShape.mark22, ByShape.mark247, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 22), (blockIndex 248), ByShape.mark22, ByShape.mark248, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 22), (blockIndex 249), ByShape.mark22, ByShape.mark249, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3840
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3872


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 250), ByShape.mark22, ByShape.mark250, ByShape.template471, [
      (EN.Certificate.SharedKeys.v14161,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 22), (blockIndex 251), ByShape.mark22, ByShape.mark251, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 22), (blockIndex 252), ByShape.mark22, ByShape.mark252, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 22), (blockIndex 253), ByShape.mark22, ByShape.mark253, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14140,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 22), (blockIndex 254), ByShape.mark22, ByShape.mark254, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 22), (blockIndex 255), ByShape.mark22, ByShape.mark255, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 22), (blockIndex 256), ByShape.mark22, ByShape.mark256, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 22), (blockIndex 257), ByShape.mark22, ByShape.mark257, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13501,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 22), (blockIndex 258), ByShape.mark22, ByShape.mark258, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13507,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 22), (blockIndex 259), ByShape.mark22, ByShape.mark259, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 22), (blockIndex 260), ByShape.mark22, ByShape.mark260, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13554,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 22), (blockIndex 261), ByShape.mark22, ByShape.mark261, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13548,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 22), (blockIndex 262), ByShape.mark22, ByShape.mark262, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 22), (blockIndex 263), ByShape.mark22, ByShape.mark263, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 22), (blockIndex 264), ByShape.mark22, ByShape.mark264, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 22), (blockIndex 265), ByShape.mark22, ByShape.mark265, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 22), (blockIndex 266), ByShape.mark22, ByShape.mark266, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 22), (blockIndex 267), ByShape.mark22, ByShape.mark267, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 22), (blockIndex 268), ByShape.mark22, ByShape.mark268, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 22), (blockIndex 269), ByShape.mark22, ByShape.mark269, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 22), (blockIndex 270), ByShape.mark22, ByShape.mark270, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 22), (blockIndex 271), ByShape.mark22, ByShape.mark271, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 22), (blockIndex 272), ByShape.mark22, ByShape.mark272, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 22), (blockIndex 273), ByShape.mark22, ByShape.mark273, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 22), (blockIndex 274), ByShape.mark22, ByShape.mark274, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 22), (blockIndex 275), ByShape.mark22, ByShape.mark275, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 22), (blockIndex 276), ByShape.mark22, ByShape.mark276, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 22), (blockIndex 277), ByShape.mark22, ByShape.mark277, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 22), (blockIndex 278), ByShape.mark22, ByShape.mark278, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 22), (blockIndex 279), ByShape.mark22, ByShape.mark279, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 22), (blockIndex 280), ByShape.mark22, ByShape.mark280, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 22), (blockIndex 281), ByShape.mark22, ByShape.mark281, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14719,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3872
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3904


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 282), ByShape.mark22, ByShape.mark282, ByShape.template474, [
      (EN.Certificate.SharedKeys.v14712,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 22), (blockIndex 283), ByShape.mark22, ByShape.mark283, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 22), (blockIndex 284), ByShape.mark22, ByShape.mark284, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 22), (blockIndex 285), ByShape.mark22, ByShape.mark285, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 22), (blockIndex 286), ByShape.mark22, ByShape.mark286, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 22), (blockIndex 287), ByShape.mark22, ByShape.mark287, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14911,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 22), (blockIndex 288), ByShape.mark22, ByShape.mark288, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 22), (blockIndex 289), ByShape.mark22, ByShape.mark289, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 22), (blockIndex 290), ByShape.mark22, ByShape.mark290, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14932,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 22), (blockIndex 291), ByShape.mark22, ByShape.mark291, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 22), (blockIndex 292), ByShape.mark22, ByShape.mark292, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14953,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 22), (blockIndex 293), ByShape.mark22, ByShape.mark293, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14939,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 22), (blockIndex 294), ByShape.mark22, ByShape.mark294, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14946,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 22), (blockIndex 295), ByShape.mark22, ByShape.mark295, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 22), (blockIndex 296), ByShape.mark22, ByShape.mark296, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 22), (blockIndex 297), ByShape.mark22, ByShape.mark297, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 22), (blockIndex 298), ByShape.mark22, ByShape.mark298, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 22), (blockIndex 299), ByShape.mark22, ByShape.mark299, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 22), (blockIndex 300), ByShape.mark22, ByShape.mark300, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 22), (blockIndex 301), ByShape.mark22, ByShape.mark301, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 22), (blockIndex 302), ByShape.mark22, ByShape.mark302, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 22), (blockIndex 303), ByShape.mark22, ByShape.mark303, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 22), (blockIndex 304), ByShape.mark22, ByShape.mark304, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 22), (blockIndex 305), ByShape.mark22, ByShape.mark305, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 22), (blockIndex 306), ByShape.mark22, ByShape.mark306, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 22), (blockIndex 307), ByShape.mark22, ByShape.mark307, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 22), (blockIndex 308), ByShape.mark22, ByShape.mark308, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 22), (blockIndex 309), ByShape.mark22, ByShape.mark309, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 22), (blockIndex 310), ByShape.mark22, ByShape.mark310, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 22), (blockIndex 311), ByShape.mark22, ByShape.mark311, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 22), (blockIndex 312), ByShape.mark22, ByShape.mark312, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15005,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 22), (blockIndex 313), ByShape.mark22, ByShape.mark313, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14977,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3904
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3936


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 314), ByShape.mark22, ByShape.mark314, ByShape.template477, [
      (EN.Certificate.SharedKeys.v14991,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 22), (blockIndex 315), ByShape.mark22, ByShape.mark315, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 22), (blockIndex 316), ByShape.mark22, ByShape.mark316, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15130,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 22), (blockIndex 317), ByShape.mark22, ByShape.mark317, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15135,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 22), (blockIndex 318), ByShape.mark22, ByShape.mark318, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 22), (blockIndex 319), ByShape.mark22, ByShape.mark319, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 22), (blockIndex 320), ByShape.mark22, ByShape.mark320, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 22), (blockIndex 321), ByShape.mark22, ByShape.mark321, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 22), (blockIndex 322), ByShape.mark22, ByShape.mark322, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 22), (blockIndex 323), ByShape.mark22, ByShape.mark323, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 22), (blockIndex 324), ByShape.mark22, ByShape.mark324, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 22), (blockIndex 325), ByShape.mark22, ByShape.mark325, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 22), (blockIndex 326), ByShape.mark22, ByShape.mark326, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 22), (blockIndex 327), ByShape.mark22, ByShape.mark327, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 22), (blockIndex 328), ByShape.mark22, ByShape.mark328, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 22), (blockIndex 329), ByShape.mark22, ByShape.mark329, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 22), (blockIndex 330), ByShape.mark22, ByShape.mark330, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 22), (blockIndex 331), ByShape.mark22, ByShape.mark331, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 22), (blockIndex 332), ByShape.mark22, ByShape.mark332, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 22), (blockIndex 333), ByShape.mark22, ByShape.mark333, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 22), (blockIndex 334), ByShape.mark22, ByShape.mark334, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 22), (blockIndex 335), ByShape.mark22, ByShape.mark335, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 22), (blockIndex 336), ByShape.mark22, ByShape.mark336, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 22), (blockIndex 337), ByShape.mark22, ByShape.mark337, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 22), (blockIndex 338), ByShape.mark22, ByShape.mark338, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 23), (blockIndex 23), ByShape.mark23, ByShape.mark23, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 23), (blockIndex 24), ByShape.mark23, ByShape.mark24, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 25), ByShape.mark23, ByShape.mark25, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 23), (blockIndex 26), ByShape.mark23, ByShape.mark26, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 27), ByShape.mark23, ByShape.mark27, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 23), (blockIndex 28), ByShape.mark23, ByShape.mark28, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06451,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 29), ByShape.mark23, ByShape.mark29, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3936
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives3968


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 30), ByShape.mark23, ByShape.mark30, ByShape.template481, [
      (EN.Certificate.SharedKeys.v06416,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 31), ByShape.mark23, ByShape.mark31, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16580,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 23), (blockIndex 32), ByShape.mark23, ByShape.mark32, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 33), ByShape.mark23, ByShape.mark33, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 23), (blockIndex 34), ByShape.mark23, ByShape.mark34, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove80),
       (EN.Certificate.SharedKeys.v25193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 23), (blockIndex 35), ByShape.mark23, ByShape.mark35, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06458,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 36), ByShape.mark23, ByShape.mark36, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 23), (blockIndex 37), ByShape.mark23, ByShape.mark37, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 23), (blockIndex 38), ByShape.mark23, ByShape.mark38, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 23), (blockIndex 39), ByShape.mark23, ByShape.mark39, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25395,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 23), (blockIndex 40), ByShape.mark23, ByShape.mark40, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 23), (blockIndex 41), ByShape.mark23, ByShape.mark41, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove82),
       (EN.Certificate.SharedKeys.v25394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 23), (blockIndex 42), ByShape.mark23, ByShape.mark42, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 23), (blockIndex 43), ByShape.mark23, ByShape.mark43, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 23), (blockIndex 44), ByShape.mark23, ByShape.mark44, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove82),
       (EN.Certificate.SharedKeys.v25393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 23), (blockIndex 45), ByShape.mark23, ByShape.mark45, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25397,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 23), (blockIndex 46), ByShape.mark23, ByShape.mark46, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 47), ByShape.mark23, ByShape.mark47, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 23), (blockIndex 48), ByShape.mark23, ByShape.mark48, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 49), ByShape.mark23, ByShape.mark49, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 23), (blockIndex 50), ByShape.mark23, ByShape.mark50, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 51), ByShape.mark23, ByShape.mark51, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 23), (blockIndex 52), ByShape.mark23, ByShape.mark52, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 53), ByShape.mark23, ByShape.mark53, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 23), (blockIndex 54), ByShape.mark23, ByShape.mark54, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 55), ByShape.mark23, ByShape.mark55, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 23), (blockIndex 56), ByShape.mark23, ByShape.mark56, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 57), ByShape.mark23, ByShape.mark57, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 23), (blockIndex 58), ByShape.mark23, ByShape.mark58, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 59), ByShape.mark23, ByShape.mark59, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 23), (blockIndex 60), ByShape.mark23, ByShape.mark60, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18416,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 23), (blockIndex 61), ByShape.mark23, ByShape.mark61, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives3968
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4000


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 62), ByShape.mark23, ByShape.mark62, ByShape.template485, [
      (EN.Certificate.SharedKeys.v19470,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
      (EN.Certificate.SharedKeys.v27869,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 23), (blockIndex 63), ByShape.mark23, ByShape.mark63, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19471,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 23), (blockIndex 64), ByShape.mark23, ByShape.mark64, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 23), (blockIndex 65), ByShape.mark23, ByShape.mark65, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19471,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 23), (blockIndex 66), ByShape.mark23, ByShape.mark66, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19467,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 23), (blockIndex 67), ByShape.mark23, ByShape.mark67, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19468,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 23), (blockIndex 68), ByShape.mark23, ByShape.mark68, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19473,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 23), (blockIndex 69), ByShape.mark23, ByShape.mark69, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19473,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 23), (blockIndex 70), ByShape.mark23, ByShape.mark70, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 23), (blockIndex 71), ByShape.mark23, ByShape.mark71, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 23), (blockIndex 72), ByShape.mark23, ByShape.mark72, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 23), (blockIndex 73), ByShape.mark23, ByShape.mark73, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 23), (blockIndex 74), ByShape.mark23, ByShape.mark74, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 23), (blockIndex 75), ByShape.mark23, ByShape.mark75, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 23), (blockIndex 76), ByShape.mark23, ByShape.mark76, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 23), (blockIndex 77), ByShape.mark23, ByShape.mark77, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 23), (blockIndex 78), ByShape.mark23, ByShape.mark78, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 23), (blockIndex 79), ByShape.mark23, ByShape.mark79, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19660,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 23), (blockIndex 80), ByShape.mark23, ByShape.mark80, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19665,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 23), (blockIndex 81), ByShape.mark23, ByShape.mark81, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 23), (blockIndex 82), ByShape.mark23, ByShape.mark82, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 23), (blockIndex 83), ByShape.mark23, ByShape.mark83, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19666,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 23), (blockIndex 84), ByShape.mark23, ByShape.mark84, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 23), (blockIndex 85), ByShape.mark23, ByShape.mark85, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19663,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 23), (blockIndex 86), ByShape.mark23, ByShape.mark86, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19662,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 23), (blockIndex 87), ByShape.mark23, ByShape.mark87, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 23), (blockIndex 88), ByShape.mark23, ByShape.mark88, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 23), (blockIndex 89), ByShape.mark23, ByShape.mark89, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 90), ByShape.mark23, ByShape.mark90, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18512,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 23), (blockIndex 91), ByShape.mark23, ByShape.mark91, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06434,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 92), ByShape.mark23, ByShape.mark92, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18519,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 23), (blockIndex 93), ByShape.mark23, ByShape.mark93, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06441,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4000
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4032


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 94), ByShape.mark23, ByShape.mark94, ByShape.template489, [
      (EN.Certificate.SharedKeys.v18516,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
      (EN.Certificate.SharedKeys.v28482,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 23), (blockIndex 95), ByShape.mark23, ByShape.mark95, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06448,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 96), ByShape.mark23, ByShape.mark96, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18520,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 23), (blockIndex 97), ByShape.mark23, ByShape.mark97, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 98), ByShape.mark23, ByShape.mark98, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18513,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 23), (blockIndex 99), ByShape.mark23, ByShape.mark99, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 100), ByShape.mark23, ByShape.mark100, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18514,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28481,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 23), (blockIndex 101), ByShape.mark23, ByShape.mark101, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06455,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 102), ByShape.mark23, ByShape.mark102, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18517,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28487,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 23), (blockIndex 103), ByShape.mark23, ByShape.mark103, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18518,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28485,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 23), (blockIndex 104), ByShape.mark23, ByShape.mark104, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19550,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29137,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 23), (blockIndex 105), ByShape.mark23, ByShape.mark105, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29143,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 23), (blockIndex 106), ByShape.mark23, ByShape.mark106, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19554,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 23), (blockIndex 107), ByShape.mark23, ByShape.mark107, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19557,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29144,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 23), (blockIndex 108), ByShape.mark23, ByShape.mark108, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19556,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29141,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 23), (blockIndex 109), ByShape.mark23, ByShape.mark109, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19551,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29138,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 23), (blockIndex 110), ByShape.mark23, ByShape.mark110, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19552,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29140,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 23), (blockIndex 111), ByShape.mark23, ByShape.mark111, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19558,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 23), (blockIndex 112), ByShape.mark23, ByShape.mark112, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19559,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 23), (blockIndex 113), ByShape.mark23, ByShape.mark113, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 23), (blockIndex 114), ByShape.mark23, ByShape.mark114, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 23), (blockIndex 115), ByShape.mark23, ByShape.mark115, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18741,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 23), (blockIndex 116), ByShape.mark23, ByShape.mark116, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 23), (blockIndex 117), ByShape.mark23, ByShape.mark117, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 23), (blockIndex 118), ByShape.mark23, ByShape.mark118, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 23), (blockIndex 119), ByShape.mark23, ByShape.mark119, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 23), (blockIndex 120), ByShape.mark23, ByShape.mark120, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 23), (blockIndex 121), ByShape.mark23, ByShape.mark121, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 23), (blockIndex 122), ByShape.mark23, ByShape.mark122, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 23), (blockIndex 123), ByShape.mark23, ByShape.mark123, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 23), (blockIndex 124), ByShape.mark23, ByShape.mark124, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 23), (blockIndex 125), ByShape.mark23, ByShape.mark125, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4032
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4064


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 126), ByShape.mark23, ByShape.mark126, ByShape.template492, [
      (EN.Certificate.SharedKeys.v19765,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove152),
      (EN.Certificate.SharedKeys.v29274,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 23), (blockIndex 127), ByShape.mark23, ByShape.mark127, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 23), (blockIndex 128), ByShape.mark23, ByShape.mark128, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19762,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 23), (blockIndex 129), ByShape.mark23, ByShape.mark129, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v29270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 23), (blockIndex 130), ByShape.mark23, ByShape.mark130, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 23), (blockIndex 131), ByShape.mark23, ByShape.mark131, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v29278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 23), (blockIndex 132), ByShape.mark23, ByShape.mark132, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 23), (blockIndex 133), ByShape.mark23, ByShape.mark133, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 23), (blockIndex 134), ByShape.mark23, ByShape.mark134, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 23), (blockIndex 135), ByShape.mark23, ByShape.mark135, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 23), (blockIndex 136), ByShape.mark23, ByShape.mark136, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 23), (blockIndex 137), ByShape.mark23, ByShape.mark137, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 23), (blockIndex 138), ByShape.mark23, ByShape.mark138, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 23), (blockIndex 139), ByShape.mark23, ByShape.mark139, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22762,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 23), (blockIndex 140), ByShape.mark23, ByShape.mark140, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22763,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 23), (blockIndex 141), ByShape.mark23, ByShape.mark141, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 23), (blockIndex 142), ByShape.mark23, ByShape.mark142, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 23), (blockIndex 143), ByShape.mark23, ByShape.mark143, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 23), (blockIndex 144), ByShape.mark23, ByShape.mark144, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 23), (blockIndex 145), ByShape.mark23, ByShape.mark145, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v31773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 23), (blockIndex 146), ByShape.mark23, ByShape.mark146, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 23), (blockIndex 147), ByShape.mark23, ByShape.mark147, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 23), (blockIndex 148), ByShape.mark23, ByShape.mark148, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 23), (blockIndex 149), ByShape.mark23, ByShape.mark149, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v31777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 23), (blockIndex 150), ByShape.mark23, ByShape.mark150, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 23), (blockIndex 151), ByShape.mark23, ByShape.mark151, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31473,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 23), (blockIndex 152), ByShape.mark23, ByShape.mark152, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 23), (blockIndex 153), ByShape.mark23, ByShape.mark153, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23016,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 23), (blockIndex 154), ByShape.mark23, ByShape.mark154, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31480,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 23), (blockIndex 155), ByShape.mark23, ByShape.mark155, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31475,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 23), (blockIndex 156), ByShape.mark23, ByShape.mark156, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31477,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 23), (blockIndex 157), ByShape.mark23, ByShape.mark157, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31474,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4064
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4096


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 158), ByShape.mark23, ByShape.mark158, ByShape.template495, [
      (EN.Certificate.SharedKeys.v23018,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
      (EN.Certificate.SharedKeys.v31484,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 23), (blockIndex 159), ByShape.mark23, ByShape.mark159, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31481,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 23), (blockIndex 160), ByShape.mark23, ByShape.mark160, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31482,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 23), (blockIndex 161), ByShape.mark23, ByShape.mark161, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 23), (blockIndex 162), ByShape.mark23, ByShape.mark162, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 23), (blockIndex 163), ByShape.mark23, ByShape.mark163, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 23), (blockIndex 164), ByShape.mark23, ByShape.mark164, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 23), (blockIndex 165), ByShape.mark23, ByShape.mark165, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v31852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 23), (blockIndex 166), ByShape.mark23, ByShape.mark166, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 23), (blockIndex 167), ByShape.mark23, ByShape.mark167, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 23), (blockIndex 168), ByShape.mark23, ByShape.mark168, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v31848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 23), (blockIndex 169), ByShape.mark23, ByShape.mark169, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 23), (blockIndex 170), ByShape.mark23, ByShape.mark170, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 23), (blockIndex 171), ByShape.mark23, ByShape.mark171, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v31857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 23), (blockIndex 172), ByShape.mark23, ByShape.mark172, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 173), ByShape.mark23, ByShape.mark173, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32210,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 23), (blockIndex 174), ByShape.mark23, ByShape.mark174, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06433,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 175), ByShape.mark23, ByShape.mark175, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 23), (blockIndex 176), ByShape.mark23, ByShape.mark176, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06440,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 177), ByShape.mark23, ByShape.mark177, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 23), (blockIndex 178), ByShape.mark23, ByShape.mark178, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 179), ByShape.mark23, ByShape.mark179, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 23), (blockIndex 180), ByShape.mark23, ByShape.mark180, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 181), ByShape.mark23, ByShape.mark181, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 23), (blockIndex 182), ByShape.mark23, ByShape.mark182, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 183), ByShape.mark23, ByShape.mark183, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32212,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 23), (blockIndex 184), ByShape.mark23, ByShape.mark184, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06454,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 185), ByShape.mark23, ByShape.mark185, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 23), (blockIndex 186), ByShape.mark23, ByShape.mark186, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32214,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 23), (blockIndex 187), ByShape.mark23, ByShape.mark187, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 23), (blockIndex 188), ByShape.mark23, ByShape.mark188, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24240,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 23), (blockIndex 189), ByShape.mark23, ByShape.mark189, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24241,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32716,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4096
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4128


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 190), ByShape.mark23, ByShape.mark190, ByShape.template499, [
      (EN.Certificate.SharedKeys.v24240,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
      (EN.Certificate.SharedKeys.v32717,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 23), (blockIndex 191), ByShape.mark23, ByShape.mark191, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24241,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32712,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 23), (blockIndex 192), ByShape.mark23, ByShape.mark192, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 23), (blockIndex 193), ByShape.mark23, ByShape.mark193, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32710,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 23), (blockIndex 194), ByShape.mark23, ByShape.mark194, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24242,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 23), (blockIndex 195), ByShape.mark23, ByShape.mark195, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24242,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 23), (blockIndex 196), ByShape.mark23, ByShape.mark196, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 23), (blockIndex 197), ByShape.mark23, ByShape.mark197, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 23), (blockIndex 198), ByShape.mark23, ByShape.mark198, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 23), (blockIndex 199), ByShape.mark23, ByShape.mark199, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 23), (blockIndex 200), ByShape.mark23, ByShape.mark200, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 23), (blockIndex 201), ByShape.mark23, ByShape.mark201, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 23), (blockIndex 202), ByShape.mark23, ByShape.mark202, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 23), (blockIndex 203), ByShape.mark23, ByShape.mark203, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 23), (blockIndex 204), ByShape.mark23, ByShape.mark204, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 23), (blockIndex 205), ByShape.mark23, ByShape.mark205, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 23), (blockIndex 206), ByShape.mark23, ByShape.mark206, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 23), (blockIndex 207), ByShape.mark23, ByShape.mark207, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 23), (blockIndex 208), ByShape.mark23, ByShape.mark208, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 23), (blockIndex 209), ByShape.mark23, ByShape.mark209, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v32790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 23), (blockIndex 210), ByShape.mark23, ByShape.mark210, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 23), (blockIndex 211), ByShape.mark23, ByShape.mark211, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 23), (blockIndex 212), ByShape.mark23, ByShape.mark212, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v32775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 23), (blockIndex 213), ByShape.mark23, ByShape.mark213, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 23), (blockIndex 214), ByShape.mark23, ByShape.mark214, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 23), (blockIndex 215), ByShape.mark23, ByShape.mark215, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 23), (blockIndex 216), ByShape.mark23, ByShape.mark216, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 23), (blockIndex 217), ByShape.mark23, ByShape.mark217, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 23), (blockIndex 218), ByShape.mark23, ByShape.mark218, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 23), (blockIndex 219), ByShape.mark23, ByShape.mark219, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 23), (blockIndex 220), ByShape.mark23, ByShape.mark220, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 23), (blockIndex 221), ByShape.mark23, ByShape.mark221, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4128
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4160


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 222), ByShape.mark23, ByShape.mark222, ByShape.template502, [
      (EN.Certificate.SharedKeys.v25797,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v33165,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 23), (blockIndex 223), ByShape.mark23, ByShape.mark223, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 23), (blockIndex 224), ByShape.mark23, ByShape.mark224, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 23), (blockIndex 225), ByShape.mark23, ByShape.mark225, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26656,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 23), (blockIndex 226), ByShape.mark23, ByShape.mark226, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26659,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 23), (blockIndex 227), ByShape.mark23, ByShape.mark227, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26658,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 23), (blockIndex 228), ByShape.mark23, ByShape.mark228, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26657,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 23), (blockIndex 229), ByShape.mark23, ByShape.mark229, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33832,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 23), (blockIndex 230), ByShape.mark23, ByShape.mark230, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26654,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 23), (blockIndex 231), ByShape.mark23, ByShape.mark231, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26661,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 23), (blockIndex 232), ByShape.mark23, ByShape.mark232, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26660,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 23), (blockIndex 233), ByShape.mark23, ByShape.mark233, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26662,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 23), (blockIndex 234), ByShape.mark23, ByShape.mark234, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25920,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33239,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 23), (blockIndex 235), ByShape.mark23, ByShape.mark235, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 23), (blockIndex 236), ByShape.mark23, ByShape.mark236, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33247,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 23), (blockIndex 237), ByShape.mark23, ByShape.mark237, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33248,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 23), (blockIndex 238), ByShape.mark23, ByShape.mark238, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33240,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 23), (blockIndex 239), ByShape.mark23, ByShape.mark239, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33241,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 23), (blockIndex 240), ByShape.mark23, ByShape.mark240, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 23), (blockIndex 241), ByShape.mark23, ByShape.mark241, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33249,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 23), (blockIndex 242), ByShape.mark23, ByShape.mark242, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33243,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 23), (blockIndex 243), ByShape.mark23, ByShape.mark243, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33244,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 23), (blockIndex 244), ByShape.mark23, ByShape.mark244, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 23), (blockIndex 245), ByShape.mark23, ByShape.mark245, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 23), (blockIndex 246), ByShape.mark23, ByShape.mark246, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 23), (blockIndex 247), ByShape.mark23, ByShape.mark247, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26912,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 23), (blockIndex 248), ByShape.mark23, ByShape.mark248, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26911,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 23), (blockIndex 249), ByShape.mark23, ByShape.mark249, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 23), (blockIndex 250), ByShape.mark23, ByShape.mark250, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 23), (blockIndex 251), ByShape.mark23, ByShape.mark251, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 23), (blockIndex 252), ByShape.mark23, ByShape.mark252, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 23), (blockIndex 253), ByShape.mark23, ByShape.mark253, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4160
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4192


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 254), ByShape.mark23, ByShape.mark254, ByShape.template505, [
      (EN.Certificate.SharedKeys.v26916,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
      (EN.Certificate.SharedKeys.v33892,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 23), (blockIndex 255), ByShape.mark23, ByShape.mark255, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 23), (blockIndex 256), ByShape.mark23, ByShape.mark256, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 23), (blockIndex 257), ByShape.mark23, ByShape.mark257, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 23), (blockIndex 258), ByShape.mark23, ByShape.mark258, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 23), (blockIndex 259), ByShape.mark23, ByShape.mark259, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 23), (blockIndex 260), ByShape.mark23, ByShape.mark260, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 23), (blockIndex 261), ByShape.mark23, ByShape.mark261, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 23), (blockIndex 262), ByShape.mark23, ByShape.mark262, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 23), (blockIndex 263), ByShape.mark23, ByShape.mark263, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 23), (blockIndex 264), ByShape.mark23, ByShape.mark264, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27014,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33932,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 23), (blockIndex 265), ByShape.mark23, ByShape.mark265, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33941,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 23), (blockIndex 266), ByShape.mark23, ByShape.mark266, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33940,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 23), (blockIndex 267), ByShape.mark23, ByShape.mark267, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33942,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 23), (blockIndex 268), ByShape.mark23, ByShape.mark268, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33936,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 23), (blockIndex 269), ByShape.mark23, ByShape.mark269, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33933,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 23), (blockIndex 270), ByShape.mark23, ByShape.mark270, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 23), (blockIndex 271), ByShape.mark23, ByShape.mark271, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33943,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 23), (blockIndex 272), ByShape.mark23, ByShape.mark272, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33937,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 23), (blockIndex 273), ByShape.mark23, ByShape.mark273, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33938,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 23), (blockIndex 274), ByShape.mark23, ByShape.mark274, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 23), (blockIndex 275), ByShape.mark23, ByShape.mark275, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33460,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 23), (blockIndex 276), ByShape.mark23, ByShape.mark276, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33459,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 23), (blockIndex 277), ByShape.mark23, ByShape.mark277, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33461,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 23), (blockIndex 278), ByShape.mark23, ByShape.mark278, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 23), (blockIndex 279), ByShape.mark23, ByShape.mark279, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33454,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 23), (blockIndex 280), ByShape.mark23, ByShape.mark280, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33441,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 23), (blockIndex 281), ByShape.mark23, ByShape.mark281, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33462,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 23), (blockIndex 282), ByShape.mark23, ByShape.mark282, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 23), (blockIndex 283), ByShape.mark23, ByShape.mark283, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 23), (blockIndex 284), ByShape.mark23, ByShape.mark284, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27118,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 23), (blockIndex 285), ByShape.mark23, ByShape.mark285, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27125,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4192
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4224


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 286), ByShape.mark23, ByShape.mark286, ByShape.template509, [
      (EN.Certificate.SharedKeys.v27124,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
      (EN.Certificate.SharedKeys.v33991,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 23), (blockIndex 287), ByShape.mark23, ByShape.mark287, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27126,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 23), (blockIndex 288), ByShape.mark23, ByShape.mark288, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27123,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33987,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 23), (blockIndex 289), ByShape.mark23, ByShape.mark289, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27120,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 23), (blockIndex 290), ByShape.mark23, ByShape.mark290, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 23), (blockIndex 291), ByShape.mark23, ByShape.mark291, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33976,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 23), (blockIndex 292), ByShape.mark23, ByShape.mark292, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27129,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 23), (blockIndex 293), ByShape.mark23, ByShape.mark293, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27127,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 23), (blockIndex 294), ByShape.mark23, ByShape.mark294, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 23), (blockIndex 295), ByShape.mark23, ByShape.mark295, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30519,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 23), (blockIndex 296), ByShape.mark23, ByShape.mark296, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30523,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 23), (blockIndex 297), ByShape.mark23, ByShape.mark297, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30524,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 23), (blockIndex 298), ByShape.mark23, ByShape.mark298, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30525,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 23), (blockIndex 299), ByShape.mark23, ByShape.mark299, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30520,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 23), (blockIndex 300), ByShape.mark23, ByShape.mark300, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30521,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 23), (blockIndex 301), ByShape.mark23, ByShape.mark301, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 23), (blockIndex 302), ByShape.mark23, ByShape.mark302, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30526,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 23), (blockIndex 303), ByShape.mark23, ByShape.mark303, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30527,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 23), (blockIndex 304), ByShape.mark23, ByShape.mark304, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30528,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 23), (blockIndex 305), ByShape.mark23, ByShape.mark305, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34250,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 23), (blockIndex 306), ByShape.mark23, ByShape.mark306, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34254,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 23), (blockIndex 307), ByShape.mark23, ByShape.mark307, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34255,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 23), (blockIndex 308), ByShape.mark23, ByShape.mark308, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 23), (blockIndex 309), ByShape.mark23, ByShape.mark309, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 23), (blockIndex 310), ByShape.mark23, ByShape.mark310, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34251,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 23), (blockIndex 311), ByShape.mark23, ByShape.mark311, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34252,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 23), (blockIndex 312), ByShape.mark23, ByShape.mark312, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 23), (blockIndex 313), ByShape.mark23, ByShape.mark313, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34212,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 23), (blockIndex 314), ByShape.mark23, ByShape.mark314, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 23), (blockIndex 315), ByShape.mark23, ByShape.mark315, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 23), (blockIndex 316), ByShape.mark23, ByShape.mark316, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 23), (blockIndex 317), ByShape.mark23, ByShape.mark317, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4224
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4256


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 318), ByShape.mark23, ByShape.mark318, ByShape.template512, [
      (EN.Certificate.SharedKeys.v30591,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
      (EN.Certificate.SharedKeys.v34164,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 23), (blockIndex 319), ByShape.mark23, ByShape.mark319, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 23), (blockIndex 320), ByShape.mark23, ByShape.mark320, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 23), (blockIndex 321), ByShape.mark23, ByShape.mark321, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 23), (blockIndex 322), ByShape.mark23, ByShape.mark322, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 23), (blockIndex 323), ByShape.mark23, ByShape.mark323, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 23), (blockIndex 324), ByShape.mark23, ByShape.mark324, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 23), (blockIndex 325), ByShape.mark23, ByShape.mark325, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34132,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 23), (blockIndex 326), ByShape.mark23, ByShape.mark326, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 23), (blockIndex 327), ByShape.mark23, ByShape.mark327, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 23), (blockIndex 328), ByShape.mark23, ByShape.mark328, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 23), (blockIndex 329), ByShape.mark23, ByShape.mark329, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31102,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 23), (blockIndex 330), ByShape.mark23, ByShape.mark330, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31103,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 23), (blockIndex 331), ByShape.mark23, ByShape.mark331, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 23), (blockIndex 332), ByShape.mark23, ByShape.mark332, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 23), (blockIndex 333), ByShape.mark23, ByShape.mark333, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 23), (blockIndex 334), ByShape.mark23, ByShape.mark334, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 23), (blockIndex 335), ByShape.mark23, ByShape.mark335, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31107,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 23), (blockIndex 336), ByShape.mark23, ByShape.mark336, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 23), (blockIndex 337), ByShape.mark23, ByShape.mark337, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 23), (blockIndex 338), ByShape.mark23, ByShape.mark338, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 24), (blockIndex 24), ByShape.mark24, ByShape.mark24, ByShape.template446, [
       (EN.Certificate.SharedKeys.v02794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 25), ByShape.mark24, ByShape.mark25, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 24), (blockIndex 26), ByShape.mark24, ByShape.mark26, ByShape.template446, [
       (EN.Certificate.SharedKeys.v02849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 27), ByShape.mark24, ByShape.mark27, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 24), (blockIndex 28), ByShape.mark24, ByShape.mark28, ByShape.template446, [
       (EN.Certificate.SharedKeys.v02828,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 29), ByShape.mark24, ByShape.mark29, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 24), (blockIndex 30), ByShape.mark24, ByShape.mark30, ByShape.template446, [
       (EN.Certificate.SharedKeys.v02870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 31), ByShape.mark24, ByShape.mark31, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06486,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 24), (blockIndex 32), ByShape.mark24, ByShape.mark32, ByShape.template446, [
       (EN.Certificate.SharedKeys.v02912,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 33), ByShape.mark24, ByShape.mark33, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06528,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 24), (blockIndex 34), ByShape.mark24, ByShape.mark34, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06563,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4256
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4288


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 35), ByShape.mark24, ByShape.mark35, ByShape.template446, [
      (EN.Certificate.SharedKeys.v02891,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 36), ByShape.mark24, ByShape.mark36, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 24), (blockIndex 37), ByShape.mark24, ByShape.mark37, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 24), (blockIndex 38), ByShape.mark24, ByShape.mark38, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 24), (blockIndex 39), ByShape.mark24, ByShape.mark39, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 24), (blockIndex 40), ByShape.mark24, ByShape.mark40, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 24), (blockIndex 41), ByShape.mark24, ByShape.mark41, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 24), (blockIndex 42), ByShape.mark24, ByShape.mark42, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 24), (blockIndex 43), ByShape.mark24, ByShape.mark43, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07941,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 24), (blockIndex 44), ByShape.mark24, ByShape.mark44, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07941,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 24), (blockIndex 45), ByShape.mark24, ByShape.mark45, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07947,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 24), (blockIndex 46), ByShape.mark24, ByShape.mark46, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 47), ByShape.mark24, ByShape.mark47, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 24), (blockIndex 48), ByShape.mark24, ByShape.mark48, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 49), ByShape.mark24, ByShape.mark49, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 24), (blockIndex 50), ByShape.mark24, ByShape.mark50, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 51), ByShape.mark24, ByShape.mark51, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 24), (blockIndex 52), ByShape.mark24, ByShape.mark52, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02832,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 53), ByShape.mark24, ByShape.mark53, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 24), (blockIndex 54), ByShape.mark24, ByShape.mark54, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 55), ByShape.mark24, ByShape.mark55, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 24), (blockIndex 56), ByShape.mark24, ByShape.mark56, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 57), ByShape.mark24, ByShape.mark57, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 24), (blockIndex 58), ByShape.mark24, ByShape.mark58, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 59), ByShape.mark24, ByShape.mark59, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 24), (blockIndex 60), ByShape.mark24, ByShape.mark60, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06428,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 24), (blockIndex 61), ByShape.mark24, ByShape.mark61, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 24), (blockIndex 62), ByShape.mark24, ByShape.mark62, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 24), (blockIndex 63), ByShape.mark24, ByShape.mark63, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 24), (blockIndex 64), ByShape.mark24, ByShape.mark64, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 24), (blockIndex 65), ByShape.mark24, ByShape.mark65, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 24), (blockIndex 66), ByShape.mark24, ByShape.mark66, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4288
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4320


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 67), ByShape.mark24, ByShape.mark67, ByShape.template451, [
      (EN.Certificate.SharedKeys.v07908,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 24), (blockIndex 68), ByShape.mark24, ByShape.mark68, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 24), (blockIndex 69), ByShape.mark24, ByShape.mark69, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 24), (blockIndex 70), ByShape.mark24, ByShape.mark70, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 24), (blockIndex 71), ByShape.mark24, ByShape.mark71, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 24), (blockIndex 72), ByShape.mark24, ByShape.mark72, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 24), (blockIndex 73), ByShape.mark24, ByShape.mark73, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 24), (blockIndex 74), ByShape.mark24, ByShape.mark74, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 24), (blockIndex 75), ByShape.mark24, ByShape.mark75, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10244,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 24), (blockIndex 76), ByShape.mark24, ByShape.mark76, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10244,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 24), (blockIndex 77), ByShape.mark24, ByShape.mark77, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 24), (blockIndex 78), ByShape.mark24, ByShape.mark78, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 24), (blockIndex 79), ByShape.mark24, ByShape.mark79, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 24), (blockIndex 80), ByShape.mark24, ByShape.mark80, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 24), (blockIndex 81), ByShape.mark24, ByShape.mark81, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 24), (blockIndex 82), ByShape.mark24, ByShape.mark82, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 24), (blockIndex 83), ByShape.mark24, ByShape.mark83, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 24), (blockIndex 84), ByShape.mark24, ByShape.mark84, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10763,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 24), (blockIndex 85), ByShape.mark24, ByShape.mark85, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 24), (blockIndex 86), ByShape.mark24, ByShape.mark86, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 24), (blockIndex 87), ByShape.mark24, ByShape.mark87, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 24), (blockIndex 88), ByShape.mark24, ByShape.mark88, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 24), (blockIndex 89), ByShape.mark24, ByShape.mark89, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 90), ByShape.mark24, ByShape.mark90, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 24), (blockIndex 91), ByShape.mark24, ByShape.mark91, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 92), ByShape.mark24, ByShape.mark92, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 24), (blockIndex 93), ByShape.mark24, ByShape.mark93, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 94), ByShape.mark24, ByShape.mark94, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 24), (blockIndex 95), ByShape.mark24, ByShape.mark95, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 96), ByShape.mark24, ByShape.mark96, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 24), (blockIndex 97), ByShape.mark24, ByShape.mark97, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 98), ByShape.mark24, ByShape.mark98, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4320
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives4352


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 99), ByShape.mark24, ByShape.mark99, ByShape.template454, [
      (EN.Certificate.SharedKeys.v02910,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 100), ByShape.mark24, ByShape.mark100, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 24), (blockIndex 101), ByShape.mark24, ByShape.mark101, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 102), ByShape.mark24, ByShape.mark102, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 24), (blockIndex 103), ByShape.mark24, ByShape.mark103, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 24), (blockIndex 104), ByShape.mark24, ByShape.mark104, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 24), (blockIndex 105), ByShape.mark24, ByShape.mark105, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 24), (blockIndex 106), ByShape.mark24, ByShape.mark106, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 24), (blockIndex 107), ByShape.mark24, ByShape.mark107, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 24), (blockIndex 108), ByShape.mark24, ByShape.mark108, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 24), (blockIndex 109), ByShape.mark24, ByShape.mark109, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10129,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 24), (blockIndex 110), ByShape.mark24, ByShape.mark110, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10136,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 24), (blockIndex 111), ByShape.mark24, ByShape.mark111, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 24), (blockIndex 112), ByShape.mark24, ByShape.mark112, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10135,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 24), (blockIndex 113), ByShape.mark24, ByShape.mark113, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 114), ByShape.mark24, ByShape.mark114, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10662,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 115), ByShape.mark24, ByShape.mark115, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 116), ByShape.mark24, ByShape.mark116, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 117), ByShape.mark24, ByShape.mark117, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10508,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 118), ByShape.mark24, ByShape.mark118, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 119), ByShape.mark24, ByShape.mark119, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10557,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 120), ByShape.mark24, ByShape.mark120, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 121), ByShape.mark24, ByShape.mark121, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 122), ByShape.mark24, ByShape.mark122, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 24), (blockIndex 123), ByShape.mark24, ByShape.mark123, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 24), (blockIndex 124), ByShape.mark24, ByShape.mark124, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 24), (blockIndex 125), ByShape.mark24, ByShape.mark125, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 24), (blockIndex 126), ByShape.mark24, ByShape.mark126, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 24), (blockIndex 127), ByShape.mark24, ByShape.mark127, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 24), (blockIndex 128), ByShape.mark24, ByShape.mark128, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 24), (blockIndex 129), ByShape.mark24, ByShape.mark129, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 24), (blockIndex 130), ByShape.mark24, ByShape.mark130, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives4352
end
end
end
