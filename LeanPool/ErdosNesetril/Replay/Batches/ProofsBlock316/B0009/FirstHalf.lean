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
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock316.B0009 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1728


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 243), ByShape.mark17, ByShape.mark243, ByShape.template168, [
      (EN.Certificate.SharedKeys.v20075,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
      (EN.Certificate.SharedKeys.v20514,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 17), (blockIndex 244), ByShape.mark17, ByShape.mark244, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20076,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20528,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 17), (blockIndex 246), ByShape.mark17, ByShape.mark246, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 17), (blockIndex 247), ByShape.mark17, ByShape.mark247, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 17), (blockIndex 248), ByShape.mark17, ByShape.mark248, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 17), (blockIndex 250), ByShape.mark17, ByShape.mark250, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 17), (blockIndex 251), ByShape.mark17, ByShape.mark251, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20365,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20554,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 17), (blockIndex 252), ByShape.mark17, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20562,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 17), (blockIndex 253), ByShape.mark17, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 17), (blockIndex 255), ByShape.mark17, ByShape.mark255, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20391,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20640,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 17), (blockIndex 256), ByShape.mark17, ByShape.mark256, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20392,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20641,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 17), (blockIndex 257), ByShape.mark17, ByShape.mark257, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 17), (blockIndex 259), ByShape.mark17, ByShape.mark259, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 17), (blockIndex 260), ByShape.mark17, ByShape.mark260, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 17), (blockIndex 261), ByShape.mark17, ByShape.mark261, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20394,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 17), (blockIndex 262), ByShape.mark17, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20395,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20620,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 17), (blockIndex 263), ByShape.mark17, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20396,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20634,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 18), (blockIndex 18), ByShape.mark18, ByShape.mark18, ByShape.template121, [
       (EN.Certificate.SharedKeys.v00882,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 19), ByShape.mark18, ByShape.mark19, ByShape.template122, [
       (EN.Certificate.SharedKeys.v04002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 18), (blockIndex 20), ByShape.mark18, ByShape.mark20, ByShape.template121, [
       (EN.Certificate.SharedKeys.v00913,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 21), ByShape.mark18, ByShape.mark21, ByShape.template122, [
       (EN.Certificate.SharedKeys.v04009,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 18), (blockIndex 24), ByShape.mark18, ByShape.mark24, ByShape.template121, [
       (EN.Certificate.SharedKeys.v00931,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 25), ByShape.mark18, ByShape.mark25, ByShape.template122, [
       (EN.Certificate.SharedKeys.v04015,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 18), (blockIndex 26), ByShape.mark18, ByShape.mark26, ByShape.template122, [
       (EN.Certificate.SharedKeys.v04021,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 18), (blockIndex 27), ByShape.mark18, ByShape.mark27, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04136,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 18), (blockIndex 28), ByShape.mark18, ByShape.mark28, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04154,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 18), (blockIndex 29), ByShape.mark18, ByShape.mark29, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 18), (blockIndex 31), ByShape.mark18, ByShape.mark31, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04159,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 18), (blockIndex 32), ByShape.mark18, ByShape.mark32, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04172,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 18), (blockIndex 33), ByShape.mark18, ByShape.mark33, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04178,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 18), (blockIndex 34), ByShape.mark18, ByShape.mark34, ByShape.template124, [
       (EN.Certificate.SharedKeys.v00899,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 18), (blockIndex 35), ByShape.mark18, ByShape.mark35, ByShape.template125, [
       (EN.Certificate.SharedKeys.v03976,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1728
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1760


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 38), ByShape.mark18, ByShape.mark38, ByShape.template124, [
      (EN.Certificate.SharedKeys.v00917,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 39), ByShape.mark18, ByShape.mark39, ByShape.template125, [
       (EN.Certificate.SharedKeys.v03983,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 18), (blockIndex 42), ByShape.mark18, ByShape.mark42, ByShape.template124, [
       (EN.Certificate.SharedKeys.v00934,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 43), ByShape.mark18, ByShape.mark43, ByShape.template125, [
       (EN.Certificate.SharedKeys.v03989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 18), (blockIndex 44), ByShape.mark18, ByShape.mark44, ByShape.template125, [
       (EN.Certificate.SharedKeys.v03995,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 18), (blockIndex 45), ByShape.mark18, ByShape.mark45, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04135,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 18), (blockIndex 46), ByShape.mark18, ByShape.mark46, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04129,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 18), (blockIndex 47), ByShape.mark18, ByShape.mark47, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04141,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 18), (blockIndex 49), ByShape.mark18, ByShape.mark49, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04134,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 18), (blockIndex 50), ByShape.mark18, ByShape.mark50, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04147,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 18), (blockIndex 51), ByShape.mark18, ByShape.mark51, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04146,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 18), (blockIndex 52), ByShape.mark18, ByShape.mark52, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 18), (blockIndex 53), ByShape.mark18, ByShape.mark53, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 18), (blockIndex 54), ByShape.mark18, ByShape.mark54, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 18), (blockIndex 56), ByShape.mark18, ByShape.mark56, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 18), (blockIndex 57), ByShape.mark18, ByShape.mark57, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 18), (blockIndex 58), ByShape.mark18, ByShape.mark58, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04587,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 18), (blockIndex 59), ByShape.mark18, ByShape.mark59, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 18), (blockIndex 60), ByShape.mark18, ByShape.mark60, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 18), (blockIndex 61), ByShape.mark18, ByShape.mark61, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 18), (blockIndex 63), ByShape.mark18, ByShape.mark63, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04649,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 18), (blockIndex 64), ByShape.mark18, ByShape.mark64, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04661,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 18), (blockIndex 65), ByShape.mark18, ByShape.mark65, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04666,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 18), (blockIndex 66), ByShape.mark18, ByShape.mark66, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04660,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 18), (blockIndex 67), ByShape.mark18, ByShape.mark67, ByShape.template129, [
       (EN.Certificate.SharedKeys.v00897,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 18), (blockIndex 68), ByShape.mark18, ByShape.mark68, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04792,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 18), (blockIndex 69), ByShape.mark18, ByShape.mark69, ByShape.template129, [
       (EN.Certificate.SharedKeys.v00881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 18), (blockIndex 70), ByShape.mark18, ByShape.mark70, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 18), (blockIndex 71), ByShape.mark18, ByShape.mark71, ByShape.template129, [
       (EN.Certificate.SharedKeys.v00912,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 72), ByShape.mark18, ByShape.mark72, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04760,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 18), (blockIndex 73), ByShape.mark18, ByShape.mark73, ByShape.template129, [
       (EN.Certificate.SharedKeys.v00911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 18), (blockIndex 74), ByShape.mark18, ByShape.mark74, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove37)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1760
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1792


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 75), ByShape.mark18, ByShape.mark75, ByShape.template129, [
      (EN.Certificate.SharedKeys.v00930,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 18), (blockIndex 76), ByShape.mark18, ByShape.mark76, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 18), (blockIndex 77), ByShape.mark18, ByShape.mark77, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 18), (blockIndex 78), ByShape.mark18, ByShape.mark78, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 18), (blockIndex 79), ByShape.mark18, ByShape.mark79, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04854,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 18), (blockIndex 80), ByShape.mark18, ByShape.mark80, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04860,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 18), (blockIndex 81), ByShape.mark18, ByShape.mark81, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 18), (blockIndex 82), ByShape.mark18, ByShape.mark82, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04860,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 18), (blockIndex 83), ByShape.mark18, ByShape.mark83, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04876,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 18), (blockIndex 84), ByShape.mark18, ByShape.mark84, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04882,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 18), (blockIndex 85), ByShape.mark18, ByShape.mark85, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05509,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 18), (blockIndex 86), ByShape.mark18, ByShape.mark86, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05586,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 18), (blockIndex 87), ByShape.mark18, ByShape.mark87, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05551,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 18), (blockIndex 88), ByShape.mark18, ByShape.mark88, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 18), (blockIndex 89), ByShape.mark18, ByShape.mark89, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 18), (blockIndex 90), ByShape.mark18, ByShape.mark90, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 18), (blockIndex 91), ByShape.mark18, ByShape.mark91, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 18), (blockIndex 92), ByShape.mark18, ByShape.mark92, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 18), (blockIndex 93), ByShape.mark18, ByShape.mark93, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05744,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 18), (blockIndex 94), ByShape.mark18, ByShape.mark94, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05750,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 18), (blockIndex 95), ByShape.mark18, ByShape.mark95, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 18), (blockIndex 96), ByShape.mark18, ByShape.mark96, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 18), (blockIndex 97), ByShape.mark18, ByShape.mark97, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 18), (blockIndex 98), ByShape.mark18, ByShape.mark98, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 18), (blockIndex 99), ByShape.mark18, ByShape.mark99, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05770,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 18), (blockIndex 100), ByShape.mark18, ByShape.mark100, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05506,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 18), (blockIndex 101), ByShape.mark18, ByShape.mark101, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 18), (blockIndex 102), ByShape.mark18, ByShape.mark102, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05499,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 18), (blockIndex 103), ByShape.mark18, ByShape.mark103, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05513,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 18), (blockIndex 104), ByShape.mark18, ByShape.mark104, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05527,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 18), (blockIndex 105), ByShape.mark18, ByShape.mark105, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05520,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 18), (blockIndex 106), ByShape.mark18, ByShape.mark106, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05534,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1792
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1824


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 107), ByShape.mark18, ByShape.mark107, ByShape.template135, [
      (EN.Certificate.SharedKeys.v05707,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 18), (blockIndex 108), ByShape.mark18, ByShape.mark108, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05688,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 18), (blockIndex 109), ByShape.mark18, ByShape.mark109, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 18), (blockIndex 110), ByShape.mark18, ByShape.mark110, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 18), (blockIndex 111), ByShape.mark18, ByShape.mark111, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 18), (blockIndex 112), ByShape.mark18, ByShape.mark112, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05728,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 18), (blockIndex 113), ByShape.mark18, ByShape.mark113, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05721,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 18), (blockIndex 114), ByShape.mark18, ByShape.mark114, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05735,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 18), (blockIndex 115), ByShape.mark18, ByShape.mark115, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06665,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 18), (blockIndex 116), ByShape.mark18, ByShape.mark116, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 18), (blockIndex 117), ByShape.mark18, ByShape.mark117, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06671,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 18), (blockIndex 118), ByShape.mark18, ByShape.mark118, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06678,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 18), (blockIndex 119), ByShape.mark18, ByShape.mark119, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06706,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 18), (blockIndex 120), ByShape.mark18, ByShape.mark120, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06692,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 18), (blockIndex 121), ByShape.mark18, ByShape.mark121, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06685,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 18), (blockIndex 122), ByShape.mark18, ByShape.mark122, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 18), (blockIndex 123), ByShape.mark18, ByShape.mark123, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 18), (blockIndex 124), ByShape.mark18, ByShape.mark124, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06858,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 18), (blockIndex 125), ByShape.mark18, ByShape.mark125, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06871,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 18), (blockIndex 126), ByShape.mark18, ByShape.mark126, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 18), (blockIndex 127), ByShape.mark18, ByShape.mark127, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06820,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 18), (blockIndex 128), ByShape.mark18, ByShape.mark128, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06906,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 18), (blockIndex 129), ByShape.mark18, ByShape.mark129, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06892,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 18), (blockIndex 130), ByShape.mark18, ByShape.mark130, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06885,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 18), (blockIndex 131), ByShape.mark18, ByShape.mark131, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06899,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 18), (blockIndex 197), ByShape.mark18, ByShape.mark197, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07223,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 18), (blockIndex 198), ByShape.mark18, ByShape.mark198, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07217,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 18), (blockIndex 199), ByShape.mark18, ByShape.mark199, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07229,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 18), (blockIndex 201), ByShape.mark18, ByShape.mark201, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07242,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 18), (blockIndex 202), ByShape.mark18, ByShape.mark202, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07236,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 18), (blockIndex 204), ByShape.mark18, ByShape.mark204, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07333,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 18), (blockIndex 205), ByShape.mark18, ByShape.mark205, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07327,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1824
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1856


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 206), ByShape.mark18, ByShape.mark206, ByShape.template139, [
      (EN.Certificate.SharedKeys.v07339,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 18), (blockIndex 208), ByShape.mark18, ByShape.mark208, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07304,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 18), (blockIndex 209), ByShape.mark18, ByShape.mark209, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 18), (blockIndex 210), ByShape.mark18, ByShape.mark210, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 18), (blockIndex 212), ByShape.mark18, ByShape.mark212, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07720,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 18), (blockIndex 213), ByShape.mark18, ByShape.mark213, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 18), (blockIndex 214), ByShape.mark18, ByShape.mark214, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 18), (blockIndex 216), ByShape.mark18, ByShape.mark216, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07778,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 18), (blockIndex 217), ByShape.mark18, ByShape.mark217, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07765,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 18), (blockIndex 218), ByShape.mark18, ByShape.mark218, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07772,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 18), (blockIndex 220), ByShape.mark18, ByShape.mark220, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07920,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 18), (blockIndex 221), ByShape.mark18, ByShape.mark221, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07952,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 18), (blockIndex 222), ByShape.mark18, ByShape.mark222, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07959,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 18), (blockIndex 224), ByShape.mark18, ByShape.mark224, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07882,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 18), (blockIndex 225), ByShape.mark18, ByShape.mark225, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07978,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 18), (blockIndex 226), ByShape.mark18, ByShape.mark226, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07965,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 18), (blockIndex 227), ByShape.mark18, ByShape.mark227, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07972,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 18), (blockIndex 229), ByShape.mark18, ByShape.mark229, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07719,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 18), (blockIndex 230), ByShape.mark18, ByShape.mark230, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 18), (blockIndex 231), ByShape.mark18, ByShape.mark231, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07726,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 18), (blockIndex 233), ByShape.mark18, ByShape.mark233, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07745,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 18), (blockIndex 234), ByShape.mark18, ByShape.mark234, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07732,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 18), (blockIndex 235), ByShape.mark18, ByShape.mark235, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07739,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 18), (blockIndex 237), ByShape.mark18, ByShape.mark237, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07919,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 18), (blockIndex 238), ByShape.mark18, ByShape.mark238, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07913,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 18), (blockIndex 239), ByShape.mark18, ByShape.mark239, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07926,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 18), (blockIndex 241), ByShape.mark18, ByShape.mark241, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 18), (blockIndex 242), ByShape.mark18, ByShape.mark242, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07945,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 18), (blockIndex 243), ByShape.mark18, ByShape.mark243, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07932,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 18), (blockIndex 244), ByShape.mark18, ByShape.mark244, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07939,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 18), (blockIndex 246), ByShape.mark18, ByShape.mark246, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08075,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 18), (blockIndex 247), ByShape.mark18, ByShape.mark247, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08069,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove91)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1856
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1888


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 248), ByShape.mark18, ByShape.mark248, ByShape.template144, [
      (EN.Certificate.SharedKeys.v08081,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 18), (blockIndex 250), ByShape.mark18, ByShape.mark250, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08103,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 18), (blockIndex 251), ByShape.mark18, ByShape.mark251, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08092,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 18), (blockIndex 252), ByShape.mark18, ByShape.mark252, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08087,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 18), (blockIndex 253), ByShape.mark18, ByShape.mark253, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08097,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 18), (blockIndex 255), ByShape.mark18, ByShape.mark255, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08165,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 18), (blockIndex 256), ByShape.mark18, ByShape.mark256, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08159,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 18), (blockIndex 257), ByShape.mark18, ByShape.mark257, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08171,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 18), (blockIndex 259), ByShape.mark18, ByShape.mark259, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 18), (blockIndex 260), ByShape.mark18, ByShape.mark260, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 18), (blockIndex 261), ByShape.mark18, ByShape.mark261, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 18), (blockIndex 262), ByShape.mark18, ByShape.mark262, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08177,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 18), (blockIndex 263), ByShape.mark18, ByShape.mark263, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 19), (blockIndex 19), ByShape.mark19, ByShape.mark19, ByShape.template146, [
       (EN.Certificate.SharedKeys.v16025,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v16533,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 19), (blockIndex 20), ByShape.mark19, ByShape.mark20, ByShape.template147, [
       (EN.Certificate.SharedKeys.v04009,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 19), (blockIndex 21), ByShape.mark19, ByShape.mark21, ByShape.template146, [
       (EN.Certificate.SharedKeys.v16026,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v16534,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 19), (blockIndex 24), ByShape.mark19, ByShape.mark24, ByShape.template147, [
       (EN.Certificate.SharedKeys.v04015,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 19), (blockIndex 25), ByShape.mark19, ByShape.mark25, ByShape.template146, [
       (EN.Certificate.SharedKeys.v16027,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v16536,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 19), (blockIndex 26), ByShape.mark19, ByShape.mark26, ByShape.template146, [
       (EN.Certificate.SharedKeys.v16028,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v16535,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove614)]⟩,
     ⟨(blockIndex 19), (blockIndex 27), ByShape.mark19, ByShape.mark27, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16047,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 19), (blockIndex 28), ByShape.mark19, ByShape.mark28, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16051,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 19), (blockIndex 29), ByShape.mark19, ByShape.mark29, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16053,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 19), (blockIndex 31), ByShape.mark19, ByShape.mark31, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16052,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16588,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 19), (blockIndex 32), ByShape.mark19, ByShape.mark32, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 19), (blockIndex 33), ByShape.mark19, ByShape.mark33, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16055,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16596,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 19), (blockIndex 35), ByShape.mark19, ByShape.mark35, ByShape.template150, [
       (EN.Certificate.SharedKeys.v16231,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v17680,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove621)]⟩,
     ⟨(blockIndex 19), (blockIndex 38), ByShape.mark19, ByShape.mark38, ByShape.template149, [
       (EN.Certificate.SharedKeys.v04008,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 19), (blockIndex 39), ByShape.mark19, ByShape.mark39, ByShape.template150, [
       (EN.Certificate.SharedKeys.v16232,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v17681,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove622)]⟩,
     ⟨(blockIndex 19), (blockIndex 42), ByShape.mark19, ByShape.mark42, ByShape.template149, [
       (EN.Certificate.SharedKeys.v04014,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 19), (blockIndex 43), ByShape.mark19, ByShape.mark43, ByShape.template150, [
       (EN.Certificate.SharedKeys.v16233,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v17682,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove622)]⟩,
     ⟨(blockIndex 19), (blockIndex 44), ByShape.mark19, ByShape.mark44, ByShape.template150, [
       (EN.Certificate.SharedKeys.v16234,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v17683,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove622)]⟩,
     ⟨(blockIndex 19), (blockIndex 45), ByShape.mark19, ByShape.mark45, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16305,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1888
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1920


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 46), ByShape.mark19, ByShape.mark46, ByShape.template151, [
      (EN.Certificate.SharedKeys.v16311,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
      (EN.Certificate.SharedKeys.v17706,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 19), (blockIndex 47), ByShape.mark19, ByShape.mark47, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16313,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 19), (blockIndex 49), ByShape.mark19, ByShape.mark49, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16312,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove624)]⟩,
     ⟨(blockIndex 19), (blockIndex 50), ByShape.mark19, ByShape.mark50, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16314,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 19), (blockIndex 51), ByShape.mark19, ByShape.mark51, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16316,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove624)]⟩,
     ⟨(blockIndex 19), (blockIndex 52), ByShape.mark19, ByShape.mark52, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17787,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 19), (blockIndex 53), ByShape.mark19, ByShape.mark53, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16444,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17794,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 19), (blockIndex 54), ByShape.mark19, ByShape.mark54, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16445,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 19), (blockIndex 56), ByShape.mark19, ByShape.mark56, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16446,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 19), (blockIndex 57), ByShape.mark19, ByShape.mark57, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 19), (blockIndex 58), ByShape.mark19, ByShape.mark58, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16449,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17799,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 19), (blockIndex 59), ByShape.mark19, ByShape.mark59, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16486,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17825,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 19), (blockIndex 60), ByShape.mark19, ByShape.mark60, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16491,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17832,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 19), (blockIndex 61), ByShape.mark19, ByShape.mark61, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17833,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 19), (blockIndex 63), ByShape.mark19, ByShape.mark63, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17825,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove637)]⟩,
     ⟨(blockIndex 19), (blockIndex 64), ByShape.mark19, ByShape.mark64, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16494,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17835,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 19), (blockIndex 65), ByShape.mark19, ByShape.mark65, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16495,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17834,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 19), (blockIndex 66), ByShape.mark19, ByShape.mark66, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16497,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17835,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove637)]⟩,
     ⟨(blockIndex 19), (blockIndex 67), ByShape.mark19, ByShape.mark67, ByShape.template154, [
       (EN.Certificate.SharedKeys.v03974,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 19), (blockIndex 68), ByShape.mark19, ByShape.mark68, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16696,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18218,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 19), (blockIndex 69), ByShape.mark19, ByShape.mark69, ByShape.template154, [
       (EN.Certificate.SharedKeys.v03999,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 19), (blockIndex 70), ByShape.mark19, ByShape.mark70, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18231,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 19), (blockIndex 71), ByShape.mark19, ByShape.mark71, ByShape.template154, [
       (EN.Certificate.SharedKeys.v04006,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 19), (blockIndex 72), ByShape.mark19, ByShape.mark72, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18225,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 19), (blockIndex 73), ByShape.mark19, ByShape.mark73, ByShape.template154, [
       (EN.Certificate.SharedKeys.v04005,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 19), (blockIndex 74), ByShape.mark19, ByShape.mark74, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18232,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 19), (blockIndex 75), ByShape.mark19, ByShape.mark75, ByShape.template154, [
       (EN.Certificate.SharedKeys.v04012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 19), (blockIndex 76), ByShape.mark19, ByShape.mark76, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18234,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 19), (blockIndex 77), ByShape.mark19, ByShape.mark77, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18236,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 19), (blockIndex 78), ByShape.mark19, ByShape.mark78, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18255,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 19), (blockIndex 79), ByShape.mark19, ByShape.mark79, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18261,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove665)]⟩,
     ⟨(blockIndex 19), (blockIndex 80), ByShape.mark19, ByShape.mark80, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16753,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18262,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1920
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1952


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 81), ByShape.mark19, ByShape.mark81, ByShape.template156, [
      (EN.Certificate.SharedKeys.v16759,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
      (EN.Certificate.SharedKeys.v18263,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove665)]⟩,
     ⟨(blockIndex 19), (blockIndex 82), ByShape.mark19, ByShape.mark82, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16753,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v18254,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove665)]⟩,
     ⟨(blockIndex 19), (blockIndex 83), ByShape.mark19, ByShape.mark83, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16760,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18267,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove665)]⟩,
     ⟨(blockIndex 19), (blockIndex 84), ByShape.mark19, ByShape.mark84, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18265,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove665)]⟩,
     ⟨(blockIndex 19), (blockIndex 85), ByShape.mark19, ByShape.mark85, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16914,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18635,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 19), (blockIndex 86), ByShape.mark19, ByShape.mark86, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16924,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 19), (blockIndex 87), ByShape.mark19, ByShape.mark87, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16918,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 19), (blockIndex 88), ByShape.mark19, ByShape.mark88, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16925,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 19), (blockIndex 89), ByShape.mark19, ByShape.mark89, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16926,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18654,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 19), (blockIndex 90), ByShape.mark19, ByShape.mark90, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16921,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v18652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 19), (blockIndex 91), ByShape.mark19, ByShape.mark91, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16928,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18656,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 19), (blockIndex 92), ByShape.mark19, ByShape.mark92, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16972,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18681,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 19), (blockIndex 93), ByShape.mark19, ByShape.mark93, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16993,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18688,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove675)]⟩,
     ⟨(blockIndex 19), (blockIndex 94), ByShape.mark19, ByShape.mark94, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18689,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 19), (blockIndex 95), ByShape.mark19, ByShape.mark95, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18690,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove675)]⟩,
     ⟨(blockIndex 19), (blockIndex 96), ByShape.mark19, ByShape.mark96, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16980,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18680,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove675)]⟩,
     ⟨(blockIndex 19), (blockIndex 97), ByShape.mark19, ByShape.mark97, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove675)]⟩,
     ⟨(blockIndex 19), (blockIndex 98), ByShape.mark19, ByShape.mark98, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16995,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18691,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove675)]⟩,
     ⟨(blockIndex 19), (blockIndex 99), ByShape.mark19, ByShape.mark99, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16998,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18693,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove675)]⟩,
     ⟨(blockIndex 19), (blockIndex 100), ByShape.mark19, ByShape.mark100, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18084,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19099,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 19), (blockIndex 101), ByShape.mark19, ByShape.mark101, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18091,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19107,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 19), (blockIndex 102), ByShape.mark19, ByShape.mark102, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18092,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19108,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 19), (blockIndex 103), ByShape.mark19, ByShape.mark103, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18093,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19109,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 19), (blockIndex 104), ByShape.mark19, ByShape.mark104, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18094,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19113,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 19), (blockIndex 105), ByShape.mark19, ByShape.mark105, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18096,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19110,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 19), (blockIndex 106), ByShape.mark19, ByShape.mark106, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18097,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19112,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 19), (blockIndex 107), ByShape.mark19, ByShape.mark107, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18157,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19154,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 19), (blockIndex 108), ByShape.mark19, ByShape.mark108, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18172,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19162,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 19), (blockIndex 109), ByShape.mark19, ByShape.mark109, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 19), (blockIndex 110), ByShape.mark19, ByShape.mark110, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19164,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 19), (blockIndex 111), ByShape.mark19, ByShape.mark111, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18165,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19145,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 19), (blockIndex 112), ByShape.mark19, ByShape.mark112, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1952
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1984


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 113), ByShape.mark19, ByShape.mark113, ByShape.template160, [
      (EN.Certificate.SharedKeys.v18177,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
      (EN.Certificate.SharedKeys.v19165,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 19), (blockIndex 114), ByShape.mark19, ByShape.mark114, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18178,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 19), (blockIndex 115), ByShape.mark19, ByShape.mark115, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18468,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 19), (blockIndex 116), ByShape.mark19, ByShape.mark116, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18476,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 19), (blockIndex 117), ByShape.mark19, ByShape.mark117, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18477,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 19), (blockIndex 118), ByShape.mark19, ByShape.mark118, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18478,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 19), (blockIndex 119), ByShape.mark19, ByShape.mark119, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18480,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19622,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 19), (blockIndex 120), ByShape.mark19, ByShape.mark120, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18479,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 19), (blockIndex 121), ByShape.mark19, ByShape.mark121, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18482,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 19), (blockIndex 122), ByShape.mark19, ByShape.mark122, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18483,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19621,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 19), (blockIndex 123), ByShape.mark19, ByShape.mark123, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18559,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19672,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 19), (blockIndex 124), ByShape.mark19, ByShape.mark124, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19681,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 19), (blockIndex 125), ByShape.mark19, ByShape.mark125, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19682,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 19), (blockIndex 126), ByShape.mark19, ByShape.mark126, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19683,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 19), (blockIndex 127), ByShape.mark19, ByShape.mark127, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19662,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 19), (blockIndex 128), ByShape.mark19, ByShape.mark128, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18580,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19688,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 19), (blockIndex 129), ByShape.mark19, ByShape.mark129, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19684,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 19), (blockIndex 130), ByShape.mark19, ByShape.mark130, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19685,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 19), (blockIndex 131), ByShape.mark19, ByShape.mark131, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19687,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 19), (blockIndex 197), ByShape.mark19, ByShape.mark197, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18942,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20136,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 19), (blockIndex 198), ByShape.mark19, ByShape.mark198, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18958,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20142,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 19), (blockIndex 199), ByShape.mark19, ByShape.mark199, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18955,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 19), (blockIndex 201), ByShape.mark19, ByShape.mark201, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18947,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20147,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 19), (blockIndex 202), ByShape.mark19, ByShape.mark202, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18959,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20145,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 19), (blockIndex 204), ByShape.mark19, ByShape.mark204, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19409,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 19), (blockIndex 205), ByShape.mark19, ByShape.mark205, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19431,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 19), (blockIndex 206), ByShape.mark19, ByShape.mark206, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19428,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 19), (blockIndex 208), ByShape.mark19, ByShape.mark208, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19424,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 19), (blockIndex 209), ByShape.mark19, ByShape.mark209, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19415,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20186,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 19), (blockIndex 210), ByShape.mark19, ByShape.mark210, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19432,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20184,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 19), (blockIndex 212), ByShape.mark19, ByShape.mark212, ByShape.template165, [
       (EN.Certificate.SharedKeys.v18991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20415,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 19), (blockIndex 213), ByShape.mark19, ByShape.mark213, ByShape.template165, [
       (EN.Certificate.SharedKeys.v19013,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20422,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1984
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2016


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 214), ByShape.mark19, ByShape.mark214, ByShape.template165, [
      (EN.Certificate.SharedKeys.v19010,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
      (EN.Certificate.SharedKeys.v20423,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 19), (blockIndex 216), ByShape.mark19, ByShape.mark216, ByShape.template165, [
       (EN.Certificate.SharedKeys.v19002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20427,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 19), (blockIndex 217), ByShape.mark19, ByShape.mark217, ByShape.template165, [
       (EN.Certificate.SharedKeys.v18997,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20418,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 19), (blockIndex 218), ByShape.mark19, ByShape.mark218, ByShape.template165, [
       (EN.Certificate.SharedKeys.v19014,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20425,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 19), (blockIndex 220), ByShape.mark19, ByShape.mark220, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19472,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20442,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 19), (blockIndex 221), ByShape.mark19, ByShape.mark221, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19501,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20449,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 19), (blockIndex 222), ByShape.mark19, ByShape.mark222, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20450,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 19), (blockIndex 224), ByShape.mark19, ByShape.mark224, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19494,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 19), (blockIndex 225), ByShape.mark19, ByShape.mark225, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 19), (blockIndex 226), ByShape.mark19, ByShape.mark226, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19479,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20445,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 19), (blockIndex 227), ByShape.mark19, ByShape.mark227, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19502,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20452,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 19), (blockIndex 229), ByShape.mark19, ByShape.mark229, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20487,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 19), (blockIndex 230), ByShape.mark19, ByShape.mark230, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20040,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20491,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 19), (blockIndex 231), ByShape.mark19, ByShape.mark231, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 19), (blockIndex 233), ByShape.mark19, ByShape.mark233, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 19), (blockIndex 234), ByShape.mark19, ByShape.mark234, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20042,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20467,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 19), (blockIndex 235), ByShape.mark19, ByShape.mark235, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20043,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20481,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 19), (blockIndex 237), ByShape.mark19, ByShape.mark237, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20073,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20535,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 19), (blockIndex 238), ByShape.mark19, ByShape.mark238, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20079,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20539,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 19), (blockIndex 239), ByShape.mark19, ByShape.mark239, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20540,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 19), (blockIndex 241), ByShape.mark19, ByShape.mark241, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20066,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20507,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 19), (blockIndex 242), ByShape.mark19, ByShape.mark242, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20083,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20541,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 19), (blockIndex 243), ByShape.mark19, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20081,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20515,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 19), (blockIndex 244), ByShape.mark19, ByShape.mark244, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20082,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20529,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 19), (blockIndex 246), ByShape.mark19, ByShape.mark246, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 19), (blockIndex 247), ByShape.mark19, ByShape.mark247, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20370,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20587,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 19), (blockIndex 248), ByShape.mark19, ByShape.mark248, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20371,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20588,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 19), (blockIndex 250), ByShape.mark19, ByShape.mark250, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20374,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 19), (blockIndex 251), ByShape.mark19, ByShape.mark251, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v20555,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 19), (blockIndex 252), ByShape.mark19, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20372,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 19), (blockIndex 253), ByShape.mark19, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 19), (blockIndex 255), ByShape.mark19, ByShape.mark255, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20392,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20641,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2016
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2048


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 256), ByShape.mark19, ByShape.mark256, ByShape.template170, [
      (EN.Certificate.SharedKeys.v20399,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
      (EN.Certificate.SharedKeys.v20645,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 19), (blockIndex 257), ByShape.mark19, ByShape.mark257, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20400,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20646,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 19), (blockIndex 259), ByShape.mark19, ByShape.mark259, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20387,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 19), (blockIndex 260), ByShape.mark19, ByShape.mark260, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20403,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20647,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 19), (blockIndex 261), ByShape.mark19, ByShape.mark261, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20395,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v20613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 19), (blockIndex 262), ByShape.mark19, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20401,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20621,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 19), (blockIndex 263), ByShape.mark19, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20402,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20635,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 20), (blockIndex 20), ByShape.mark20, ByShape.mark20, ByShape.template121, [
       (EN.Certificate.SharedKeys.v00950,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 20), (blockIndex 21), ByShape.mark20, ByShape.mark21, ByShape.template122, [
       (EN.Certificate.SharedKeys.v04028,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 20), (blockIndex 22), ByShape.mark20, ByShape.mark22, ByShape.template121, [
       (EN.Certificate.SharedKeys.v00963,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 20), (blockIndex 23), ByShape.mark20, ByShape.mark23, ByShape.template122, [
       (EN.Certificate.SharedKeys.v04034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 20), (blockIndex 24), ByShape.mark20, ByShape.mark24, ByShape.template121, [
       (EN.Certificate.SharedKeys.v00978,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 20), (blockIndex 25), ByShape.mark20, ByShape.mark25, ByShape.template122, [
       (EN.Certificate.SharedKeys.v04041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 20), (blockIndex 26), ByShape.mark20, ByShape.mark26, ByShape.template122, [
       (EN.Certificate.SharedKeys.v04048,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 20), (blockIndex 27), ByShape.mark20, ByShape.mark27, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04142,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 20), (blockIndex 28), ByShape.mark20, ByShape.mark28, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 20), (blockIndex 29), ByShape.mark20, ByShape.mark29, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04184,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 20), (blockIndex 30), ByShape.mark20, ByShape.mark30, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04189,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 20), (blockIndex 31), ByShape.mark20, ByShape.mark31, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 20), (blockIndex 32), ByShape.mark20, ByShape.mark32, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04196,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 20), (blockIndex 33), ByShape.mark20, ByShape.mark33, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04196,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 20), (blockIndex 38), ByShape.mark20, ByShape.mark38, ByShape.template124, [
       (EN.Certificate.SharedKeys.v00951,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 20), (blockIndex 39), ByShape.mark20, ByShape.mark39, ByShape.template125, [
       (EN.Certificate.SharedKeys.v04027,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 20), (blockIndex 40), ByShape.mark20, ByShape.mark40, ByShape.template124, [
       (EN.Certificate.SharedKeys.v00964,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 20), (blockIndex 41), ByShape.mark20, ByShape.mark41, ByShape.template125, [
       (EN.Certificate.SharedKeys.v04033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 20), (blockIndex 42), ByShape.mark20, ByShape.mark42, ByShape.template124, [
       (EN.Certificate.SharedKeys.v00979,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 20), (blockIndex 43), ByShape.mark20, ByShape.mark43, ByShape.template125, [
       (EN.Certificate.SharedKeys.v04040,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 20), (blockIndex 44), ByShape.mark20, ByShape.mark44, ByShape.template125, [
       (EN.Certificate.SharedKeys.v04047,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 20), (blockIndex 45), ByShape.mark20, ByShape.mark45, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04165,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 20), (blockIndex 46), ByShape.mark20, ByShape.mark46, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04141,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 20), (blockIndex 47), ByShape.mark20, ByShape.mark47, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04183,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 20), (blockIndex 48), ByShape.mark20, ByShape.mark48, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04188,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove21)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2048
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2080


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 49), ByShape.mark20, ByShape.mark49, ByShape.template126, [
      (EN.Certificate.SharedKeys.v04164,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 20), (blockIndex 50), ByShape.mark20, ByShape.mark50, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04195,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 20), (blockIndex 51), ByShape.mark20, ByShape.mark51, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04194,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 20), (blockIndex 52), ByShape.mark20, ByShape.mark52, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 20), (blockIndex 53), ByShape.mark20, ByShape.mark53, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 20), (blockIndex 54), ByShape.mark20, ByShape.mark54, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 20), (blockIndex 55), ByShape.mark20, ByShape.mark55, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 20), (blockIndex 56), ByShape.mark20, ByShape.mark56, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 20), (blockIndex 57), ByShape.mark20, ByShape.mark57, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 20), (blockIndex 58), ByShape.mark20, ByShape.mark58, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 20), (blockIndex 59), ByShape.mark20, ByShape.mark59, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04656,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 20), (blockIndex 60), ByShape.mark20, ByShape.mark60, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 20), (blockIndex 61), ByShape.mark20, ByShape.mark61, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04672,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 20), (blockIndex 62), ByShape.mark20, ByShape.mark62, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04676,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 20), (blockIndex 63), ByShape.mark20, ByShape.mark63, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 20), (blockIndex 64), ByShape.mark20, ByShape.mark64, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04682,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 20), (blockIndex 65), ByShape.mark20, ByShape.mark65, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04682,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 20), (blockIndex 66), ByShape.mark20, ByShape.mark66, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04681,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 20), (blockIndex 67), ByShape.mark20, ByShape.mark67, ByShape.template129, [
       (EN.Certificate.SharedKeys.v00916,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 20), (blockIndex 68), ByShape.mark20, ByShape.mark68, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 20), (blockIndex 69), ByShape.mark20, ByShape.mark69, ByShape.template129, [
       (EN.Certificate.SharedKeys.v00912,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 20), (blockIndex 70), ByShape.mark20, ByShape.mark70, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04760,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 20), (blockIndex 71), ByShape.mark20, ByShape.mark71, ByShape.template129, [
       (EN.Certificate.SharedKeys.v00949,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 20), (blockIndex 72), ByShape.mark20, ByShape.mark72, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 20), (blockIndex 73), ByShape.mark20, ByShape.mark73, ByShape.template129, [
       (EN.Certificate.SharedKeys.v00962,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 20), (blockIndex 74), ByShape.mark20, ByShape.mark74, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04767,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 20), (blockIndex 75), ByShape.mark20, ByShape.mark75, ByShape.template129, [
       (EN.Certificate.SharedKeys.v00977,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 20), (blockIndex 76), ByShape.mark20, ByShape.mark76, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04779,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 20), (blockIndex 77), ByShape.mark20, ByShape.mark77, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04773,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 20), (blockIndex 78), ByShape.mark20, ByShape.mark78, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04861,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 20), (blockIndex 79), ByShape.mark20, ByShape.mark79, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04860,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 20), (blockIndex 80), ByShape.mark20, ByShape.mark80, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04855,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove42)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2080
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2112


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 81), ByShape.mark20, ByShape.mark81, ByShape.template131, [
      (EN.Certificate.SharedKeys.v04871,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 20), (blockIndex 82), ByShape.mark20, ByShape.mark82, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04866,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 20), (blockIndex 83), ByShape.mark20, ByShape.mark83, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04883,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 20), (blockIndex 84), ByShape.mark20, ByShape.mark84, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04877,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 20), (blockIndex 85), ByShape.mark20, ByShape.mark85, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05502,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 20), (blockIndex 86), ByShape.mark20, ByShape.mark86, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05551,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 20), (blockIndex 87), ByShape.mark20, ByShape.mark87, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05544,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 20), (blockIndex 88), ByShape.mark20, ByShape.mark88, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 20), (blockIndex 89), ByShape.mark20, ByShape.mark89, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 20), (blockIndex 90), ByShape.mark20, ByShape.mark90, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05565,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 20), (blockIndex 91), ByShape.mark20, ByShape.mark91, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 20), (blockIndex 92), ByShape.mark20, ByShape.mark92, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 20), (blockIndex 93), ByShape.mark20, ByShape.mark93, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05750,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 20), (blockIndex 94), ByShape.mark20, ByShape.mark94, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05745,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 20), (blockIndex 95), ByShape.mark20, ByShape.mark95, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 20), (blockIndex 96), ByShape.mark20, ByShape.mark96, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 20), (blockIndex 97), ByShape.mark20, ByShape.mark97, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05771,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 20), (blockIndex 98), ByShape.mark20, ByShape.mark98, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 20), (blockIndex 99), ByShape.mark20, ByShape.mark99, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05778,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 20), (blockIndex 100), ByShape.mark20, ByShape.mark100, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05548,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 20), (blockIndex 101), ByShape.mark20, ByShape.mark101, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05499,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 20), (blockIndex 102), ByShape.mark20, ByShape.mark102, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05541,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 20), (blockIndex 103), ByShape.mark20, ByShape.mark103, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05555,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 20), (blockIndex 104), ByShape.mark20, ByShape.mark104, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 20), (blockIndex 105), ByShape.mark20, ByShape.mark105, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05562,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 20), (blockIndex 106), ByShape.mark20, ByShape.mark106, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 20), (blockIndex 107), ByShape.mark20, ByShape.mark107, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05749,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 20), (blockIndex 108), ByShape.mark20, ByShape.mark108, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 20), (blockIndex 109), ByShape.mark20, ByShape.mark109, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 20), (blockIndex 110), ByShape.mark20, ByShape.mark110, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 20), (blockIndex 111), ByShape.mark20, ByShape.mark111, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 20), (blockIndex 112), ByShape.mark20, ByShape.mark112, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05768,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2112
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2144


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 113), ByShape.mark20, ByShape.mark113, ByShape.template135, [
      (EN.Certificate.SharedKeys.v05761,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 20), (blockIndex 114), ByShape.mark20, ByShape.mark114, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05775,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 20), (blockIndex 115), ByShape.mark20, ByShape.mark115, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06672,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 20), (blockIndex 116), ByShape.mark20, ByShape.mark116, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06671,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 20), (blockIndex 117), ByShape.mark20, ByShape.mark117, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 20), (blockIndex 118), ByShape.mark20, ByShape.mark118, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06719,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 20), (blockIndex 119), ByShape.mark20, ByShape.mark119, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 20), (blockIndex 120), ByShape.mark20, ByShape.mark120, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06726,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 20), (blockIndex 121), ByShape.mark20, ByShape.mark121, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06725,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 20), (blockIndex 122), ByShape.mark20, ByShape.mark122, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06732,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 20), (blockIndex 123), ByShape.mark20, ByShape.mark123, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06872,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 20), (blockIndex 124), ByShape.mark20, ByShape.mark124, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06871,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 20), (blockIndex 125), ByShape.mark20, ByShape.mark125, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06913,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 20), (blockIndex 126), ByShape.mark20, ByShape.mark126, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06919,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 20), (blockIndex 127), ByShape.mark20, ByShape.mark127, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06827,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 20), (blockIndex 128), ByShape.mark20, ByShape.mark128, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06938,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 20), (blockIndex 129), ByShape.mark20, ByShape.mark129, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06926,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 20), (blockIndex 130), ByShape.mark20, ByShape.mark130, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06925,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 20), (blockIndex 131), ByShape.mark20, ByShape.mark131, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06932,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 20), (blockIndex 132), ByShape.mark20, ByShape.mark132, ByShape.template171, [
       (EN.Certificate.SharedKeys.v00915,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 20), (blockIndex 133), ByShape.mark20, ByShape.mark133, ByShape.template172, [
       (EN.Certificate.SharedKeys.v04799,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 20), (blockIndex 134), ByShape.mark20, ByShape.mark134, ByShape.template171, [
       (EN.Certificate.SharedKeys.v00911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 20), (blockIndex 135), ByShape.mark20, ByShape.mark135, ByShape.template172, [
       (EN.Certificate.SharedKeys.v04798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 20), (blockIndex 136), ByShape.mark20, ByShape.mark136, ByShape.template171, [
       (EN.Certificate.SharedKeys.v00948,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 20), (blockIndex 137), ByShape.mark20, ByShape.mark137, ByShape.template172, [
       (EN.Certificate.SharedKeys.v04819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 20), (blockIndex 138), ByShape.mark20, ByShape.mark138, ByShape.template171, [
       (EN.Certificate.SharedKeys.v00962,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 20), (blockIndex 139), ByShape.mark20, ByShape.mark139, ByShape.template172, [
       (EN.Certificate.SharedKeys.v04767,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 20), (blockIndex 140), ByShape.mark20, ByShape.mark140, ByShape.template171, [
       (EN.Certificate.SharedKeys.v00976,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 20), (blockIndex 141), ByShape.mark20, ByShape.mark141, ByShape.template172, [
       (EN.Certificate.SharedKeys.v04831,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 20), (blockIndex 142), ByShape.mark20, ByShape.mark142, ByShape.template172, [
       (EN.Certificate.SharedKeys.v04825,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 20), (blockIndex 143), ByShape.mark20, ByShape.mark143, ByShape.template173, [
       (EN.Certificate.SharedKeys.v04872,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 20), (blockIndex 144), ByShape.mark20, ByShape.mark144, ByShape.template173, [
       (EN.Certificate.SharedKeys.v04870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove64)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2144
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2176


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 145), ByShape.mark20, ByShape.mark145, ByShape.template173, [
      (EN.Certificate.SharedKeys.v04888,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 20), (blockIndex 146), ByShape.mark20, ByShape.mark146, ByShape.template173, [
       (EN.Certificate.SharedKeys.v04871,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 20), (blockIndex 147), ByShape.mark20, ByShape.mark147, ByShape.template173, [
       (EN.Certificate.SharedKeys.v04871,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 20), (blockIndex 148), ByShape.mark20, ByShape.mark148, ByShape.template173, [
       (EN.Certificate.SharedKeys.v04892,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 20), (blockIndex 149), ByShape.mark20, ByShape.mark149, ByShape.template173, [
       (EN.Certificate.SharedKeys.v04893,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 20), (blockIndex 150), ByShape.mark20, ByShape.mark150, ByShape.template174, [
       (EN.Certificate.SharedKeys.v05516,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 20), (blockIndex 151), ByShape.mark20, ByShape.mark151, ByShape.template174, [
       (EN.Certificate.SharedKeys.v05593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 20), (blockIndex 152), ByShape.mark20, ByShape.mark152, ByShape.template174, [
       (EN.Certificate.SharedKeys.v05621,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 20), (blockIndex 153), ByShape.mark20, ByShape.mark153, ByShape.template174, [
       (EN.Certificate.SharedKeys.v05558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 20), (blockIndex 154), ByShape.mark20, ByShape.mark154, ByShape.template174, [
       (EN.Certificate.SharedKeys.v05635,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 20), (blockIndex 155), ByShape.mark20, ByShape.mark155, ByShape.template174, [
       (EN.Certificate.SharedKeys.v05628,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 20), (blockIndex 156), ByShape.mark20, ByShape.mark156, ByShape.template174, [
       (EN.Certificate.SharedKeys.v05642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 20), (blockIndex 157), ByShape.mark20, ByShape.mark157, ByShape.template175, [
       (EN.Certificate.SharedKeys.v05717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 20), (blockIndex 158), ByShape.mark20, ByShape.mark158, ByShape.template175, [
       (EN.Certificate.SharedKeys.v05756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 20), (blockIndex 159), ByShape.mark20, ByShape.mark159, ByShape.template175, [
       (EN.Certificate.SharedKeys.v05783,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 20), (blockIndex 160), ByShape.mark20, ByShape.mark160, ByShape.template175, [
       (EN.Certificate.SharedKeys.v05757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 20), (blockIndex 161), ByShape.mark20, ByShape.mark161, ByShape.template175, [
       (EN.Certificate.SharedKeys.v05716,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 20), (blockIndex 162), ByShape.mark20, ByShape.mark162, ByShape.template175, [
       (EN.Certificate.SharedKeys.v05795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 20), (blockIndex 163), ByShape.mark20, ByShape.mark163, ByShape.template175, [
       (EN.Certificate.SharedKeys.v05788,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 20), (blockIndex 164), ByShape.mark20, ByShape.mark164, ByShape.template175, [
       (EN.Certificate.SharedKeys.v05794,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 20), (blockIndex 165), ByShape.mark20, ByShape.mark165, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05590,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 20), (blockIndex 166), ByShape.mark20, ByShape.mark166, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05513,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 20), (blockIndex 167), ByShape.mark20, ByShape.mark167, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 20), (blockIndex 168), ByShape.mark20, ByShape.mark168, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05555,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 20), (blockIndex 169), ByShape.mark20, ByShape.mark169, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05632,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 20), (blockIndex 170), ByShape.mark20, ByShape.mark170, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 20), (blockIndex 171), ByShape.mark20, ByShape.mark171, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05639,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 20), (blockIndex 172), ByShape.mark20, ByShape.mark172, ByShape.template177, [
       (EN.Certificate.SharedKeys.v05755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 20), (blockIndex 173), ByShape.mark20, ByShape.mark173, ByShape.template177, [
       (EN.Certificate.SharedKeys.v05714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 20), (blockIndex 174), ByShape.mark20, ByShape.mark174, ByShape.template177, [
       (EN.Certificate.SharedKeys.v05782,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 20), (blockIndex 175), ByShape.mark20, ByShape.mark175, ByShape.template177, [
       (EN.Certificate.SharedKeys.v05754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 20), (blockIndex 176), ByShape.mark20, ByShape.mark176, ByShape.template177, [
       (EN.Certificate.SharedKeys.v05715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove69)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2176
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2208


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 177), ByShape.mark20, ByShape.mark177, ByShape.template177, [
      (EN.Certificate.SharedKeys.v05792,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 20), (blockIndex 178), ByShape.mark20, ByShape.mark178, ByShape.template177, [
       (EN.Certificate.SharedKeys.v05787,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 20), (blockIndex 179), ByShape.mark20, ByShape.mark179, ByShape.template177, [
       (EN.Certificate.SharedKeys.v05793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 20), (blockIndex 180), ByShape.mark20, ByShape.mark180, ByShape.template178, [
       (EN.Certificate.SharedKeys.v06679,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 20), (blockIndex 181), ByShape.mark20, ByShape.mark181, ByShape.template178, [
       (EN.Certificate.SharedKeys.v06678,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 20), (blockIndex 182), ByShape.mark20, ByShape.mark182, ByShape.template178, [
       (EN.Certificate.SharedKeys.v06744,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 20), (blockIndex 183), ByShape.mark20, ByShape.mark183, ByShape.template178, [
       (EN.Certificate.SharedKeys.v06719,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 20), (blockIndex 184), ByShape.mark20, ByShape.mark184, ByShape.template178, [
       (EN.Certificate.SharedKeys.v06763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 20), (blockIndex 185), ByShape.mark20, ByShape.mark185, ByShape.template178, [
       (EN.Certificate.SharedKeys.v06751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 20), (blockIndex 186), ByShape.mark20, ByShape.mark186, ByShape.template178, [
       (EN.Certificate.SharedKeys.v06750,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 20), (blockIndex 187), ByShape.mark20, ByShape.mark187, ByShape.template178, [
       (EN.Certificate.SharedKeys.v06757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 20), (blockIndex 188), ByShape.mark20, ByShape.mark188, ByShape.template179, [
       (EN.Certificate.SharedKeys.v06879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 20), (blockIndex 189), ByShape.mark20, ByShape.mark189, ByShape.template179, [
       (EN.Certificate.SharedKeys.v06878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 20), (blockIndex 190), ByShape.mark20, ByShape.mark190, ByShape.template179, [
       (EN.Certificate.SharedKeys.v06944,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 20), (blockIndex 191), ByShape.mark20, ByShape.mark191, ByShape.template179, [
       (EN.Certificate.SharedKeys.v06919,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 20), (blockIndex 192), ByShape.mark20, ByShape.mark192, ByShape.template179, [
       (EN.Certificate.SharedKeys.v06833,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 20), (blockIndex 193), ByShape.mark20, ByShape.mark193, ByShape.template179, [
       (EN.Certificate.SharedKeys.v06963,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 20), (blockIndex 194), ByShape.mark20, ByShape.mark194, ByShape.template179, [
       (EN.Certificate.SharedKeys.v06951,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 20), (blockIndex 195), ByShape.mark20, ByShape.mark195, ByShape.template179, [
       (EN.Certificate.SharedKeys.v06950,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 20), (blockIndex 196), ByShape.mark20, ByShape.mark196, ByShape.template179, [
       (EN.Certificate.SharedKeys.v06957,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 20), (blockIndex 197), ByShape.mark20, ByShape.mark197, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07230,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 20), (blockIndex 198), ByShape.mark20, ByShape.mark198, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07229,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 20), (blockIndex 199), ByShape.mark20, ByShape.mark199, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07249,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 20), (blockIndex 200), ByShape.mark20, ByShape.mark200, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07254,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 20), (blockIndex 201), ByShape.mark20, ByShape.mark201, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07272,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 20), (blockIndex 202), ByShape.mark20, ByShape.mark202, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07260,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 20), (blockIndex 203), ByShape.mark20, ByShape.mark203, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07266,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 20), (blockIndex 204), ByShape.mark20, ByShape.mark204, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07340,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 20), (blockIndex 205), ByShape.mark20, ByShape.mark205, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07339,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 20), (blockIndex 206), ByShape.mark20, ByShape.mark206, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 20), (blockIndex 207), ByShape.mark20, ByShape.mark207, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 20), (blockIndex 208), ByShape.mark20, ByShape.mark208, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07311,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2208
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2240


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 209), ByShape.mark20, ByShape.mark209, ByShape.template139, [
      (EN.Certificate.SharedKeys.v07382,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 20), (blockIndex 210), ByShape.mark20, ByShape.mark210, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07370,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 20), (blockIndex 211), ByShape.mark20, ByShape.mark211, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07376,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 20), (blockIndex 212), ByShape.mark20, ByShape.mark212, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07727,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 20), (blockIndex 213), ByShape.mark20, ByShape.mark213, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 20), (blockIndex 214), ByShape.mark20, ByShape.mark214, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 20), (blockIndex 215), ByShape.mark20, ByShape.mark215, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07791,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 20), (blockIndex 216), ByShape.mark20, ByShape.mark216, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 20), (blockIndex 217), ByShape.mark20, ByShape.mark217, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 20), (blockIndex 218), ByShape.mark20, ByShape.mark218, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 20), (blockIndex 219), ByShape.mark20, ByShape.mark219, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 20), (blockIndex 220), ByShape.mark20, ByShape.mark220, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07927,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 20), (blockIndex 221), ByShape.mark20, ByShape.mark221, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07959,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 20), (blockIndex 222), ByShape.mark20, ByShape.mark222, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07985,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 20), (blockIndex 223), ByShape.mark20, ByShape.mark223, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 20), (blockIndex 224), ByShape.mark20, ByShape.mark224, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07889,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 20), (blockIndex 225), ByShape.mark20, ByShape.mark225, ByShape.template141, [
       (EN.Certificate.SharedKeys.v08019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 20), (blockIndex 226), ByShape.mark20, ByShape.mark226, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07998,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 20), (blockIndex 227), ByShape.mark20, ByShape.mark227, ByShape.template141, [
       (EN.Certificate.SharedKeys.v08005,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 20), (blockIndex 228), ByShape.mark20, ByShape.mark228, ByShape.template141, [
       (EN.Certificate.SharedKeys.v08012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 20), (blockIndex 229), ByShape.mark20, ByShape.mark229, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 20), (blockIndex 230), ByShape.mark20, ByShape.mark230, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07726,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 20), (blockIndex 231), ByShape.mark20, ByShape.mark231, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07784,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 20), (blockIndex 232), ByShape.mark20, ByShape.mark232, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 20), (blockIndex 233), ByShape.mark20, ByShape.mark233, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 20), (blockIndex 234), ByShape.mark20, ByShape.mark234, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 20), (blockIndex 235), ByShape.mark20, ByShape.mark235, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 20), (blockIndex 236), ByShape.mark20, ByShape.mark236, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07811,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 20), (blockIndex 237), ByShape.mark20, ByShape.mark237, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07958,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 20), (blockIndex 238), ByShape.mark20, ByShape.mark238, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07926,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 20), (blockIndex 239), ByShape.mark20, ByShape.mark239, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07984,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 20), (blockIndex 240), ByShape.mark20, ByShape.mark240, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2240
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2272


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 241), ByShape.mark20, ByShape.mark241, ByShape.template143, [
      (EN.Certificate.SharedKeys.v07888,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 20), (blockIndex 242), ByShape.mark20, ByShape.mark242, ByShape.template143, [
       (EN.Certificate.SharedKeys.v08018,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 20), (blockIndex 243), ByShape.mark20, ByShape.mark243, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07997,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 20), (blockIndex 244), ByShape.mark20, ByShape.mark244, ByShape.template143, [
       (EN.Certificate.SharedKeys.v08004,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 20), (blockIndex 245), ByShape.mark20, ByShape.mark245, ByShape.template143, [
       (EN.Certificate.SharedKeys.v08011,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 20), (blockIndex 246), ByShape.mark20, ByShape.mark246, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08082,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 20), (blockIndex 247), ByShape.mark20, ByShape.mark247, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08081,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 20), (blockIndex 248), ByShape.mark20, ByShape.mark248, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08110,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 20), (blockIndex 249), ByShape.mark20, ByShape.mark249, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08115,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 20), (blockIndex 250), ByShape.mark20, ByShape.mark250, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08130,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 20), (blockIndex 251), ByShape.mark20, ByShape.mark251, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08098,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove92)]⟩,
     ⟨(blockIndex 20), (blockIndex 252), ByShape.mark20, ByShape.mark252, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08097,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove94)]⟩,
     ⟨(blockIndex 20), (blockIndex 253), ByShape.mark20, ByShape.mark253, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08121,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 20), (blockIndex 254), ByShape.mark20, ByShape.mark254, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08125,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 20), (blockIndex 255), ByShape.mark20, ByShape.mark255, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08172,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 20), (blockIndex 256), ByShape.mark20, ByShape.mark256, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08171,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 20), (blockIndex 257), ByShape.mark20, ByShape.mark257, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08200,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 20), (blockIndex 258), ByShape.mark20, ByShape.mark258, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08205,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 20), (blockIndex 259), ByShape.mark20, ByShape.mark259, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08150,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 20), (blockIndex 260), ByShape.mark20, ByShape.mark260, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 20), (blockIndex 261), ByShape.mark20, ByShape.mark261, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08188,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove98)]⟩,
     ⟨(blockIndex 20), (blockIndex 262), ByShape.mark20, ByShape.mark262, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove100)]⟩,
     ⟨(blockIndex 20), (blockIndex 263), ByShape.mark20, ByShape.mark263, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08211,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 20), (blockIndex 264), ByShape.mark20, ByShape.mark264, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08215,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 21), (blockIndex 21), ByShape.mark21, ByShape.mark21, ByShape.template146, [
       (EN.Certificate.SharedKeys.v16029,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v16538,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 21), (blockIndex 23), ByShape.mark21, ByShape.mark23, ByShape.template146, [
       (EN.Certificate.SharedKeys.v16030,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v16539,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 21), (blockIndex 24), ByShape.mark21, ByShape.mark24, ByShape.template147, [
       (EN.Certificate.SharedKeys.v04041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 21), (blockIndex 25), ByShape.mark21, ByShape.mark25, ByShape.template146, [
       (EN.Certificate.SharedKeys.v16028,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v16541,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 21), (blockIndex 26), ByShape.mark21, ByShape.mark26, ByShape.template146, [
       (EN.Certificate.SharedKeys.v16031,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v16540,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove614)]⟩,
     ⟨(blockIndex 21), (blockIndex 27), ByShape.mark21, ByShape.mark27, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16048,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 21), (blockIndex 28), ByShape.mark21, ByShape.mark28, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16053,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 21), (blockIndex 29), ByShape.mark21, ByShape.mark29, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16057,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2272
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2304


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 30), ByShape.mark21, ByShape.mark30, ByShape.template148, [
      (EN.Certificate.SharedKeys.v16058,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
      (EN.Certificate.SharedKeys.v16601,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 21), (blockIndex 31), ByShape.mark21, ByShape.mark31, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16053,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v16589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 21), (blockIndex 32), ByShape.mark21, ByShape.mark32, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16059,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 21), (blockIndex 33), ByShape.mark21, ByShape.mark33, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16059,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v16602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 21), (blockIndex 39), ByShape.mark21, ByShape.mark39, ByShape.template150, [
       (EN.Certificate.SharedKeys.v16236,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v17686,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove621)]⟩,
     ⟨(blockIndex 21), (blockIndex 41), ByShape.mark21, ByShape.mark41, ByShape.template150, [
       (EN.Certificate.SharedKeys.v16237,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v17687,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove621)]⟩,
     ⟨(blockIndex 21), (blockIndex 42), ByShape.mark21, ByShape.mark42, ByShape.template149, [
       (EN.Certificate.SharedKeys.v04040,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 21), (blockIndex 43), ByShape.mark21, ByShape.mark43, ByShape.template150, [
       (EN.Certificate.SharedKeys.v16238,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v17688,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove621)]⟩,
     ⟨(blockIndex 21), (blockIndex 44), ByShape.mark21, ByShape.mark44, ByShape.template150, [
       (EN.Certificate.SharedKeys.v16239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v17689,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove622)]⟩,
     ⟨(blockIndex 21), (blockIndex 45), ByShape.mark21, ByShape.mark45, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16307,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 21), (blockIndex 46), ByShape.mark21, ByShape.mark46, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16313,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 21), (blockIndex 47), ByShape.mark21, ByShape.mark47, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16322,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 21), (blockIndex 48), ByShape.mark21, ByShape.mark48, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16323,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 21), (blockIndex 49), ByShape.mark21, ByShape.mark49, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16318,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove624)]⟩,
     ⟨(blockIndex 21), (blockIndex 50), ByShape.mark21, ByShape.mark50, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16324,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 21), (blockIndex 51), ByShape.mark21, ByShape.mark51, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16326,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove624)]⟩,
     ⟨(blockIndex 21), (blockIndex 52), ByShape.mark21, ByShape.mark52, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17788,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 21), (blockIndex 53), ByShape.mark21, ByShape.mark53, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16445,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 21), (blockIndex 54), ByShape.mark21, ByShape.mark54, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16450,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17801,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 21), (blockIndex 55), ByShape.mark21, ByShape.mark55, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16451,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17802,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 21), (blockIndex 56), ByShape.mark21, ByShape.mark56, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16452,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 21), (blockIndex 57), ByShape.mark21, ByShape.mark57, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16453,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 21), (blockIndex 58), ByShape.mark21, ByShape.mark58, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16455,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17806,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 21), (blockIndex 59), ByShape.mark21, ByShape.mark59, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16487,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 21), (blockIndex 60), ByShape.mark21, ByShape.mark60, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17833,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 21), (blockIndex 61), ByShape.mark21, ByShape.mark61, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17837,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 21), (blockIndex 62), ByShape.mark21, ByShape.mark62, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16499,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 21), (blockIndex 63), ByShape.mark21, ByShape.mark63, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v17826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove637)]⟩,
     ⟨(blockIndex 21), (blockIndex 64), ByShape.mark21, ByShape.mark64, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16500,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17840,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 21), (blockIndex 65), ByShape.mark21, ByShape.mark65, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16500,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v17839,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 21), (blockIndex 66), ByShape.mark21, ByShape.mark66, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16502,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17840,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove637)]⟩,
     ⟨(blockIndex 21), (blockIndex 67), ByShape.mark21, ByShape.mark67, ByShape.template154, [
       (EN.Certificate.SharedKeys.v03981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2304
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2336


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 68), ByShape.mark21, ByShape.mark68, ByShape.template155, [
      (EN.Certificate.SharedKeys.v16695,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
      (EN.Certificate.SharedKeys.v18217,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 21), (blockIndex 69), ByShape.mark21, ByShape.mark69, ByShape.template154, [
       (EN.Certificate.SharedKeys.v04006,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 21), (blockIndex 70), ByShape.mark21, ByShape.mark70, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18225,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 21), (blockIndex 71), ByShape.mark21, ByShape.mark71, ByShape.template154, [
       (EN.Certificate.SharedKeys.v04025,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 21), (blockIndex 72), ByShape.mark21, ByShape.mark72, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18224,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 21), (blockIndex 73), ByShape.mark21, ByShape.mark73, ByShape.template154, [
       (EN.Certificate.SharedKeys.v04031,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 21), (blockIndex 74), ByShape.mark21, ByShape.mark74, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18226,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 21), (blockIndex 75), ByShape.mark21, ByShape.mark75, ByShape.template154, [
       (EN.Certificate.SharedKeys.v04038,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 21), (blockIndex 76), ByShape.mark21, ByShape.mark76, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18228,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 21), (blockIndex 77), ByShape.mark21, ByShape.mark77, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16706,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18230,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 21), (blockIndex 78), ByShape.mark21, ByShape.mark78, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16745,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18254,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 21), (blockIndex 79), ByShape.mark21, ByShape.mark79, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16753,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18262,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 21), (blockIndex 80), ByShape.mark21, ByShape.mark80, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18261,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 21), (blockIndex 81), ByShape.mark21, ByShape.mark81, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18263,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 21), (blockIndex 82), ByShape.mark21, ByShape.mark82, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18255,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove665)]⟩,
     ⟨(blockIndex 21), (blockIndex 83), ByShape.mark21, ByShape.mark83, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18265,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 21), (blockIndex 84), ByShape.mark21, ByShape.mark84, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18267,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 21), (blockIndex 85), ByShape.mark21, ByShape.mark85, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16913,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18634,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 21), (blockIndex 86), ByShape.mark21, ByShape.mark86, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16918,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 21), (blockIndex 87), ByShape.mark21, ByShape.mark87, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16917,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 21), (blockIndex 88), ByShape.mark21, ByShape.mark88, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16919,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 21), (blockIndex 89), ByShape.mark21, ByShape.mark89, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16921,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18647,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 21), (blockIndex 90), ByShape.mark21, ByShape.mark90, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16920,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18645,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 21), (blockIndex 91), ByShape.mark21, ByShape.mark91, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16923,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18649,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 21), (blockIndex 92), ByShape.mark21, ByShape.mark92, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16971,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18680,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 21), (blockIndex 93), ByShape.mark21, ByShape.mark93, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18689,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 21), (blockIndex 94), ByShape.mark21, ByShape.mark94, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16986,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18688,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 21), (blockIndex 95), ByShape.mark21, ByShape.mark95, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18690,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 21), (blockIndex 96), ByShape.mark21, ByShape.mark96, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16979,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18681,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove675)]⟩,
     ⟨(blockIndex 21), (blockIndex 97), ByShape.mark21, ByShape.mark97, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18693,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 21), (blockIndex 98), ByShape.mark21, ByShape.mark98, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18691,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 21), (blockIndex 99), ByShape.mark21, ByShape.mark99, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16992,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2336
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2368


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 100), ByShape.mark21, ByShape.mark100, ByShape.template159, [
      (EN.Certificate.SharedKeys.v18085,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
      (EN.Certificate.SharedKeys.v19100,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 21), (blockIndex 101), ByShape.mark21, ByShape.mark101, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18092,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19108,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 21), (blockIndex 102), ByShape.mark21, ByShape.mark102, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18098,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19115,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 21), (blockIndex 103), ByShape.mark21, ByShape.mark103, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18099,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19116,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 21), (blockIndex 104), ByShape.mark21, ByShape.mark104, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18100,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19120,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 21), (blockIndex 105), ByShape.mark21, ByShape.mark105, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18102,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19117,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 21), (blockIndex 106), ByShape.mark21, ByShape.mark106, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18103,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19119,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 21), (blockIndex 107), ByShape.mark21, ByShape.mark107, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18158,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19155,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 21), (blockIndex 108), ByShape.mark21, ByShape.mark108, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 21), (blockIndex 109), ByShape.mark21, ByShape.mark109, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18179,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19170,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 21), (blockIndex 110), ByShape.mark21, ByShape.mark110, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19171,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 21), (blockIndex 111), ByShape.mark21, ByShape.mark111, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19146,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 21), (blockIndex 112), ByShape.mark21, ByShape.mark112, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 21), (blockIndex 113), ByShape.mark21, ByShape.mark113, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18183,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19172,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 21), (blockIndex 114), ByShape.mark21, ByShape.mark114, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18184,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 21), (blockIndex 115), ByShape.mark21, ByShape.mark115, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18469,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 21), (blockIndex 116), ByShape.mark21, ByShape.mark116, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18477,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 21), (blockIndex 117), ByShape.mark21, ByShape.mark117, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18484,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19624,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 21), (blockIndex 118), ByShape.mark21, ByShape.mark118, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 21), (blockIndex 119), ByShape.mark21, ByShape.mark119, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18487,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19630,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 21), (blockIndex 120), ByShape.mark21, ByShape.mark120, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18486,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19626,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 21), (blockIndex 121), ByShape.mark21, ByShape.mark121, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18489,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19627,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 21), (blockIndex 122), ByShape.mark21, ByShape.mark122, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18490,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19629,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 21), (blockIndex 123), ByShape.mark21, ByShape.mark123, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18560,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19673,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 21), (blockIndex 124), ByShape.mark21, ByShape.mark124, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19682,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 21), (blockIndex 125), ByShape.mark21, ByShape.mark125, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19690,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 21), (blockIndex 126), ByShape.mark21, ByShape.mark126, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19691,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 21), (blockIndex 127), ByShape.mark21, ByShape.mark127, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 21), (blockIndex 128), ByShape.mark21, ByShape.mark128, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18587,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19696,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 21), (blockIndex 129), ByShape.mark21, ByShape.mark129, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18586,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19692,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 21), (blockIndex 130), ByShape.mark21, ByShape.mark130, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19693,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 21), (blockIndex 131), ByShape.mark21, ByShape.mark131, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18590,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2368
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2400


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 132), ByShape.mark21, ByShape.mark132, ByShape.template180, [
      (EN.Certificate.SharedKeys.v03980,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 21), (blockIndex 133), ByShape.mark21, ByShape.mark133, ByShape.template181, [
       (EN.Certificate.SharedKeys.v16697,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v18219,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 21), (blockIndex 134), ByShape.mark21, ByShape.mark134, ByShape.template180, [
       (EN.Certificate.SharedKeys.v04005,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 21), (blockIndex 135), ByShape.mark21, ByShape.mark135, ByShape.template181, [
       (EN.Certificate.SharedKeys.v16708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v18232,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 21), (blockIndex 136), ByShape.mark21, ByShape.mark136, ByShape.template180, [
       (EN.Certificate.SharedKeys.v04024,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 21), (blockIndex 137), ByShape.mark21, ByShape.mark137, ByShape.template181, [
       (EN.Certificate.SharedKeys.v16712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v18237,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 21), (blockIndex 138), ByShape.mark21, ByShape.mark138, ByShape.template180, [
       (EN.Certificate.SharedKeys.v04031,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 21), (blockIndex 139), ByShape.mark21, ByShape.mark139, ByShape.template181, [
       (EN.Certificate.SharedKeys.v16703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v18226,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 21), (blockIndex 140), ByShape.mark21, ByShape.mark140, ByShape.template180, [
       (EN.Certificate.SharedKeys.v04037,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 21), (blockIndex 141), ByShape.mark21, ByShape.mark141, ByShape.template181, [
       (EN.Certificate.SharedKeys.v16713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v18239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 21), (blockIndex 142), ByShape.mark21, ByShape.mark142, ByShape.template181, [
       (EN.Certificate.SharedKeys.v16715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v18241,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 21), (blockIndex 143), ByShape.mark21, ByShape.mark143, ByShape.template182, [
       (EN.Certificate.SharedKeys.v16747,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v18256,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 21), (blockIndex 144), ByShape.mark21, ByShape.mark144, ByShape.template182, [
       (EN.Certificate.SharedKeys.v16759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v18263,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 21), (blockIndex 145), ByShape.mark21, ByShape.mark145, ByShape.template182, [
       (EN.Certificate.SharedKeys.v16763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v18268,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 21), (blockIndex 146), ByShape.mark21, ByShape.mark146, ByShape.template182, [
       (EN.Certificate.SharedKeys.v16754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v18263,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 21), (blockIndex 147), ByShape.mark21, ByShape.mark147, ByShape.template182, [
       (EN.Certificate.SharedKeys.v16754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v18256,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 21), (blockIndex 148), ByShape.mark21, ByShape.mark148, ByShape.template182, [
       (EN.Certificate.SharedKeys.v16764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v18270,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 21), (blockIndex 149), ByShape.mark21, ByShape.mark149, ByShape.template182, [
       (EN.Certificate.SharedKeys.v16766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v18270,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 21), (blockIndex 150), ByShape.mark21, ByShape.mark150, ByShape.template183, [
       (EN.Certificate.SharedKeys.v16915,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v18636,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 21), (blockIndex 151), ByShape.mark21, ByShape.mark151, ByShape.template183, [
       (EN.Certificate.SharedKeys.v16925,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v18651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 21), (blockIndex 152), ByShape.mark21, ByShape.mark152, ByShape.template183, [
       (EN.Certificate.SharedKeys.v16929,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v18657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 21), (blockIndex 153), ByShape.mark21, ByShape.mark153, ByShape.template183, [
       (EN.Certificate.SharedKeys.v16919,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v18644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 21), (blockIndex 154), ByShape.mark21, ByShape.mark154, ByShape.template183, [
       (EN.Certificate.SharedKeys.v16927,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v18660,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 21), (blockIndex 155), ByShape.mark21, ByShape.mark155, ByShape.template183, [
       (EN.Certificate.SharedKeys.v16922,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v18658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 21), (blockIndex 156), ByShape.mark21, ByShape.mark156, ByShape.template183, [
       (EN.Certificate.SharedKeys.v16931,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v18662,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 21), (blockIndex 157), ByShape.mark21, ByShape.mark157, ByShape.template184, [
       (EN.Certificate.SharedKeys.v16973,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v18682,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 21), (blockIndex 158), ByShape.mark21, ByShape.mark158, ByShape.template184, [
       (EN.Certificate.SharedKeys.v16994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v18690,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 21), (blockIndex 159), ByShape.mark21, ByShape.mark159, ByShape.template184, [
       (EN.Certificate.SharedKeys.v16999,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v18696,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 21), (blockIndex 160), ByShape.mark21, ByShape.mark160, ByShape.template184, [
       (EN.Certificate.SharedKeys.v16988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v18690,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 21), (blockIndex 161), ByShape.mark21, ByShape.mark161, ByShape.template184, [
       (EN.Certificate.SharedKeys.v16981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v18682,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 21), (blockIndex 162), ByShape.mark21, ByShape.mark162, ByShape.template184, [
       (EN.Certificate.SharedKeys.v17001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v18699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove791)]⟩,
     ⟨(blockIndex 21), (blockIndex 163), ByShape.mark21, ByShape.mark163, ByShape.template184, [
       (EN.Certificate.SharedKeys.v17000,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v18697,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove791)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2400
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2432


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 164), ByShape.mark21, ByShape.mark164, ByShape.template184, [
      (EN.Certificate.SharedKeys.v17003,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove303),
      (EN.Certificate.SharedKeys.v18699,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 21), (blockIndex 165), ByShape.mark21, ByShape.mark165, ByShape.template185, [
       (EN.Certificate.SharedKeys.v18086,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v19101,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 21), (blockIndex 166), ByShape.mark21, ByShape.mark166, ByShape.template185, [
       (EN.Certificate.SharedKeys.v18093,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v19109,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 21), (blockIndex 167), ByShape.mark21, ByShape.mark167, ByShape.template185, [
       (EN.Certificate.SharedKeys.v18104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v19122,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 21), (blockIndex 168), ByShape.mark21, ByShape.mark168, ByShape.template185, [
       (EN.Certificate.SharedKeys.v18099,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v19116,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 21), (blockIndex 169), ByShape.mark21, ByShape.mark169, ByShape.template185, [
       (EN.Certificate.SharedKeys.v18105,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v19126,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 21), (blockIndex 170), ByShape.mark21, ByShape.mark170, ByShape.template185, [
       (EN.Certificate.SharedKeys.v18107,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v19123,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 21), (blockIndex 171), ByShape.mark21, ByShape.mark171, ByShape.template185, [
       (EN.Certificate.SharedKeys.v18108,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v19125,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 21), (blockIndex 172), ByShape.mark21, ByShape.mark172, ByShape.template186, [
       (EN.Certificate.SharedKeys.v18159,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v19156,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 21), (blockIndex 173), ByShape.mark21, ByShape.mark173, ByShape.template186, [
       (EN.Certificate.SharedKeys.v18174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v19164,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 21), (blockIndex 174), ByShape.mark21, ByShape.mark174, ByShape.template186, [
       (EN.Certificate.SharedKeys.v18185,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v19177,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 21), (blockIndex 175), ByShape.mark21, ByShape.mark175, ByShape.template186, [
       (EN.Certificate.SharedKeys.v18180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v19171,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 21), (blockIndex 176), ByShape.mark21, ByShape.mark176, ByShape.template186, [
       (EN.Certificate.SharedKeys.v18167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v19147,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 21), (blockIndex 177), ByShape.mark21, ByShape.mark177, ByShape.template186, [
       (EN.Certificate.SharedKeys.v18186,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v19181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 21), (blockIndex 178), ByShape.mark21, ByShape.mark178, ByShape.template186, [
       (EN.Certificate.SharedKeys.v18188,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v19178,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 21), (blockIndex 179), ByShape.mark21, ByShape.mark179, ByShape.template186, [
       (EN.Certificate.SharedKeys.v18189,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v19180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 21), (blockIndex 180), ByShape.mark21, ByShape.mark180, ByShape.template187, [
       (EN.Certificate.SharedKeys.v18470,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v19608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 21), (blockIndex 181), ByShape.mark21, ByShape.mark181, ByShape.template187, [
       (EN.Certificate.SharedKeys.v18478,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v19617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 21), (blockIndex 182), ByShape.mark21, ByShape.mark182, ByShape.template187, [
       (EN.Certificate.SharedKeys.v18491,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v19632,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 21), (blockIndex 183), ByShape.mark21, ByShape.mark183, ByShape.template187, [
       (EN.Certificate.SharedKeys.v18485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v19625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 21), (blockIndex 184), ByShape.mark21, ByShape.mark184, ByShape.template187, [
       (EN.Certificate.SharedKeys.v18493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v19637,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 21), (blockIndex 185), ByShape.mark21, ByShape.mark185, ByShape.template187, [
       (EN.Certificate.SharedKeys.v18492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v19633,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 21), (blockIndex 186), ByShape.mark21, ByShape.mark186, ByShape.template187, [
       (EN.Certificate.SharedKeys.v18495,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v19634,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 21), (blockIndex 187), ByShape.mark21, ByShape.mark187, ByShape.template187, [
       (EN.Certificate.SharedKeys.v18496,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v19636,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 21), (blockIndex 188), ByShape.mark21, ByShape.mark188, ByShape.template188, [
       (EN.Certificate.SharedKeys.v18561,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v19674,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 21), (blockIndex 189), ByShape.mark21, ByShape.mark189, ByShape.template188, [
       (EN.Certificate.SharedKeys.v18578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v19683,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 21), (blockIndex 190), ByShape.mark21, ByShape.mark190, ByShape.template188, [
       (EN.Certificate.SharedKeys.v18591,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v19698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 21), (blockIndex 191), ByShape.mark21, ByShape.mark191, ByShape.template188, [
       (EN.Certificate.SharedKeys.v18585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v19691,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 21), (blockIndex 192), ByShape.mark21, ByShape.mark192, ByShape.template188, [
       (EN.Certificate.SharedKeys.v18570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v19664,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 21), (blockIndex 193), ByShape.mark21, ByShape.mark193, ByShape.template188, [
       (EN.Certificate.SharedKeys.v18593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v19703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 21), (blockIndex 194), ByShape.mark21, ByShape.mark194, ByShape.template188, [
       (EN.Certificate.SharedKeys.v18592,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v19699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 21), (blockIndex 195), ByShape.mark21, ByShape.mark195, ByShape.template188, [
       (EN.Certificate.SharedKeys.v18595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v19700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove811)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2432
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2464


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 196), ByShape.mark21, ByShape.mark196, ByShape.template188, [
      (EN.Certificate.SharedKeys.v18596,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove324),
      (EN.Certificate.SharedKeys.v19702,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 21), (blockIndex 197), ByShape.mark21, ByShape.mark197, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18941,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 21), (blockIndex 198), ByShape.mark21, ByShape.mark198, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18955,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 21), (blockIndex 199), ByShape.mark21, ByShape.mark199, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18953,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20148,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 21), (blockIndex 200), ByShape.mark21, ByShape.mark200, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18954,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20149,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 21), (blockIndex 201), ByShape.mark21, ByShape.mark201, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18946,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20154,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 21), (blockIndex 202), ByShape.mark21, ByShape.mark202, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18956,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20151,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 21), (blockIndex 203), ByShape.mark21, ByShape.mark203, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18957,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20152,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 21), (blockIndex 204), ByShape.mark21, ByShape.mark204, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19408,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20176,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 21), (blockIndex 205), ByShape.mark21, ByShape.mark205, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19428,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 21), (blockIndex 206), ByShape.mark21, ByShape.mark206, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19426,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 21), (blockIndex 207), ByShape.mark21, ByShape.mark207, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19427,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20188,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 21), (blockIndex 208), ByShape.mark21, ByShape.mark208, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19423,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 21), (blockIndex 209), ByShape.mark21, ByShape.mark209, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19414,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 21), (blockIndex 210), ByShape.mark21, ByShape.mark210, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19429,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20190,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 21), (blockIndex 211), ByShape.mark21, ByShape.mark211, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19430,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20191,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 21), (blockIndex 212), ByShape.mark21, ByShape.mark212, ByShape.template165, [
       (EN.Certificate.SharedKeys.v18990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20416,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 21), (blockIndex 213), ByShape.mark21, ByShape.mark213, ByShape.template165, [
       (EN.Certificate.SharedKeys.v19010,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20423,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 21), (blockIndex 214), ByShape.mark21, ByShape.mark214, ByShape.template165, [
       (EN.Certificate.SharedKeys.v19008,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20428,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 21), (blockIndex 215), ByShape.mark21, ByShape.mark215, ByShape.template165, [
       (EN.Certificate.SharedKeys.v19009,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20429,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 21), (blockIndex 216), ByShape.mark21, ByShape.mark216, ByShape.template165, [
       (EN.Certificate.SharedKeys.v19001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20433,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 21), (blockIndex 217), ByShape.mark21, ByShape.mark217, ByShape.template165, [
       (EN.Certificate.SharedKeys.v18996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20419,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 21), (blockIndex 218), ByShape.mark21, ByShape.mark218, ByShape.template165, [
       (EN.Certificate.SharedKeys.v19011,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20430,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 21), (blockIndex 219), ByShape.mark21, ByShape.mark219, ByShape.template165, [
       (EN.Certificate.SharedKeys.v19012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20431,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 21), (blockIndex 220), ByShape.mark21, ByShape.mark220, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19471,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 21), (blockIndex 221), ByShape.mark21, ByShape.mark221, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20450,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 21), (blockIndex 222), ByShape.mark21, ByShape.mark222, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19496,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20455,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 21), (blockIndex 223), ByShape.mark21, ByShape.mark223, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19497,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20456,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 21), (blockIndex 224), ByShape.mark21, ByShape.mark224, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 21), (blockIndex 225), ByShape.mark21, ByShape.mark225, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19484,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20460,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 21), (blockIndex 226), ByShape.mark21, ByShape.mark226, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19478,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20446,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 21), (blockIndex 227), ByShape.mark21, ByShape.mark227, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19499,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20457,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2464
end
end
end

/- ENReplay.Batches.ProofsBlock316.B0012 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2496


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 228), ByShape.mark21, ByShape.mark228, ByShape.template166, [
      (EN.Certificate.SharedKeys.v19500,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
      (EN.Certificate.SharedKeys.v20458,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 21), (blockIndex 229), ByShape.mark21, ByShape.mark229, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20488,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 21), (blockIndex 230), ByShape.mark21, ByShape.mark230, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 21), (blockIndex 231), ByShape.mark21, ByShape.mark231, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20046,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20495,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 21), (blockIndex 232), ByShape.mark21, ByShape.mark232, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20047,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20496,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 21), (blockIndex 233), ByShape.mark21, ByShape.mark233, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20051,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20497,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 21), (blockIndex 234), ByShape.mark21, ByShape.mark234, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20048,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20468,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 21), (blockIndex 235), ByShape.mark21, ByShape.mark235, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20049,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20482,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 21), (blockIndex 236), ByShape.mark21, ByShape.mark236, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20050,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20483,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove906)]⟩,
     ⟨(blockIndex 21), (blockIndex 237), ByShape.mark21, ByShape.mark237, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20074,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20536,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 21), (blockIndex 238), ByShape.mark21, ByShape.mark238, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20540,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 21), (blockIndex 239), ByShape.mark21, ByShape.mark239, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20085,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20543,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 21), (blockIndex 240), ByShape.mark21, ByShape.mark240, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20086,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20544,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 21), (blockIndex 241), ByShape.mark21, ByShape.mark241, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20067,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20508,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 21), (blockIndex 242), ByShape.mark21, ByShape.mark242, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20090,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20545,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 21), (blockIndex 243), ByShape.mark21, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20087,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20516,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 21), (blockIndex 244), ByShape.mark21, ByShape.mark244, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20088,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20530,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 21), (blockIndex 245), ByShape.mark21, ByShape.mark245, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20089,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20531,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 21), (blockIndex 246), ByShape.mark21, ByShape.mark246, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 21), (blockIndex 247), ByShape.mark21, ByShape.mark247, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20371,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20588,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 21), (blockIndex 248), ByShape.mark21, ByShape.mark248, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20376,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20591,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 21), (blockIndex 249), ByShape.mark21, ByShape.mark249, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20377,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20592,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 21), (blockIndex 250), ByShape.mark21, ByShape.mark250, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 21), (blockIndex 251), ByShape.mark21, ByShape.mark251, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v20556,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 21), (blockIndex 252), ByShape.mark21, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v20564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 21), (blockIndex 253), ByShape.mark21, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20378,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 21), (blockIndex 254), ByShape.mark21, ByShape.mark254, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove924)]⟩,
     ⟨(blockIndex 21), (blockIndex 255), ByShape.mark21, ByShape.mark255, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 21), (blockIndex 256), ByShape.mark21, ByShape.mark256, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20400,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20646,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 21), (blockIndex 257), ByShape.mark21, ByShape.mark257, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20649,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 21), (blockIndex 258), ByShape.mark21, ByShape.mark258, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20406,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 21), (blockIndex 259), ByShape.mark21, ByShape.mark259, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20388,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2496
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2528


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 260), ByShape.mark21, ByShape.mark260, ByShape.template170, [
      (EN.Certificate.SharedKeys.v20409,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
      (EN.Certificate.SharedKeys.v20651,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 21), (blockIndex 261), ByShape.mark21, ByShape.mark261, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20396,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v20614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 21), (blockIndex 262), ByShape.mark21, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20402,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v20622,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 21), (blockIndex 263), ByShape.mark21, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20407,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20636,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 21), (blockIndex 264), ByShape.mark21, ByShape.mark264, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20408,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20637,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove930)]⟩,
     ⟨(blockIndex 24), (blockIndex 24), ByShape.mark24, ByShape.mark24, ByShape.template121, [
       (EN.Certificate.SharedKeys.v00991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 24), (blockIndex 25), ByShape.mark24, ByShape.mark25, ByShape.template122, [
       (EN.Certificate.SharedKeys.v04054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 24), (blockIndex 26), ByShape.mark24, ByShape.mark26, ByShape.template122, [
       (EN.Certificate.SharedKeys.v04060,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 24), (blockIndex 27), ByShape.mark24, ByShape.mark27, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04148,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 24), (blockIndex 28), ByShape.mark24, ByShape.mark28, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04172,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 24), (blockIndex 29), ByShape.mark24, ByShape.mark29, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04196,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 24), (blockIndex 31), ByShape.mark24, ByShape.mark31, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04178,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 24), (blockIndex 32), ByShape.mark24, ByShape.mark32, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04202,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 24), (blockIndex 33), ByShape.mark24, ByShape.mark33, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 24), (blockIndex 42), ByShape.mark24, ByShape.mark42, ByShape.template124, [
       (EN.Certificate.SharedKeys.v00992,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 24), (blockIndex 43), ByShape.mark24, ByShape.mark43, ByShape.template125, [
       (EN.Certificate.SharedKeys.v04053,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 24), (blockIndex 44), ByShape.mark24, ByShape.mark44, ByShape.template125, [
       (EN.Certificate.SharedKeys.v04059,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 24), (blockIndex 45), ByShape.mark24, ByShape.mark45, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04171,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 24), (blockIndex 46), ByShape.mark24, ByShape.mark46, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04147,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 24), (blockIndex 47), ByShape.mark24, ByShape.mark47, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04195,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 24), (blockIndex 49), ByShape.mark24, ByShape.mark49, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04176,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 50), ByShape.mark24, ByShape.mark50, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04201,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 24), (blockIndex 51), ByShape.mark24, ByShape.mark51, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 52), ByShape.mark24, ByShape.mark52, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 24), (blockIndex 53), ByShape.mark24, ByShape.mark53, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 24), (blockIndex 54), ByShape.mark24, ByShape.mark54, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 24), (blockIndex 56), ByShape.mark24, ByShape.mark56, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04623,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 24), (blockIndex 57), ByShape.mark24, ByShape.mark57, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04629,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 24), (blockIndex 58), ByShape.mark24, ByShape.mark58, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04628,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 24), (blockIndex 59), ByShape.mark24, ByShape.mark59, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04662,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 24), (blockIndex 60), ByShape.mark24, ByShape.mark60, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04661,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 61), ByShape.mark24, ByShape.mark61, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04682,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove30)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2528
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2560


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 63), ByShape.mark24, ByShape.mark63, ByShape.template128, [
      (EN.Certificate.SharedKeys.v04666,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 24), (blockIndex 64), ByShape.mark24, ByShape.mark64, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04687,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 65), ByShape.mark24, ByShape.mark65, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04692,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 24), (blockIndex 66), ByShape.mark24, ByShape.mark66, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04691,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 24), (blockIndex 67), ByShape.mark24, ByShape.mark67, ByShape.template129, [
       (EN.Certificate.SharedKeys.v00933,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 24), (blockIndex 68), ByShape.mark24, ByShape.mark68, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04813,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 24), (blockIndex 69), ByShape.mark24, ByShape.mark69, ByShape.template129, [
       (EN.Certificate.SharedKeys.v00930,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 24), (blockIndex 70), ByShape.mark24, ByShape.mark70, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 24), (blockIndex 71), ByShape.mark24, ByShape.mark71, ByShape.template129, [
       (EN.Certificate.SharedKeys.v00977,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 24), (blockIndex 72), ByShape.mark24, ByShape.mark72, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04779,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 24), (blockIndex 73), ByShape.mark24, ByShape.mark73, ByShape.template129, [
       (EN.Certificate.SharedKeys.v00976,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 24), (blockIndex 74), ByShape.mark24, ByShape.mark74, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04831,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 24), (blockIndex 75), ByShape.mark24, ByShape.mark75, ByShape.template129, [
       (EN.Certificate.SharedKeys.v00990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 24), (blockIndex 76), ByShape.mark24, ByShape.mark76, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04849,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 24), (blockIndex 77), ByShape.mark24, ByShape.mark77, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 24), (blockIndex 78), ByShape.mark24, ByShape.mark78, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 24), (blockIndex 79), ByShape.mark24, ByShape.mark79, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04876,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 24), (blockIndex 80), ByShape.mark24, ByShape.mark80, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04883,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 24), (blockIndex 81), ByShape.mark24, ByShape.mark81, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04892,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 24), (blockIndex 82), ByShape.mark24, ByShape.mark82, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04883,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 24), (blockIndex 83), ByShape.mark24, ByShape.mark83, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04897,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 24), (blockIndex 84), ByShape.mark24, ByShape.mark84, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04902,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 24), (blockIndex 85), ByShape.mark24, ByShape.mark85, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05530,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 24), (blockIndex 86), ByShape.mark24, ByShape.mark86, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 24), (blockIndex 87), ByShape.mark24, ByShape.mark87, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 24), (blockIndex 88), ByShape.mark24, ByShape.mark88, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05635,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 24), (blockIndex 89), ByShape.mark24, ByShape.mark89, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05670,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 24), (blockIndex 90), ByShape.mark24, ByShape.mark90, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05656,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 24), (blockIndex 91), ByShape.mark24, ByShape.mark91, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05677,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 24), (blockIndex 92), ByShape.mark24, ByShape.mark92, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05731,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 24), (blockIndex 93), ByShape.mark24, ByShape.mark93, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 24), (blockIndex 94), ByShape.mark24, ByShape.mark94, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05771,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2560
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2592


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 95), ByShape.mark24, ByShape.mark95, ByShape.template133, [
      (EN.Certificate.SharedKeys.v05795,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 24), (blockIndex 96), ByShape.mark24, ByShape.mark96, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05737,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 24), (blockIndex 97), ByShape.mark24, ByShape.mark97, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05814,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 24), (blockIndex 98), ByShape.mark24, ByShape.mark98, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05807,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 24), (blockIndex 99), ByShape.mark24, ByShape.mark99, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 24), (blockIndex 100), ByShape.mark24, ByShape.mark100, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 24), (blockIndex 101), ByShape.mark24, ByShape.mark101, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05527,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 24), (blockIndex 102), ByShape.mark24, ByShape.mark102, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 24), (blockIndex 103), ByShape.mark24, ByShape.mark103, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05632,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 24), (blockIndex 104), ByShape.mark24, ByShape.mark104, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05667,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 24), (blockIndex 105), ByShape.mark24, ByShape.mark105, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 24), (blockIndex 106), ByShape.mark24, ByShape.mark106, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05674,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 24), (blockIndex 107), ByShape.mark24, ByShape.mark107, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 24), (blockIndex 108), ByShape.mark24, ByShape.mark108, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05728,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 24), (blockIndex 109), ByShape.mark24, ByShape.mark109, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05768,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 24), (blockIndex 110), ByShape.mark24, ByShape.mark110, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05792,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 24), (blockIndex 111), ByShape.mark24, ByShape.mark111, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05736,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 24), (blockIndex 112), ByShape.mark24, ByShape.mark112, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05811,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 24), (blockIndex 113), ByShape.mark24, ByShape.mark113, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 24), (blockIndex 114), ByShape.mark24, ByShape.mark114, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 24), (blockIndex 115), ByShape.mark24, ByShape.mark115, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 24), (blockIndex 116), ByShape.mark24, ByShape.mark116, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06706,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 24), (blockIndex 117), ByShape.mark24, ByShape.mark117, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 24), (blockIndex 118), ByShape.mark24, ByShape.mark118, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 24), (blockIndex 119), ByShape.mark24, ByShape.mark119, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06808,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 24), (blockIndex 120), ByShape.mark24, ByShape.mark120, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 24), (blockIndex 121), ByShape.mark24, ByShape.mark121, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06789,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 24), (blockIndex 122), ByShape.mark24, ByShape.mark122, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06802,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 24), (blockIndex 123), ByShape.mark24, ByShape.mark123, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 24), (blockIndex 124), ByShape.mark24, ByShape.mark124, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06906,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 24), (blockIndex 125), ByShape.mark24, ByShape.mark125, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06938,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 24), (blockIndex 126), ByShape.mark24, ByShape.mark126, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06963,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2592
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2624


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 127), ByShape.mark24, ByShape.mark127, ByShape.template137, [
      (EN.Certificate.SharedKeys.v06852,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 24), (blockIndex 128), ByShape.mark24, ByShape.mark128, ByShape.template137, [
       (EN.Certificate.SharedKeys.v07008,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 24), (blockIndex 129), ByShape.mark24, ByShape.mark129, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 24), (blockIndex 130), ByShape.mark24, ByShape.mark130, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 24), (blockIndex 131), ByShape.mark24, ByShape.mark131, ByShape.template137, [
       (EN.Certificate.SharedKeys.v07002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 24), (blockIndex 197), ByShape.mark24, ByShape.mark197, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07243,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 24), (blockIndex 198), ByShape.mark24, ByShape.mark198, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07242,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 24), (blockIndex 199), ByShape.mark24, ByShape.mark199, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07272,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 24), (blockIndex 201), ByShape.mark24, ByShape.mark201, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07294,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 24), (blockIndex 202), ByShape.mark24, ByShape.mark202, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07289,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 24), (blockIndex 204), ByShape.mark24, ByShape.mark204, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07353,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 24), (blockIndex 205), ByShape.mark24, ByShape.mark205, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 24), (blockIndex 206), ByShape.mark24, ByShape.mark206, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 24), (blockIndex 208), ByShape.mark24, ByShape.mark208, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07322,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 24), (blockIndex 209), ByShape.mark24, ByShape.mark209, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07404,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 24), (blockIndex 210), ByShape.mark24, ByShape.mark210, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07399,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 24), (blockIndex 212), ByShape.mark24, ByShape.mark212, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 24), (blockIndex 213), ByShape.mark24, ByShape.mark213, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07778,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 24), (blockIndex 214), ByShape.mark24, ByShape.mark214, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 24), (blockIndex 216), ByShape.mark24, ByShape.mark216, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07864,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 24), (blockIndex 217), ByShape.mark24, ByShape.mark217, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 24), (blockIndex 218), ByShape.mark24, ByShape.mark218, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07858,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 24), (blockIndex 220), ByShape.mark24, ByShape.mark220, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07946,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 24), (blockIndex 221), ByShape.mark24, ByShape.mark221, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07978,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 24), (blockIndex 222), ByShape.mark24, ByShape.mark222, ByShape.template141, [
       (EN.Certificate.SharedKeys.v08019,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 24), (blockIndex 224), ByShape.mark24, ByShape.mark224, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07908,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 24), (blockIndex 225), ByShape.mark24, ByShape.mark225, ByShape.template141, [
       (EN.Certificate.SharedKeys.v08064,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 24), (blockIndex 226), ByShape.mark24, ByShape.mark226, ByShape.template141, [
       (EN.Certificate.SharedKeys.v08038,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 24), (blockIndex 227), ByShape.mark24, ByShape.mark227, ByShape.template141, [
       (EN.Certificate.SharedKeys.v08058,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 24), (blockIndex 229), ByShape.mark24, ByShape.mark229, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 24), (blockIndex 230), ByShape.mark24, ByShape.mark230, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07745,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 24), (blockIndex 231), ByShape.mark24, ByShape.mark231, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2624
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2656


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 233), ByShape.mark24, ByShape.mark233, ByShape.template142, [
      (EN.Certificate.SharedKeys.v07863,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 24), (blockIndex 234), ByShape.mark24, ByShape.mark234, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07837,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 24), (blockIndex 235), ByShape.mark24, ByShape.mark235, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 24), (blockIndex 237), ByShape.mark24, ByShape.mark237, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07977,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 24), (blockIndex 238), ByShape.mark24, ByShape.mark238, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07945,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 24), (blockIndex 239), ByShape.mark24, ByShape.mark239, ByShape.template143, [
       (EN.Certificate.SharedKeys.v08018,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 24), (blockIndex 241), ByShape.mark24, ByShape.mark241, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 24), (blockIndex 242), ByShape.mark24, ByShape.mark242, ByShape.template143, [
       (EN.Certificate.SharedKeys.v08063,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 24), (blockIndex 243), ByShape.mark24, ByShape.mark243, ByShape.template143, [
       (EN.Certificate.SharedKeys.v08037,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 24), (blockIndex 244), ByShape.mark24, ByShape.mark244, ByShape.template143, [
       (EN.Certificate.SharedKeys.v08057,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 24), (blockIndex 246), ByShape.mark24, ByShape.mark246, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 24), (blockIndex 247), ByShape.mark24, ByShape.mark247, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08103,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 24), (blockIndex 248), ByShape.mark24, ByShape.mark248, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08130,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 24), (blockIndex 250), ByShape.mark24, ByShape.mark250, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08135,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 24), (blockIndex 251), ByShape.mark24, ByShape.mark251, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove92)]⟩,
     ⟨(blockIndex 24), (blockIndex 252), ByShape.mark24, ByShape.mark252, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08103,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove94)]⟩,
     ⟨(blockIndex 24), (blockIndex 253), ByShape.mark24, ByShape.mark253, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08130,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove94)]⟩,
     ⟨(blockIndex 24), (blockIndex 255), ByShape.mark24, ByShape.mark255, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08194,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 24), (blockIndex 256), ByShape.mark24, ByShape.mark256, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 24), (blockIndex 257), ByShape.mark24, ByShape.mark257, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 24), (blockIndex 259), ByShape.mark24, ByShape.mark259, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08155,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 24), (blockIndex 260), ByShape.mark24, ByShape.mark260, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08225,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 24), (blockIndex 261), ByShape.mark24, ByShape.mark261, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08194,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove98)]⟩,
     ⟨(blockIndex 24), (blockIndex 262), ByShape.mark24, ByShape.mark262, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove100)]⟩,
     ⟨(blockIndex 24), (blockIndex 263), ByShape.mark24, ByShape.mark263, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove100)]⟩,
     ⟨(blockIndex 25), (blockIndex 25), ByShape.mark25, ByShape.mark25, ByShape.template146, [
       (EN.Certificate.SharedKeys.v16025,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v16547,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 25), (blockIndex 26), ByShape.mark25, ByShape.mark26, ByShape.template146, [
       (EN.Certificate.SharedKeys.v16026,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v16545,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove614)]⟩,
     ⟨(blockIndex 25), (blockIndex 27), ByShape.mark25, ByShape.mark27, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16049,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 25), (blockIndex 28), ByShape.mark25, ByShape.mark28, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 25), (blockIndex 29), ByShape.mark25, ByShape.mark29, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16059,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 25), (blockIndex 31), ByShape.mark25, ByShape.mark31, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16055,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v16592,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 25), (blockIndex 32), ByShape.mark25, ByShape.mark32, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16061,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2656
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2688


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 33), ByShape.mark25, ByShape.mark33, ByShape.template148, [
      (EN.Certificate.SharedKeys.v16062,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
      (EN.Certificate.SharedKeys.v16608,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 25), (blockIndex 43), ByShape.mark25, ByShape.mark43, ByShape.template150, [
       (EN.Certificate.SharedKeys.v16240,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v17691,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove621)]⟩,
     ⟨(blockIndex 25), (blockIndex 44), ByShape.mark25, ByShape.mark44, ByShape.template150, [
       (EN.Certificate.SharedKeys.v16241,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v17692,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove622)]⟩,
     ⟨(blockIndex 25), (blockIndex 45), ByShape.mark25, ByShape.mark45, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16308,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 25), (blockIndex 46), ByShape.mark25, ByShape.mark46, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16314,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 25), (blockIndex 47), ByShape.mark25, ByShape.mark47, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16324,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 25), (blockIndex 49), ByShape.mark25, ByShape.mark49, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16319,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove624)]⟩,
     ⟨(blockIndex 25), (blockIndex 50), ByShape.mark25, ByShape.mark50, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16327,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 25), (blockIndex 51), ByShape.mark25, ByShape.mark51, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17716,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 25), (blockIndex 52), ByShape.mark25, ByShape.mark52, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16440,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 25), (blockIndex 53), ByShape.mark25, ByShape.mark53, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16446,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 25), (blockIndex 54), ByShape.mark25, ByShape.mark54, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16452,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 25), (blockIndex 56), ByShape.mark25, ByShape.mark56, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16456,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17813,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 25), (blockIndex 57), ByShape.mark25, ByShape.mark57, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16457,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 25), (blockIndex 58), ByShape.mark25, ByShape.mark58, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 25), (blockIndex 59), ByShape.mark25, ByShape.mark59, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16488,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17828,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 25), (blockIndex 60), ByShape.mark25, ByShape.mark60, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16494,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17835,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 25), (blockIndex 61), ByShape.mark25, ByShape.mark61, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16500,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17840,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 25), (blockIndex 63), ByShape.mark25, ByShape.mark63, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16495,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v17830,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove637)]⟩,
     ⟨(blockIndex 25), (blockIndex 64), ByShape.mark25, ByShape.mark64, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16503,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17845,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 25), (blockIndex 65), ByShape.mark25, ByShape.mark65, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16504,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 25), (blockIndex 66), ByShape.mark25, ByShape.mark66, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16506,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17847,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 25), (blockIndex 67), ByShape.mark25, ByShape.mark67, ByShape.template154, [
       (EN.Certificate.SharedKeys.v03987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 25), (blockIndex 68), ByShape.mark25, ByShape.mark68, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18221,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 25), (blockIndex 69), ByShape.mark25, ByShape.mark69, ByShape.template154, [
       (EN.Certificate.SharedKeys.v04012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 25), (blockIndex 70), ByShape.mark25, ByShape.mark70, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18234,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 25), (blockIndex 71), ByShape.mark25, ByShape.mark71, ByShape.template154, [
       (EN.Certificate.SharedKeys.v04038,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 25), (blockIndex 72), ByShape.mark25, ByShape.mark72, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18228,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 25), (blockIndex 73), ByShape.mark25, ByShape.mark73, ByShape.template154, [
       (EN.Certificate.SharedKeys.v04037,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 25), (blockIndex 74), ByShape.mark25, ByShape.mark74, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 25), (blockIndex 75), ByShape.mark25, ByShape.mark75, ByShape.template154, [
       (EN.Certificate.SharedKeys.v04051,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 25), (blockIndex 76), ByShape.mark25, ByShape.mark76, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16716,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18246,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2688
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2720


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 77), ByShape.mark25, ByShape.mark77, ByShape.template155, [
      (EN.Certificate.SharedKeys.v16718,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
      (EN.Certificate.SharedKeys.v18248,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 25), (blockIndex 78), ByShape.mark25, ByShape.mark78, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16748,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18258,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 25), (blockIndex 79), ByShape.mark25, ByShape.mark79, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16760,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18267,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove665)]⟩,
     ⟨(blockIndex 25), (blockIndex 80), ByShape.mark25, ByShape.mark80, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18265,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 25), (blockIndex 81), ByShape.mark25, ByShape.mark81, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18270,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 25), (blockIndex 82), ByShape.mark25, ByShape.mark82, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v18260,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove665)]⟩,
     ⟨(blockIndex 25), (blockIndex 83), ByShape.mark25, ByShape.mark83, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16767,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18275,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 25), (blockIndex 84), ByShape.mark25, ByShape.mark84, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18276,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 25), (blockIndex 85), ByShape.mark25, ByShape.mark85, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16914,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v18639,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 25), (blockIndex 86), ByShape.mark25, ByShape.mark86, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16926,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18654,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 25), (blockIndex 87), ByShape.mark25, ByShape.mark87, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16921,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18647,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 25), (blockIndex 88), ByShape.mark25, ByShape.mark88, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16927,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v18660,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 25), (blockIndex 89), ByShape.mark25, ByShape.mark89, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16924,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v18672,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 25), (blockIndex 90), ByShape.mark25, ByShape.mark90, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16918,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v18665,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 25), (blockIndex 91), ByShape.mark25, ByShape.mark91, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16928,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v18674,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 25), (blockIndex 92), ByShape.mark25, ByShape.mark92, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16975,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18685,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 25), (blockIndex 93), ByShape.mark25, ByShape.mark93, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove675)]⟩,
     ⟨(blockIndex 25), (blockIndex 94), ByShape.mark25, ByShape.mark94, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18693,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 25), (blockIndex 95), ByShape.mark25, ByShape.mark95, ByShape.template158, [
       (EN.Certificate.SharedKeys.v17001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 25), (blockIndex 96), ByShape.mark25, ByShape.mark96, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16983,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18687,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove675)]⟩,
     ⟨(blockIndex 25), (blockIndex 97), ByShape.mark25, ByShape.mark97, ByShape.template158, [
       (EN.Certificate.SharedKeys.v17008,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 25), (blockIndex 98), ByShape.mark25, ByShape.mark98, ByShape.template158, [
       (EN.Certificate.SharedKeys.v17005,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 25), (blockIndex 99), ByShape.mark25, ByShape.mark99, ByShape.template158, [
       (EN.Certificate.SharedKeys.v17010,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 25), (blockIndex 100), ByShape.mark25, ByShape.mark100, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18087,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19105,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 25), (blockIndex 101), ByShape.mark25, ByShape.mark101, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18094,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19113,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 25), (blockIndex 102), ByShape.mark25, ByShape.mark102, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18100,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19120,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 25), (blockIndex 103), ByShape.mark25, ByShape.mark103, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18105,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19126,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 25), (blockIndex 104), ByShape.mark25, ByShape.mark104, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18109,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19140,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 25), (blockIndex 105), ByShape.mark25, ByShape.mark105, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18111,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19131,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 25), (blockIndex 106), ByShape.mark25, ByShape.mark106, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18112,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19138,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 25), (blockIndex 107), ByShape.mark25, ByShape.mark107, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 25), (blockIndex 108), ByShape.mark25, ByShape.mark108, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2720
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2752


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 109), ByShape.mark25, ByShape.mark109, ByShape.template160, [
      (EN.Certificate.SharedKeys.v18181,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
      (EN.Certificate.SharedKeys.v19175,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 25), (blockIndex 110), ByShape.mark25, ByShape.mark110, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18186,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 25), (blockIndex 111), ByShape.mark25, ByShape.mark111, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19151,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 25), (blockIndex 112), ByShape.mark25, ByShape.mark112, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18190,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19195,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 25), (blockIndex 113), ByShape.mark25, ByShape.mark113, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19186,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 25), (blockIndex 114), ByShape.mark25, ByShape.mark114, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 25), (blockIndex 115), ByShape.mark25, ByShape.mark115, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18472,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 25), (blockIndex 116), ByShape.mark25, ByShape.mark116, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18480,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19622,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 25), (blockIndex 117), ByShape.mark25, ByShape.mark117, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18487,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19630,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 25), (blockIndex 118), ByShape.mark25, ByShape.mark118, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19637,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 25), (blockIndex 119), ByShape.mark25, ByShape.mark119, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18502,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 25), (blockIndex 120), ByShape.mark25, ByShape.mark120, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 25), (blockIndex 121), ByShape.mark25, ByShape.mark121, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18504,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 25), (blockIndex 122), ByShape.mark25, ByShape.mark122, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18505,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 25), (blockIndex 123), ByShape.mark25, ByShape.mark123, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19679,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 25), (blockIndex 124), ByShape.mark25, ByShape.mark124, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18580,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19688,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 25), (blockIndex 125), ByShape.mark25, ByShape.mark125, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18587,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19696,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 25), (blockIndex 126), ByShape.mark25, ByShape.mark126, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 25), (blockIndex 127), ByShape.mark25, ByShape.mark127, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19669,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 25), (blockIndex 128), ByShape.mark25, ByShape.mark128, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19723,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 25), (blockIndex 129), ByShape.mark25, ByShape.mark129, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 25), (blockIndex 130), ByShape.mark25, ByShape.mark130, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 25), (blockIndex 131), ByShape.mark25, ByShape.mark131, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19721,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 25), (blockIndex 197), ByShape.mark25, ByShape.mark197, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18939,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20141,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 25), (blockIndex 198), ByShape.mark25, ByShape.mark198, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18947,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20147,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 25), (blockIndex 199), ByShape.mark25, ByShape.mark199, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18946,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20154,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 25), (blockIndex 201), ByShape.mark25, ByShape.mark201, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18944,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20165,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 25), (blockIndex 202), ByShape.mark25, ByShape.mark202, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18948,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20162,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 25), (blockIndex 204), ByShape.mark25, ByShape.mark204, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 25), (blockIndex 205), ByShape.mark25, ByShape.mark205, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19415,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20186,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 25), (blockIndex 206), ByShape.mark25, ByShape.mark206, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19414,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 25), (blockIndex 208), ByShape.mark25, ByShape.mark208, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19413,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2752
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2784


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 209), ByShape.mark25, ByShape.mark209, ByShape.template164, [
      (EN.Certificate.SharedKeys.v19411,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
      (EN.Certificate.SharedKeys.v20204,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 25), (blockIndex 210), ByShape.mark25, ByShape.mark210, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19416,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20201,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 25), (blockIndex 212), ByShape.mark25, ByShape.mark212, ByShape.template165, [
       (EN.Certificate.SharedKeys.v18988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20421,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 25), (blockIndex 213), ByShape.mark25, ByShape.mark213, ByShape.template165, [
       (EN.Certificate.SharedKeys.v19002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20427,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 25), (blockIndex 214), ByShape.mark25, ByShape.mark214, ByShape.template165, [
       (EN.Certificate.SharedKeys.v19001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20433,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 25), (blockIndex 216), ByShape.mark25, ByShape.mark216, ByShape.template165, [
       (EN.Certificate.SharedKeys.v18999,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20434,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 25), (blockIndex 217), ByShape.mark25, ByShape.mark217, ByShape.template165, [
       (EN.Certificate.SharedKeys.v18994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20420,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 25), (blockIndex 218), ByShape.mark25, ByShape.mark218, ByShape.template165, [
       (EN.Certificate.SharedKeys.v19003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20432,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 25), (blockIndex 220), ByShape.mark25, ByShape.mark220, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19468,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20448,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 25), (blockIndex 221), ByShape.mark25, ByShape.mark221, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 25), (blockIndex 222), ByShape.mark25, ByShape.mark222, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19484,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20460,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 25), (blockIndex 224), ByShape.mark25, ByShape.mark224, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19483,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20440,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 25), (blockIndex 225), ByShape.mark25, ByShape.mark225, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19481,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20461,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 25), (blockIndex 226), ByShape.mark25, ByShape.mark226, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19475,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 25), (blockIndex 227), ByShape.mark25, ByShape.mark227, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19486,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 25), (blockIndex 229), ByShape.mark25, ByShape.mark229, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20038,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20489,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 25), (blockIndex 230), ByShape.mark25, ByShape.mark230, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 25), (blockIndex 231), ByShape.mark25, ByShape.mark231, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20051,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20497,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 25), (blockIndex 233), ByShape.mark25, ByShape.mark233, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20061,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20499,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 25), (blockIndex 234), ByShape.mark25, ByShape.mark234, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20055,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20469,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 25), (blockIndex 235), ByShape.mark25, ByShape.mark235, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20059,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20484,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 25), (blockIndex 237), ByShape.mark25, ByShape.mark237, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20077,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20537,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 25), (blockIndex 238), ByShape.mark25, ByShape.mark238, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20083,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20541,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 25), (blockIndex 239), ByShape.mark25, ByShape.mark239, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20090,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20545,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 25), (blockIndex 241), ByShape.mark25, ByShape.mark241, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20070,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20509,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 25), (blockIndex 242), ByShape.mark25, ByShape.mark242, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20100,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20547,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 25), (blockIndex 243), ByShape.mark25, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20094,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20517,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 25), (blockIndex 244), ByShape.mark25, ByShape.mark244, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20098,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20532,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 25), (blockIndex 246), ByShape.mark25, ByShape.mark246, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 25), (blockIndex 247), ByShape.mark25, ByShape.mark247, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20374,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 25), (blockIndex 248), ByShape.mark25, ByShape.mark248, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 25), (blockIndex 250), ByShape.mark25, ByShape.mark250, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2784
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2816


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 251), ByShape.mark25, ByShape.mark251, ByShape.template169, [
      (EN.Certificate.SharedKeys.v20368,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove438),
      (EN.Certificate.SharedKeys.v20557,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 25), (blockIndex 252), ByShape.mark25, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20374,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v20565,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 25), (blockIndex 253), ByShape.mark25, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v20580,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 25), (blockIndex 255), ByShape.mark25, ByShape.mark255, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 25), (blockIndex 256), ByShape.mark25, ByShape.mark256, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20403,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20647,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 25), (blockIndex 257), ByShape.mark25, ByShape.mark257, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20409,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 25), (blockIndex 259), ByShape.mark25, ByShape.mark259, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20389,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 25), (blockIndex 260), ByShape.mark25, ByShape.mark260, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20411,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 25), (blockIndex 261), ByShape.mark25, ByShape.mark261, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v20615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 25), (blockIndex 262), ByShape.mark25, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20403,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v20623,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 25), (blockIndex 263), ByShape.mark25, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20409,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v20638,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 26), (blockIndex 26), ByShape.mark26, ByShape.mark26, ByShape.template146, [
       (EN.Certificate.SharedKeys.v16030,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v16544,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 26), (blockIndex 27), ByShape.mark26, ByShape.mark27, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16050,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 26), (blockIndex 28), ByShape.mark26, ByShape.mark28, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16056,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 26), (blockIndex 29), ByShape.mark26, ByShape.mark29, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16060,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 26), (blockIndex 31), ByShape.mark26, ByShape.mark31, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16056,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v16591,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 26), (blockIndex 32), ByShape.mark26, ByShape.mark32, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16063,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 26), (blockIndex 33), ByShape.mark26, ByShape.mark33, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16063,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v16607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 26), (blockIndex 44), ByShape.mark26, ByShape.mark44, ByShape.template150, [
       (EN.Certificate.SharedKeys.v16243,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v17695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove621)]⟩,
     ⟨(blockIndex 26), (blockIndex 45), ByShape.mark26, ByShape.mark45, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16309,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 26), (blockIndex 46), ByShape.mark26, ByShape.mark46, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16315,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 26), (blockIndex 47), ByShape.mark26, ByShape.mark47, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16325,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 26), (blockIndex 49), ByShape.mark26, ByShape.mark49, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16320,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17705,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove624)]⟩,
     ⟨(blockIndex 26), (blockIndex 50), ByShape.mark26, ByShape.mark50, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16328,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 26), (blockIndex 51), ByShape.mark26, ByShape.mark51, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16331,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove624)]⟩,
     ⟨(blockIndex 26), (blockIndex 52), ByShape.mark26, ByShape.mark52, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16442,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17791,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 26), (blockIndex 53), ByShape.mark26, ByShape.mark53, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16448,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 26), (blockIndex 54), ByShape.mark26, ByShape.mark54, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 26), (blockIndex 56), ByShape.mark26, ByShape.mark56, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16458,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17814,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 26), (blockIndex 57), ByShape.mark26, ByShape.mark57, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16461,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 26), (blockIndex 58), ByShape.mark26, ByShape.mark58, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16464,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 26), (blockIndex 59), ByShape.mark26, ByShape.mark59, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16489,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17829,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2816
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2848


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 60), ByShape.mark26, ByShape.mark60, ByShape.template153, [
      (EN.Certificate.SharedKeys.v16496,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
      (EN.Certificate.SharedKeys.v17836,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 26), (blockIndex 61), ByShape.mark26, ByShape.mark61, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16501,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17841,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 26), (blockIndex 63), ByShape.mark26, ByShape.mark63, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16496,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v17831,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove637)]⟩,
     ⟨(blockIndex 26), (blockIndex 64), ByShape.mark26, ByShape.mark64, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16505,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 26), (blockIndex 65), ByShape.mark26, ByShape.mark65, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16505,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v17844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 26), (blockIndex 66), ByShape.mark26, ByShape.mark66, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16508,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove637)]⟩,
     ⟨(blockIndex 26), (blockIndex 67), ByShape.mark26, ByShape.mark67, ByShape.template154, [
       (EN.Certificate.SharedKeys.v03993,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 26), (blockIndex 68), ByShape.mark26, ByShape.mark68, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 26), (blockIndex 69), ByShape.mark26, ByShape.mark69, ByShape.template154, [
       (EN.Certificate.SharedKeys.v04018,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 26), (blockIndex 70), ByShape.mark26, ByShape.mark70, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18233,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 26), (blockIndex 71), ByShape.mark26, ByShape.mark71, ByShape.template154, [
       (EN.Certificate.SharedKeys.v04045,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 26), (blockIndex 72), ByShape.mark26, ByShape.mark72, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16705,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18227,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 26), (blockIndex 73), ByShape.mark26, ByShape.mark73, ByShape.template154, [
       (EN.Certificate.SharedKeys.v04044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 26), (blockIndex 74), ByShape.mark26, ByShape.mark74, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18238,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 26), (blockIndex 75), ByShape.mark26, ByShape.mark75, ByShape.template154, [
       (EN.Certificate.SharedKeys.v04057,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 26), (blockIndex 76), ByShape.mark26, ByShape.mark76, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18243,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 26), (blockIndex 77), ByShape.mark26, ByShape.mark77, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16720,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18245,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 26), (blockIndex 78), ByShape.mark26, ByShape.mark78, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16749,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18257,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 26), (blockIndex 79), ByShape.mark26, ByShape.mark79, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18266,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove665)]⟩,
     ⟨(blockIndex 26), (blockIndex 80), ByShape.mark26, ByShape.mark80, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18264,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 26), (blockIndex 81), ByShape.mark26, ByShape.mark81, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16765,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18269,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 26), (blockIndex 82), ByShape.mark26, ByShape.mark82, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v18259,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove665)]⟩,
     ⟨(blockIndex 26), (blockIndex 83), ByShape.mark26, ByShape.mark83, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16768,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18272,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 26), (blockIndex 84), ByShape.mark26, ByShape.mark84, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16771,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18274,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 26), (blockIndex 85), ByShape.mark26, ByShape.mark85, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16915,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v18638,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 26), (blockIndex 86), ByShape.mark26, ByShape.mark86, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16927,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 26), (blockIndex 87), ByShape.mark26, ByShape.mark87, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16922,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18646,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 26), (blockIndex 88), ByShape.mark26, ByShape.mark88, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16930,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18659,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 26), (blockIndex 89), ByShape.mark26, ByShape.mark89, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16925,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v18669,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 26), (blockIndex 90), ByShape.mark26, ByShape.mark90, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16919,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v18664,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 26), (blockIndex 91), ByShape.mark26, ByShape.mark91, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16931,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v18671,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 26), (blockIndex 92), ByShape.mark26, ByShape.mark92, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16976,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18684,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2848
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2880


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 93), ByShape.mark26, ByShape.mark93, ByShape.template158, [
      (EN.Certificate.SharedKeys.v16997,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
      (EN.Certificate.SharedKeys.v18694,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove675)]⟩,
     ⟨(blockIndex 26), (blockIndex 94), ByShape.mark26, ByShape.mark94, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18692,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 26), (blockIndex 95), ByShape.mark26, ByShape.mark95, ByShape.template158, [
       (EN.Certificate.SharedKeys.v17002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 26), (blockIndex 96), ByShape.mark26, ByShape.mark96, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16984,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18686,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove675)]⟩,
     ⟨(blockIndex 26), (blockIndex 97), ByShape.mark26, ByShape.mark97, ByShape.template158, [
       (EN.Certificate.SharedKeys.v17009,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 26), (blockIndex 98), ByShape.mark26, ByShape.mark98, ByShape.template158, [
       (EN.Certificate.SharedKeys.v17006,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 26), (blockIndex 99), ByShape.mark26, ByShape.mark99, ByShape.template158, [
       (EN.Certificate.SharedKeys.v17012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18706,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 26), (blockIndex 100), ByShape.mark26, ByShape.mark100, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18088,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19106,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 26), (blockIndex 101), ByShape.mark26, ByShape.mark101, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18095,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19114,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 26), (blockIndex 102), ByShape.mark26, ByShape.mark102, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18101,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19121,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 26), (blockIndex 103), ByShape.mark26, ByShape.mark103, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18106,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19127,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 26), (blockIndex 104), ByShape.mark26, ByShape.mark104, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18110,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19141,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 26), (blockIndex 105), ByShape.mark26, ByShape.mark105, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18114,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19132,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 26), (blockIndex 106), ByShape.mark26, ByShape.mark106, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18115,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19139,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 26), (blockIndex 107), ByShape.mark26, ByShape.mark107, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 26), (blockIndex 108), ByShape.mark26, ByShape.mark108, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18176,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 26), (blockIndex 109), ByShape.mark26, ByShape.mark109, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19176,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 26), (blockIndex 110), ByShape.mark26, ByShape.mark110, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 26), (blockIndex 111), ByShape.mark26, ByShape.mark111, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19152,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 26), (blockIndex 112), ByShape.mark26, ByShape.mark112, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18191,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19196,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 26), (blockIndex 113), ByShape.mark26, ByShape.mark113, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18195,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 26), (blockIndex 114), ByShape.mark26, ByShape.mark114, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18196,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19194,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 26), (blockIndex 115), ByShape.mark26, ByShape.mark115, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18473,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 26), (blockIndex 116), ByShape.mark26, ByShape.mark116, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18481,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19623,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 26), (blockIndex 117), ByShape.mark26, ByShape.mark117, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18488,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19631,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 26), (blockIndex 118), ByShape.mark26, ByShape.mark118, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18494,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19638,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 26), (blockIndex 119), ByShape.mark26, ByShape.mark119, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18503,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 26), (blockIndex 120), ByShape.mark26, ByShape.mark120, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18499,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 26), (blockIndex 121), ByShape.mark26, ByShape.mark121, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18507,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19649,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 26), (blockIndex 122), ByShape.mark26, ByShape.mark122, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18508,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19656,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 26), (blockIndex 123), ByShape.mark26, ByShape.mark123, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19680,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 26), (blockIndex 124), ByShape.mark26, ByShape.mark124, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19689,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2880
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2912


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 125), ByShape.mark26, ByShape.mark125, ByShape.template162, [
      (EN.Certificate.SharedKeys.v18588,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
      (EN.Certificate.SharedKeys.v19697,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 26), (blockIndex 126), ByShape.mark26, ByShape.mark126, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 26), (blockIndex 127), ByShape.mark26, ByShape.mark127, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19670,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 26), (blockIndex 128), ByShape.mark26, ByShape.mark128, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19724,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 26), (blockIndex 129), ByShape.mark26, ByShape.mark129, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18599,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 26), (blockIndex 130), ByShape.mark26, ByShape.mark130, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 26), (blockIndex 131), ByShape.mark26, ByShape.mark131, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 26), (blockIndex 197), ByShape.mark26, ByShape.mark197, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18940,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20140,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 26), (blockIndex 198), ByShape.mark26, ByShape.mark198, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18951,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20146,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 26), (blockIndex 199), ByShape.mark26, ByShape.mark199, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18950,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20153,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 26), (blockIndex 201), ByShape.mark26, ByShape.mark201, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18945,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20164,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 26), (blockIndex 202), ByShape.mark26, ByShape.mark202, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18952,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 26), (blockIndex 204), ByShape.mark26, ByShape.mark204, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19406,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20179,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 26), (blockIndex 205), ByShape.mark26, ByShape.mark205, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19420,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20185,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 26), (blockIndex 206), ByShape.mark26, ByShape.mark206, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19419,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 26), (blockIndex 208), ByShape.mark26, ByShape.mark208, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19418,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20172,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 26), (blockIndex 209), ByShape.mark26, ByShape.mark209, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19412,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20203,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 26), (blockIndex 210), ByShape.mark26, ByShape.mark210, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19421,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20200,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 26), (blockIndex 212), ByShape.mark26, ByShape.mark212, ByShape.template165, [
       (EN.Certificate.SharedKeys.v18989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20420,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 26), (blockIndex 213), ByShape.mark26, ByShape.mark213, ByShape.template165, [
       (EN.Certificate.SharedKeys.v19006,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20426,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 26), (blockIndex 214), ByShape.mark26, ByShape.mark214, ByShape.template165, [
       (EN.Certificate.SharedKeys.v19005,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20432,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 26), (blockIndex 216), ByShape.mark26, ByShape.mark216, ByShape.template165, [
       (EN.Certificate.SharedKeys.v19000,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20435,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 26), (blockIndex 217), ByShape.mark26, ByShape.mark217, ByShape.template165, [
       (EN.Certificate.SharedKeys.v18995,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20421,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 26), (blockIndex 218), ByShape.mark26, ByShape.mark218, ByShape.template165, [
       (EN.Certificate.SharedKeys.v19007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20433,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 26), (blockIndex 220), ByShape.mark26, ByShape.mark220, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19469,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 26), (blockIndex 221), ByShape.mark26, ByShape.mark221, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19490,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20453,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 26), (blockIndex 222), ByShape.mark26, ByShape.mark222, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19489,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 26), (blockIndex 224), ByShape.mark26, ByShape.mark224, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19488,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20440,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 26), (blockIndex 225), ByShape.mark26, ByShape.mark225, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19482,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20462,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 26), (blockIndex 226), ByShape.mark26, ByShape.mark226, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19476,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20448,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 26), (blockIndex 227), ByShape.mark26, ByShape.mark227, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19491,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20460,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 26), (blockIndex 229), ByShape.mark26, ByShape.mark229, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20039,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20490,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2912
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2944


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 230), ByShape.mark26, ByShape.mark230, ByShape.template167, [
      (EN.Certificate.SharedKeys.v20045,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
      (EN.Certificate.SharedKeys.v20494,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 26), (blockIndex 231), ByShape.mark26, ByShape.mark231, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20052,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 26), (blockIndex 233), ByShape.mark26, ByShape.mark233, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20062,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20500,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 26), (blockIndex 234), ByShape.mark26, ByShape.mark234, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20056,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20470,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 26), (blockIndex 235), ByShape.mark26, ByShape.mark235, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20060,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 26), (blockIndex 237), ByShape.mark26, ByShape.mark237, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20078,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20538,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 26), (blockIndex 238), ByShape.mark26, ByShape.mark238, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20084,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20542,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 26), (blockIndex 239), ByShape.mark26, ByShape.mark239, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20091,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20546,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 26), (blockIndex 241), ByShape.mark26, ByShape.mark241, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20071,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20510,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 26), (blockIndex 242), ByShape.mark26, ByShape.mark242, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20101,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20548,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 26), (blockIndex 243), ByShape.mark26, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20095,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20518,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 26), (blockIndex 244), ByShape.mark26, ByShape.mark244, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20099,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20533,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 26), (blockIndex 246), ByShape.mark26, ByShape.mark246, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20369,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20586,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 26), (blockIndex 247), ByShape.mark26, ByShape.mark247, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20375,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20590,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 26), (blockIndex 248), ByShape.mark26, ByShape.mark248, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 26), (blockIndex 250), ByShape.mark26, ByShape.mark250, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v20596,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 26), (blockIndex 251), ByShape.mark26, ByShape.mark251, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20369,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v20558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 26), (blockIndex 252), ByShape.mark26, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20375,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v20566,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 26), (blockIndex 253), ByShape.mark26, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v20381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v20581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 26), (blockIndex 255), ByShape.mark26, ByShape.mark255, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20398,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 26), (blockIndex 256), ByShape.mark26, ByShape.mark256, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20404,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 26), (blockIndex 257), ByShape.mark26, ByShape.mark257, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20410,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 26), (blockIndex 259), ByShape.mark26, ByShape.mark259, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20390,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 26), (blockIndex 260), ByShape.mark26, ByShape.mark260, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20412,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v20654,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 26), (blockIndex 261), ByShape.mark26, ByShape.mark261, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20398,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v20616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 26), (blockIndex 262), ByShape.mark26, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20404,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v20624,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 26), (blockIndex 263), ByShape.mark26, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20410,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v20639,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove929)]⟩,
     ⟨(blockIndex 27), (blockIndex 27), ByShape.mark27, ByShape.mark27, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16075,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v16641,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove616)]⟩,
     ⟨(blockIndex 27), (blockIndex 28), ByShape.mark27, ByShape.mark28, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16076,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v16643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove616)]⟩,
     ⟨(blockIndex 27), (blockIndex 29), ByShape.mark27, ByShape.mark29, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16077,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v16644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove616)]⟩,
     ⟨(blockIndex 27), (blockIndex 31), ByShape.mark27, ByShape.mark31, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16076,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v16642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 27), (blockIndex 32), ByShape.mark27, ByShape.mark32, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16078,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v16646,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove616)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2944
end
end
end
