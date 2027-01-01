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
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock345MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P061

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock345.B0027 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15360


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 96), (blockIndex 245), ByShape.mark96, ByShape.mark245, ByShape.template198, [
      (EN.Certificate.SharedKeys.v37907,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
      (EN.Certificate.SharedKeys.v39687,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 96), (blockIndex 246), ByShape.mark96, ByShape.mark246, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39665,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 96), (blockIndex 247), ByShape.mark96, ByShape.mark247, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37911,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39690,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 96), (blockIndex 248), ByShape.mark96, ByShape.mark248, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove412),
       (EN.Certificate.SharedKeys.v39615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 96), (blockIndex 249), ByShape.mark96, ByShape.mark249, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 96), (blockIndex 250), ByShape.mark96, ByShape.mark250, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 96), (blockIndex 251), ByShape.mark96, ByShape.mark251, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37912,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 96), (blockIndex 252), ByShape.mark96, ByShape.mark252, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39672,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 96), (blockIndex 253), ByShape.mark96, ByShape.mark253, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove412),
       (EN.Certificate.SharedKeys.v39638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 96), (blockIndex 254), ByShape.mark96, ByShape.mark254, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove412),
       (EN.Certificate.SharedKeys.v39648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 96), (blockIndex 255), ByShape.mark96, ByShape.mark255, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 96), (blockIndex 256), ByShape.mark96, ByShape.mark256, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 96), (blockIndex 257), ByShape.mark96, ByShape.mark257, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 96), (blockIndex 258), ByShape.mark96, ByShape.mark258, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 96), (blockIndex 259), ByShape.mark96, ByShape.mark259, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 96), (blockIndex 260), ByShape.mark96, ByShape.mark260, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 96), (blockIndex 261), ByShape.mark96, ByShape.mark261, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 96), (blockIndex 262), ByShape.mark96, ByShape.mark262, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22976,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 96), (blockIndex 263), ByShape.mark96, ByShape.mark263, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 96), (blockIndex 264), ByShape.mark96, ByShape.mark264, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 96), (blockIndex 265), ByShape.mark96, ByShape.mark265, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 96), (blockIndex 266), ByShape.mark96, ByShape.mark266, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 96), (blockIndex 267), ByShape.mark96, ByShape.mark267, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 96), (blockIndex 268), ByShape.mark96, ByShape.mark268, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 96), (blockIndex 269), ByShape.mark96, ByShape.mark269, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 96), (blockIndex 270), ByShape.mark96, ByShape.mark270, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 96), (blockIndex 271), ByShape.mark96, ByShape.mark271, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 96), (blockIndex 272), ByShape.mark96, ByShape.mark272, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 96), (blockIndex 273), ByShape.mark96, ByShape.mark273, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 96), (blockIndex 274), ByShape.mark96, ByShape.mark274, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27094,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38947,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 96), (blockIndex 275), ByShape.mark96, ByShape.mark275, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38949,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 96), (blockIndex 276), ByShape.mark96, ByShape.mark276, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15360
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15392


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 96), (blockIndex 277), ByShape.mark96, ByShape.mark277, ByShape.template201, [
      (EN.Certificate.SharedKeys.v27112,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
      (EN.Certificate.SharedKeys.v38952,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 96), (blockIndex 278), ByShape.mark96, ByShape.mark278, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38953,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 96), (blockIndex 279), ByShape.mark96, ByShape.mark279, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 96), (blockIndex 280), ByShape.mark96, ByShape.mark280, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 96), (blockIndex 281), ByShape.mark96, ByShape.mark281, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38936,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 96), (blockIndex 282), ByShape.mark96, ByShape.mark282, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 96), (blockIndex 283), ByShape.mark96, ByShape.mark283, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38935,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 96), (blockIndex 284), ByShape.mark96, ByShape.mark284, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 96), (blockIndex 285), ByShape.mark96, ByShape.mark285, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 96), (blockIndex 286), ByShape.mark96, ByShape.mark286, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 96), (blockIndex 287), ByShape.mark96, ByShape.mark287, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 96), (blockIndex 288), ByShape.mark96, ByShape.mark288, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 96), (blockIndex 289), ByShape.mark96, ByShape.mark289, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39118,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 96), (blockIndex 290), ByShape.mark96, ByShape.mark290, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 96), (blockIndex 291), ByShape.mark96, ByShape.mark291, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 96), (blockIndex 292), ByShape.mark96, ByShape.mark292, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 96), (blockIndex 293), ByShape.mark96, ByShape.mark293, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 96), (blockIndex 294), ByShape.mark96, ByShape.mark294, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 96), (blockIndex 295), ByShape.mark96, ByShape.mark295, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39254,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 96), (blockIndex 296), ByShape.mark96, ByShape.mark296, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30560,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 96), (blockIndex 297), ByShape.mark96, ByShape.mark297, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30536,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 96), (blockIndex 298), ByShape.mark96, ByShape.mark298, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 96), (blockIndex 299), ByShape.mark96, ByShape.mark299, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30566,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 96), (blockIndex 300), ByShape.mark96, ByShape.mark300, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30576,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 96), (blockIndex 301), ByShape.mark96, ByShape.mark301, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30526,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39243,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 96), (blockIndex 302), ByShape.mark96, ByShape.mark302, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39209,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 96), (blockIndex 303), ByShape.mark96, ByShape.mark303, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 96), (blockIndex 304), ByShape.mark96, ByShape.mark304, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30577,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39219,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 96), (blockIndex 305), ByShape.mark96, ByShape.mark305, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 96), (blockIndex 306), ByShape.mark96, ByShape.mark306, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39427,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 96), (blockIndex 307), ByShape.mark96, ByShape.mark307, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 96), (blockIndex 308), ByShape.mark96, ByShape.mark308, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39430,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15392
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15424


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 96), (blockIndex 309), ByShape.mark96, ByShape.mark309, ByShape.template204, [
      (EN.Certificate.SharedKeys.v36845,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
      (EN.Certificate.SharedKeys.v39367,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 96), (blockIndex 310), ByShape.mark96, ByShape.mark310, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 96), (blockIndex 311), ByShape.mark96, ByShape.mark311, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 96), (blockIndex 312), ByShape.mark96, ByShape.mark312, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 96), (blockIndex 313), ByShape.mark96, ByShape.mark313, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 96), (blockIndex 314), ByShape.mark96, ByShape.mark314, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 96), (blockIndex 315), ByShape.mark96, ByShape.mark315, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 96), (blockIndex 316), ByShape.mark96, ByShape.mark316, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 96), (blockIndex 317), ByShape.mark96, ByShape.mark317, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 96), (blockIndex 318), ByShape.mark96, ByShape.mark318, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 96), (blockIndex 319), ByShape.mark96, ByShape.mark319, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 96), (blockIndex 320), ByShape.mark96, ByShape.mark320, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 96), (blockIndex 321), ByShape.mark96, ByShape.mark321, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 96), (blockIndex 322), ByShape.mark96, ByShape.mark322, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove596),
       (EN.Certificate.SharedKeys.v39536,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 96), (blockIndex 323), ByShape.mark96, ByShape.mark323, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 96), (blockIndex 324), ByShape.mark96, ByShape.mark324, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove596),
       (EN.Certificate.SharedKeys.v39547,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 96), (blockIndex 325), ByShape.mark96, ByShape.mark325, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove596),
       (EN.Certificate.SharedKeys.v39524,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 96), (blockIndex 326), ByShape.mark96, ByShape.mark326, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39557,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 96), (blockIndex 327), ByShape.mark96, ByShape.mark327, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37960,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 96), (blockIndex 328), ByShape.mark96, ByShape.mark328, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37967,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 96), (blockIndex 329), ByShape.mark96, ByShape.mark329, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37931,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 96), (blockIndex 330), ByShape.mark96, ByShape.mark330, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 96), (blockIndex 331), ByShape.mark96, ByShape.mark331, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37955,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 96), (blockIndex 332), ByShape.mark96, ByShape.mark332, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37974,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 96), (blockIndex 333), ByShape.mark96, ByShape.mark333, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37975,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 96), (blockIndex 334), ByShape.mark96, ByShape.mark334, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37963,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove599),
       (EN.Certificate.SharedKeys.v39732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 96), (blockIndex 335), ByShape.mark96, ByShape.mark335, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37942,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 96), (blockIndex 336), ByShape.mark96, ByShape.mark336, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove599),
       (EN.Certificate.SharedKeys.v39743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 96), (blockIndex 337), ByShape.mark96, ByShape.mark337, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove599),
       (EN.Certificate.SharedKeys.v39707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 96), (blockIndex 338), ByShape.mark96, ByShape.mark338, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37973,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 97), (blockIndex 97), ByShape.mark97, ByShape.mark97, ByShape.template152, [
       (EN.Certificate.SharedKeys.v03023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 97), (blockIndex 98), ByShape.mark97, ByShape.mark98, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15424
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15456


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 97), (blockIndex 99), ByShape.mark97, ByShape.mark99, ByShape.template152, [
      (EN.Certificate.SharedKeys.v03039,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 97), (blockIndex 100), ByShape.mark97, ByShape.mark100, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 97), (blockIndex 101), ByShape.mark97, ByShape.mark101, ByShape.template152, [
       (EN.Certificate.SharedKeys.v03036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 97), (blockIndex 102), ByShape.mark97, ByShape.mark102, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 97), (blockIndex 103), ByShape.mark97, ByShape.mark103, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 97), (blockIndex 104), ByShape.mark97, ByShape.mark104, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 97), (blockIndex 105), ByShape.mark97, ByShape.mark105, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 97), (blockIndex 106), ByShape.mark97, ByShape.mark106, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10103,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 97), (blockIndex 107), ByShape.mark97, ByShape.mark107, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 97), (blockIndex 108), ByShape.mark97, ByShape.mark108, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 97), (blockIndex 109), ByShape.mark97, ByShape.mark109, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 97), (blockIndex 110), ByShape.mark97, ByShape.mark110, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 97), (blockIndex 111), ByShape.mark97, ByShape.mark111, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 97), (blockIndex 112), ByShape.mark97, ByShape.mark112, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10201,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 97), (blockIndex 113), ByShape.mark97, ByShape.mark113, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 97), (blockIndex 114), ByShape.mark97, ByShape.mark114, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10506,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 97), (blockIndex 115), ByShape.mark97, ByShape.mark115, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10499,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 97), (blockIndex 116), ByShape.mark97, ByShape.mark116, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10513,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 97), (blockIndex 117), ByShape.mark97, ByShape.mark117, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 97), (blockIndex 118), ByShape.mark97, ByShape.mark118, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10492,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 97), (blockIndex 119), ByShape.mark97, ByShape.mark119, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10485,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 97), (blockIndex 120), ByShape.mark97, ByShape.mark120, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10520,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 97), (blockIndex 121), ByShape.mark97, ByShape.mark121, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10527,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 97), (blockIndex 122), ByShape.mark97, ByShape.mark122, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 97), (blockIndex 123), ByShape.mark97, ByShape.mark123, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 97), (blockIndex 124), ByShape.mark97, ByShape.mark124, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 97), (blockIndex 125), ByShape.mark97, ByShape.mark125, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 97), (blockIndex 126), ByShape.mark97, ByShape.mark126, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 97), (blockIndex 127), ByShape.mark97, ByShape.mark127, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11425,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 97), (blockIndex 128), ByShape.mark97, ByShape.mark128, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11438,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 97), (blockIndex 129), ByShape.mark97, ByShape.mark129, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 97), (blockIndex 130), ByShape.mark97, ByShape.mark130, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15456
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15488


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 97), (blockIndex 131), ByShape.mark97, ByShape.mark131, ByShape.template156, [
      (EN.Certificate.SharedKeys.v11452,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 97), (blockIndex 132), ByShape.mark97, ByShape.mark132, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 97), (blockIndex 133), ByShape.mark97, ByShape.mark133, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 97), (blockIndex 134), ByShape.mark97, ByShape.mark134, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 97), (blockIndex 135), ByShape.mark97, ByShape.mark135, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 97), (blockIndex 136), ByShape.mark97, ByShape.mark136, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 97), (blockIndex 137), ByShape.mark97, ByShape.mark137, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 97), (blockIndex 138), ByShape.mark97, ByShape.mark138, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 97), (blockIndex 139), ByShape.mark97, ByShape.mark139, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 97), (blockIndex 140), ByShape.mark97, ByShape.mark140, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 97), (blockIndex 141), ByShape.mark97, ByShape.mark141, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 97), (blockIndex 142), ByShape.mark97, ByShape.mark142, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13210,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 97), (blockIndex 143), ByShape.mark97, ByShape.mark143, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 97), (blockIndex 144), ByShape.mark97, ByShape.mark144, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 97), (blockIndex 145), ByShape.mark97, ByShape.mark145, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13255,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 97), (blockIndex 146), ByShape.mark97, ByShape.mark146, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 97), (blockIndex 147), ByShape.mark97, ByShape.mark147, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 97), (blockIndex 148), ByShape.mark97, ByShape.mark148, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 97), (blockIndex 149), ByShape.mark97, ByShape.mark149, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 97), (blockIndex 150), ByShape.mark97, ByShape.mark150, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 97), (blockIndex 151), ByShape.mark97, ByShape.mark151, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 97), (blockIndex 152), ByShape.mark97, ByShape.mark152, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 97), (blockIndex 153), ByShape.mark97, ByShape.mark153, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13690,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 97), (blockIndex 154), ByShape.mark97, ByShape.mark154, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 97), (blockIndex 155), ByShape.mark97, ByShape.mark155, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 97), (blockIndex 156), ByShape.mark97, ByShape.mark156, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 97), (blockIndex 157), ByShape.mark97, ByShape.mark157, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13671,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 97), (blockIndex 158), ByShape.mark97, ByShape.mark158, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 97), (blockIndex 159), ByShape.mark97, ByShape.mark159, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13711,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 97), (blockIndex 160), ByShape.mark97, ByShape.mark160, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 97), (blockIndex 161), ByShape.mark97, ByShape.mark161, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 97), (blockIndex 162), ByShape.mark97, ByShape.mark162, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14131,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15488
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15520


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 97), (blockIndex 163), ByShape.mark97, ByShape.mark163, ByShape.template160, [
      (EN.Certificate.SharedKeys.v14185,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 97), (blockIndex 164), ByShape.mark97, ByShape.mark164, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 97), (blockIndex 165), ByShape.mark97, ByShape.mark165, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14138,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 97), (blockIndex 166), ByShape.mark97, ByShape.mark166, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14243,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 97), (blockIndex 167), ByShape.mark97, ByShape.mark167, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 97), (blockIndex 168), ByShape.mark97, ByShape.mark168, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14250,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 97), (blockIndex 169), ByShape.mark97, ByShape.mark169, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 97), (blockIndex 170), ByShape.mark97, ByShape.mark170, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 97), (blockIndex 171), ByShape.mark97, ByShape.mark171, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 97), (blockIndex 172), ByShape.mark97, ByShape.mark172, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 97), (blockIndex 173), ByShape.mark97, ByShape.mark173, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 97), (blockIndex 174), ByShape.mark97, ByShape.mark174, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 97), (blockIndex 175), ByShape.mark97, ByShape.mark175, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 97), (blockIndex 176), ByShape.mark97, ByShape.mark176, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02962,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 97), (blockIndex 177), ByShape.mark97, ByShape.mark177, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 97), (blockIndex 178), ByShape.mark97, ByShape.mark178, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02962,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 97), (blockIndex 179), ByShape.mark97, ByShape.mark179, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 97), (blockIndex 180), ByShape.mark97, ByShape.mark180, ByShape.template161, [
       (EN.Certificate.SharedKeys.v03024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 97), (blockIndex 181), ByShape.mark97, ByShape.mark181, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 97), (blockIndex 182), ByShape.mark97, ByShape.mark182, ByShape.template161, [
       (EN.Certificate.SharedKeys.v03038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 97), (blockIndex 183), ByShape.mark97, ByShape.mark183, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 97), (blockIndex 184), ByShape.mark97, ByShape.mark184, ByShape.template161, [
       (EN.Certificate.SharedKeys.v03038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 97), (blockIndex 185), ByShape.mark97, ByShape.mark185, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 97), (blockIndex 186), ByShape.mark97, ByShape.mark186, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 97), (blockIndex 187), ByShape.mark97, ByShape.mark187, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10125,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 97), (blockIndex 188), ByShape.mark97, ByShape.mark188, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10085,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 97), (blockIndex 189), ByShape.mark97, ByShape.mark189, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 97), (blockIndex 190), ByShape.mark97, ByShape.mark190, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 97), (blockIndex 191), ByShape.mark97, ByShape.mark191, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 97), (blockIndex 192), ByShape.mark97, ByShape.mark192, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 97), (blockIndex 193), ByShape.mark97, ByShape.mark193, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 97), (blockIndex 194), ByShape.mark97, ByShape.mark194, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15520
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15552


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 97), (blockIndex 195), ByShape.mark97, ByShape.mark195, ByShape.template163, [
      (EN.Certificate.SharedKeys.v10198,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 97), (blockIndex 196), ByShape.mark97, ByShape.mark196, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 97), (blockIndex 197), ByShape.mark97, ByShape.mark197, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12615,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 97), (blockIndex 198), ByShape.mark97, ByShape.mark198, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 97), (blockIndex 199), ByShape.mark97, ByShape.mark199, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 97), (blockIndex 200), ByShape.mark97, ByShape.mark200, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 97), (blockIndex 201), ByShape.mark97, ByShape.mark201, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 97), (blockIndex 202), ByShape.mark97, ByShape.mark202, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 97), (blockIndex 203), ByShape.mark97, ByShape.mark203, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 97), (blockIndex 204), ByShape.mark97, ByShape.mark204, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 97), (blockIndex 205), ByShape.mark97, ByShape.mark205, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13209,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 97), (blockIndex 206), ByShape.mark97, ByShape.mark206, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 97), (blockIndex 207), ByShape.mark97, ByShape.mark207, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 97), (blockIndex 208), ByShape.mark97, ByShape.mark208, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13254,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 97), (blockIndex 209), ByShape.mark97, ByShape.mark209, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13254,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 97), (blockIndex 210), ByShape.mark97, ByShape.mark210, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 97), (blockIndex 211), ByShape.mark97, ByShape.mark211, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 97), (blockIndex 212), ByShape.mark97, ByShape.mark212, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 97), (blockIndex 213), ByShape.mark97, ByShape.mark213, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 97), (blockIndex 214), ByShape.mark97, ByShape.mark214, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 97), (blockIndex 215), ByShape.mark97, ByShape.mark215, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10503,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 97), (blockIndex 216), ByShape.mark97, ByShape.mark216, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 97), (blockIndex 217), ByShape.mark97, ByShape.mark217, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10510,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 97), (blockIndex 218), ByShape.mark97, ByShape.mark218, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10496,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 97), (blockIndex 219), ByShape.mark97, ByShape.mark219, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10475,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 97), (blockIndex 220), ByShape.mark97, ByShape.mark220, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10517,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 97), (blockIndex 221), ByShape.mark97, ByShape.mark221, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10489,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 97), (blockIndex 222), ByShape.mark97, ByShape.mark222, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10482,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 97), (blockIndex 223), ByShape.mark97, ByShape.mark223, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10524,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 97), (blockIndex 224), ByShape.mark97, ByShape.mark224, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 97), (blockIndex 225), ByShape.mark97, ByShape.mark225, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 97), (blockIndex 226), ByShape.mark97, ByShape.mark226, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15552
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15584


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 97), (blockIndex 227), ByShape.mark97, ByShape.mark227, ByShape.template167, [
      (EN.Certificate.SharedKeys.v11321,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 97), (blockIndex 228), ByShape.mark97, ByShape.mark228, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 97), (blockIndex 229), ByShape.mark97, ByShape.mark229, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 97), (blockIndex 230), ByShape.mark97, ByShape.mark230, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 97), (blockIndex 231), ByShape.mark97, ByShape.mark231, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 97), (blockIndex 232), ByShape.mark97, ByShape.mark232, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 97), (blockIndex 233), ByShape.mark97, ByShape.mark233, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 97), (blockIndex 234), ByShape.mark97, ByShape.mark234, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 97), (blockIndex 235), ByShape.mark97, ByShape.mark235, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 97), (blockIndex 236), ByShape.mark97, ByShape.mark236, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 97), (blockIndex 237), ByShape.mark97, ByShape.mark237, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 97), (blockIndex 238), ByShape.mark97, ByShape.mark238, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13662,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 97), (blockIndex 239), ByShape.mark97, ByShape.mark239, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 97), (blockIndex 240), ByShape.mark97, ByShape.mark240, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 97), (blockIndex 241), ByShape.mark97, ByShape.mark241, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 97), (blockIndex 242), ByShape.mark97, ByShape.mark242, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 97), (blockIndex 243), ByShape.mark97, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13716,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 97), (blockIndex 244), ByShape.mark97, ByShape.mark244, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14130,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 97), (blockIndex 245), ByShape.mark97, ByShape.mark245, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 97), (blockIndex 246), ByShape.mark97, ByShape.mark246, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 97), (blockIndex 247), ByShape.mark97, ByShape.mark247, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 97), (blockIndex 248), ByShape.mark97, ByShape.mark248, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14137,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 97), (blockIndex 249), ByShape.mark97, ByShape.mark249, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14242,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 97), (blockIndex 250), ByShape.mark97, ByShape.mark250, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 97), (blockIndex 251), ByShape.mark97, ByShape.mark251, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 97), (blockIndex 252), ByShape.mark97, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14255,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 97), (blockIndex 253), ByShape.mark97, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14249,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 97), (blockIndex 254), ByShape.mark97, ByShape.mark254, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 97), (blockIndex 255), ByShape.mark97, ByShape.mark255, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 97), (blockIndex 256), ByShape.mark97, ByShape.mark256, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 97), (blockIndex 257), ByShape.mark97, ByShape.mark257, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13518,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 97), (blockIndex 258), ByShape.mark97, ByShape.mark258, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13517,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15584
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15616


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 97), (blockIndex 259), ByShape.mark97, ByShape.mark259, ByShape.template170, [
      (EN.Certificate.SharedKeys.v13622,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 97), (blockIndex 260), ByShape.mark97, ByShape.mark260, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13564,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 97), (blockIndex 261), ByShape.mark97, ByShape.mark261, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13565,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 97), (blockIndex 262), ByShape.mark97, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 97), (blockIndex 263), ByShape.mark97, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 97), (blockIndex 264), ByShape.mark97, ByShape.mark264, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 97), (blockIndex 265), ByShape.mark97, ByShape.mark265, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 97), (blockIndex 266), ByShape.mark97, ByShape.mark266, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 97), (blockIndex 267), ByShape.mark97, ByShape.mark267, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 97), (blockIndex 268), ByShape.mark97, ByShape.mark268, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 97), (blockIndex 269), ByShape.mark97, ByShape.mark269, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 97), (blockIndex 270), ByShape.mark97, ByShape.mark270, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 97), (blockIndex 271), ByShape.mark97, ByShape.mark271, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 97), (blockIndex 272), ByShape.mark97, ByShape.mark272, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 97), (blockIndex 273), ByShape.mark97, ByShape.mark273, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 97), (blockIndex 274), ByShape.mark97, ByShape.mark274, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 97), (blockIndex 275), ByShape.mark97, ByShape.mark275, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 97), (blockIndex 276), ByShape.mark97, ByShape.mark276, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 97), (blockIndex 277), ByShape.mark97, ByShape.mark277, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 97), (blockIndex 278), ByShape.mark97, ByShape.mark278, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 97), (blockIndex 279), ByShape.mark97, ByShape.mark279, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 97), (blockIndex 280), ByShape.mark97, ByShape.mark280, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 97), (blockIndex 281), ByShape.mark97, ByShape.mark281, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 97), (blockIndex 282), ByShape.mark97, ByShape.mark282, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 97), (blockIndex 283), ByShape.mark97, ByShape.mark283, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 97), (blockIndex 284), ByShape.mark97, ByShape.mark284, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 97), (blockIndex 285), ByShape.mark97, ByShape.mark285, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 97), (blockIndex 286), ByShape.mark97, ByShape.mark286, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 97), (blockIndex 287), ByShape.mark97, ByShape.mark287, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 97), (blockIndex 288), ByShape.mark97, ByShape.mark288, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14936,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 97), (blockIndex 289), ByShape.mark97, ByShape.mark289, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 97), (blockIndex 290), ByShape.mark97, ByShape.mark290, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15616
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15648


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 97), (blockIndex 291), ByShape.mark97, ByShape.mark291, ByShape.template173, [
      (EN.Certificate.SharedKeys.v15053,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 97), (blockIndex 292), ByShape.mark97, ByShape.mark292, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 97), (blockIndex 293), ByShape.mark97, ByShape.mark293, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15085,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 97), (blockIndex 294), ByShape.mark97, ByShape.mark294, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 97), (blockIndex 295), ByShape.mark97, ByShape.mark295, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 97), (blockIndex 296), ByShape.mark97, ByShape.mark296, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 97), (blockIndex 297), ByShape.mark97, ByShape.mark297, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 97), (blockIndex 298), ByShape.mark97, ByShape.mark298, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 97), (blockIndex 299), ByShape.mark97, ByShape.mark299, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14828,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 97), (blockIndex 300), ByShape.mark97, ByShape.mark300, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 97), (blockIndex 301), ByShape.mark97, ByShape.mark301, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 97), (blockIndex 302), ByShape.mark97, ByShape.mark302, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 97), (blockIndex 303), ByShape.mark97, ByShape.mark303, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 97), (blockIndex 304), ByShape.mark97, ByShape.mark304, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 97), (blockIndex 305), ByShape.mark97, ByShape.mark305, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 97), (blockIndex 306), ByShape.mark97, ByShape.mark306, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 97), (blockIndex 307), ByShape.mark97, ByShape.mark307, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 97), (blockIndex 308), ByShape.mark97, ByShape.mark308, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 97), (blockIndex 309), ByShape.mark97, ByShape.mark309, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14935,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 97), (blockIndex 310), ByShape.mark97, ByShape.mark310, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 97), (blockIndex 311), ByShape.mark97, ByShape.mark311, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 97), (blockIndex 312), ByShape.mark97, ByShape.mark312, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 97), (blockIndex 313), ByShape.mark97, ByShape.mark313, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 97), (blockIndex 314), ByShape.mark97, ByShape.mark314, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 97), (blockIndex 315), ByShape.mark97, ByShape.mark315, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 97), (blockIndex 316), ByShape.mark97, ByShape.mark316, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 97), (blockIndex 317), ByShape.mark97, ByShape.mark317, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 97), (blockIndex 318), ByShape.mark97, ByShape.mark318, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15221,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 97), (blockIndex 319), ByShape.mark97, ByShape.mark319, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 97), (blockIndex 320), ByShape.mark97, ByShape.mark320, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15241,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 97), (blockIndex 321), ByShape.mark97, ByShape.mark321, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 97), (blockIndex 322), ByShape.mark97, ByShape.mark322, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15648
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1568


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 8), (blockIndex 60), ByShape.mark8, ByShape.mark60, ByShape.template223, [
      (EN.Certificate.SharedKeys.v16984,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove89),
      (EN.Certificate.SharedKeys.v24946,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove745)]⟩,
     ⟨(blockIndex 8), (blockIndex 61), ByShape.mark8, ByShape.mark61, ByShape.template224, [
       (EN.Certificate.SharedKeys.v17205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v25024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 8), (blockIndex 62), ByShape.mark8, ByShape.mark62, ByShape.template224, [
       (EN.Certificate.SharedKeys.v17198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v25018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 8), (blockIndex 63), ByShape.mark8, ByShape.mark63, ByShape.template224, [
       (EN.Certificate.SharedKeys.v17207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v25028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 8), (blockIndex 64), ByShape.mark8, ByShape.mark64, ByShape.template224, [
       (EN.Certificate.SharedKeys.v17206,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v25027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 8), (blockIndex 65), ByShape.mark8, ByShape.mark65, ByShape.template224, [
       (EN.Certificate.SharedKeys.v17207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v25025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 8), (blockIndex 66), ByShape.mark8, ByShape.mark66, ByShape.template224, [
       (EN.Certificate.SharedKeys.v17209,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v25029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 8), (blockIndex 67), ByShape.mark8, ByShape.mark67, ByShape.template224, [
       (EN.Certificate.SharedKeys.v17211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v25032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 8), (blockIndex 68), ByShape.mark8, ByShape.mark68, ByShape.template224, [
       (EN.Certificate.SharedKeys.v17210,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v25031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 8), (blockIndex 69), ByShape.mark8, ByShape.mark69, ByShape.template224, [
       (EN.Certificate.SharedKeys.v17210,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v25030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 8), (blockIndex 70), ByShape.mark8, ByShape.mark70, ByShape.template225, [
       (EN.Certificate.SharedKeys.v18678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v27336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 8), (blockIndex 71), ByShape.mark8, ByShape.mark71, ByShape.template225, [
       (EN.Certificate.SharedKeys.v18679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v27337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 8), (blockIndex 72), ByShape.mark8, ByShape.mark72, ByShape.template225, [
       (EN.Certificate.SharedKeys.v18680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v27339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 8), (blockIndex 73), ByShape.mark8, ByShape.mark73, ByShape.template225, [
       (EN.Certificate.SharedKeys.v18681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v27340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 8), (blockIndex 74), ByShape.mark8, ByShape.mark74, ByShape.template225, [
       (EN.Certificate.SharedKeys.v18683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v27341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 8), (blockIndex 75), ByShape.mark8, ByShape.mark75, ByShape.template225, [
       (EN.Certificate.SharedKeys.v18685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v27343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 8), (blockIndex 76), ByShape.mark8, ByShape.mark76, ByShape.template225, [
       (EN.Certificate.SharedKeys.v18684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v27342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 8), (blockIndex 77), ByShape.mark8, ByShape.mark77, ByShape.template225, [
       (EN.Certificate.SharedKeys.v18687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v27345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 8), (blockIndex 78), ByShape.mark8, ByShape.mark78, ByShape.template225, [
       (EN.Certificate.SharedKeys.v18686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v27344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove754)]⟩,
     ⟨(blockIndex 8), (blockIndex 79), ByShape.mark8, ByShape.mark79, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v27374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 8), (blockIndex 80), ByShape.mark8, ByShape.mark80, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v27375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 8), (blockIndex 81), ByShape.mark8, ByShape.mark81, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v27376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 8), (blockIndex 82), ByShape.mark8, ByShape.mark82, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v27377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 8), (blockIndex 83), ByShape.mark8, ByShape.mark83, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v27375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 8), (blockIndex 84), ByShape.mark8, ByShape.mark84, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v27378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 8), (blockIndex 85), ByShape.mark8, ByShape.mark85, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v27379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 8), (blockIndex 86), ByShape.mark8, ByShape.mark86, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v27378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 8), (blockIndex 87), ByShape.mark8, ByShape.mark87, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v27381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 8), (blockIndex 88), ByShape.mark8, ByShape.mark88, ByShape.template226, [
       (EN.Certificate.SharedKeys.v18800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v27380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 8), (blockIndex 89), ByShape.mark8, ByShape.mark89, ByShape.template227, [
       (EN.Certificate.SharedKeys.v05689,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 90), ByShape.mark8, ByShape.mark90, ByShape.template228, [
       (EN.Certificate.SharedKeys.v18164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 8), (blockIndex 91), ByShape.mark8, ByShape.mark91, ByShape.template227, [
       (EN.Certificate.SharedKeys.v05695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove3)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1568
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15680


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 97), (blockIndex 323), ByShape.mark97, ByShape.mark323, ByShape.template176, [
      (EN.Certificate.SharedKeys.v15245,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 97), (blockIndex 324), ByShape.mark97, ByShape.mark324, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 97), (blockIndex 325), ByShape.mark97, ByShape.mark325, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15221,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 97), (blockIndex 326), ByShape.mark97, ByShape.mark326, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 97), (blockIndex 327), ByShape.mark97, ByShape.mark327, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 97), (blockIndex 328), ByShape.mark97, ByShape.mark328, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 97), (blockIndex 329), ByShape.mark97, ByShape.mark329, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 97), (blockIndex 330), ByShape.mark97, ByShape.mark330, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 97), (blockIndex 331), ByShape.mark97, ByShape.mark331, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 97), (blockIndex 332), ByShape.mark97, ByShape.mark332, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 97), (blockIndex 333), ByShape.mark97, ByShape.mark333, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 97), (blockIndex 334), ByShape.mark97, ByShape.mark334, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 97), (blockIndex 335), ByShape.mark97, ByShape.mark335, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 97), (blockIndex 336), ByShape.mark97, ByShape.mark336, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 97), (blockIndex 337), ByShape.mark97, ByShape.mark337, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 97), (blockIndex 338), ByShape.mark97, ByShape.mark338, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 98), (blockIndex 98), ByShape.mark98, ByShape.mark98, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 98), (blockIndex 99), ByShape.mark98, ByShape.mark99, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 98), (blockIndex 100), ByShape.mark98, ByShape.mark100, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 98), (blockIndex 101), ByShape.mark98, ByShape.mark101, ByShape.template179, [
       (EN.Certificate.SharedKeys.v08753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 98), (blockIndex 102), ByShape.mark98, ByShape.mark102, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 98), (blockIndex 103), ByShape.mark98, ByShape.mark103, ByShape.template178, [
       (EN.Certificate.SharedKeys.v17806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove837)]⟩,
     ⟨(blockIndex 98), (blockIndex 104), ByShape.mark98, ByShape.mark104, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 98), (blockIndex 105), ByShape.mark98, ByShape.mark105, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 98), (blockIndex 106), ByShape.mark98, ByShape.mark106, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19558,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 98), (blockIndex 107), ByShape.mark98, ByShape.mark107, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 98), (blockIndex 108), ByShape.mark98, ByShape.mark108, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 98), (blockIndex 109), ByShape.mark98, ByShape.mark109, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 98), (blockIndex 110), ByShape.mark98, ByShape.mark110, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 98), (blockIndex 111), ByShape.mark98, ByShape.mark111, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19567,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 98), (blockIndex 112), ByShape.mark98, ByShape.mark112, ByShape.template180, [
       (EN.Certificate.SharedKeys.v19575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 98), (blockIndex 113), ByShape.mark98, ByShape.mark113, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15680
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15712


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 98), (blockIndex 114), ByShape.mark98, ByShape.mark114, ByShape.template181, [
      (EN.Certificate.SharedKeys.v19648,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
      (EN.Certificate.SharedKeys.v32666,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 98), (blockIndex 115), ByShape.mark98, ByShape.mark115, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32665,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 98), (blockIndex 116), ByShape.mark98, ByShape.mark116, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 98), (blockIndex 117), ByShape.mark98, ByShape.mark117, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32663,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 98), (blockIndex 118), ByShape.mark98, ByShape.mark118, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 98), (blockIndex 119), ByShape.mark98, ByShape.mark119, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32654,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 98), (blockIndex 120), ByShape.mark98, ByShape.mark120, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32670,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 98), (blockIndex 121), ByShape.mark98, ByShape.mark121, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 98), (blockIndex 122), ByShape.mark98, ByShape.mark122, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 98), (blockIndex 123), ByShape.mark98, ByShape.mark123, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 98), (blockIndex 124), ByShape.mark98, ByShape.mark124, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33244,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 98), (blockIndex 125), ByShape.mark98, ByShape.mark125, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 98), (blockIndex 126), ByShape.mark98, ByShape.mark126, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v33254,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 98), (blockIndex 127), ByShape.mark98, ByShape.mark127, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 98), (blockIndex 128), ByShape.mark98, ByShape.mark128, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 98), (blockIndex 129), ByShape.mark98, ByShape.mark129, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 98), (blockIndex 130), ByShape.mark98, ByShape.mark130, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 98), (blockIndex 131), ByShape.mark98, ByShape.mark131, ByShape.template185, [
       (EN.Certificate.SharedKeys.v20969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v33286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 98), (blockIndex 132), ByShape.mark98, ByShape.mark132, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 98), (blockIndex 133), ByShape.mark98, ByShape.mark133, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 98), (blockIndex 134), ByShape.mark98, ByShape.mark134, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 98), (blockIndex 135), ByShape.mark98, ByShape.mark135, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 98), (blockIndex 136), ByShape.mark98, ByShape.mark136, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 98), (blockIndex 137), ByShape.mark98, ByShape.mark137, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 98), (blockIndex 138), ByShape.mark98, ByShape.mark138, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 98), (blockIndex 139), ByShape.mark98, ByShape.mark139, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 98), (blockIndex 140), ByShape.mark98, ByShape.mark140, ByShape.template186, [
       (EN.Certificate.SharedKeys.v22776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 98), (blockIndex 141), ByShape.mark98, ByShape.mark141, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 98), (blockIndex 142), ByShape.mark98, ByShape.mark142, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 98), (blockIndex 143), ByShape.mark98, ByShape.mark143, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 98), (blockIndex 144), ByShape.mark98, ByShape.mark144, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38210,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 98), (blockIndex 145), ByShape.mark98, ByShape.mark145, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove854)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15712
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15744


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 98), (blockIndex 146), ByShape.mark98, ByShape.mark146, ByShape.template187, [
      (EN.Certificate.SharedKeys.v26833,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
      (EN.Certificate.SharedKeys.v38215,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 98), (blockIndex 147), ByShape.mark98, ByShape.mark147, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 98), (blockIndex 148), ByShape.mark98, ByShape.mark148, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 98), (blockIndex 149), ByShape.mark98, ByShape.mark149, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 98), (blockIndex 150), ByShape.mark98, ByShape.mark150, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 98), (blockIndex 151), ByShape.mark98, ByShape.mark151, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 98), (blockIndex 152), ByShape.mark98, ByShape.mark152, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 98), (blockIndex 153), ByShape.mark98, ByShape.mark153, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 98), (blockIndex 154), ByShape.mark98, ByShape.mark154, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 98), (blockIndex 155), ByShape.mark98, ByShape.mark155, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 98), (blockIndex 156), ByShape.mark98, ByShape.mark156, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 98), (blockIndex 157), ByShape.mark98, ByShape.mark157, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 98), (blockIndex 158), ByShape.mark98, ByShape.mark158, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 98), (blockIndex 159), ByShape.mark98, ByShape.mark159, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38741,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 98), (blockIndex 160), ByShape.mark98, ByShape.mark160, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 98), (blockIndex 161), ByShape.mark98, ByShape.mark161, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 98), (blockIndex 162), ByShape.mark98, ByShape.mark162, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 98), (blockIndex 163), ByShape.mark98, ByShape.mark163, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 98), (blockIndex 164), ByShape.mark98, ByShape.mark164, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 98), (blockIndex 165), ByShape.mark98, ByShape.mark165, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v38764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 98), (blockIndex 166), ByShape.mark98, ByShape.mark166, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 98), (blockIndex 167), ByShape.mark98, ByShape.mark167, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 98), (blockIndex 168), ByShape.mark98, ByShape.mark168, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 98), (blockIndex 169), ByShape.mark98, ByShape.mark169, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 98), (blockIndex 170), ByShape.mark98, ByShape.mark170, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 98), (blockIndex 171), ByShape.mark98, ByShape.mark171, ByShape.template189, [
       (EN.Certificate.SharedKeys.v30793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v38758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 98), (blockIndex 172), ByShape.mark98, ByShape.mark172, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08826,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 98), (blockIndex 173), ByShape.mark98, ByShape.mark173, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 98), (blockIndex 174), ByShape.mark98, ByShape.mark174, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 98), (blockIndex 175), ByShape.mark98, ByShape.mark175, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 98), (blockIndex 176), ByShape.mark98, ByShape.mark176, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 98), (blockIndex 177), ByShape.mark98, ByShape.mark177, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22530,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove982)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15744
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15776


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 98), (blockIndex 178), ByShape.mark98, ByShape.mark178, ByShape.template190, [
      (EN.Certificate.SharedKeys.v08875,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 98), (blockIndex 179), ByShape.mark98, ByShape.mark179, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22530,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 98), (blockIndex 180), ByShape.mark98, ByShape.mark180, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 98), (blockIndex 181), ByShape.mark98, ByShape.mark181, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22546,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 98), (blockIndex 182), ByShape.mark98, ByShape.mark182, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 98), (blockIndex 183), ByShape.mark98, ByShape.mark183, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22537,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 98), (blockIndex 184), ByShape.mark98, ByShape.mark184, ByShape.template190, [
       (EN.Certificate.SharedKeys.v08749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 98), (blockIndex 185), ByShape.mark98, ByShape.mark185, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22537,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 98), (blockIndex 186), ByShape.mark98, ByShape.mark186, ByShape.template191, [
       (EN.Certificate.SharedKeys.v22542,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 98), (blockIndex 187), ByShape.mark98, ByShape.mark187, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38825,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 98), (blockIndex 188), ByShape.mark98, ByShape.mark188, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38828,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 98), (blockIndex 189), ByShape.mark98, ByShape.mark189, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26551,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 98), (blockIndex 190), ByShape.mark98, ByShape.mark190, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 98), (blockIndex 191), ByShape.mark98, ByShape.mark191, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 98), (blockIndex 192), ByShape.mark98, ByShape.mark192, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 98), (blockIndex 193), ByShape.mark98, ByShape.mark193, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 98), (blockIndex 194), ByShape.mark98, ByShape.mark194, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26560,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 98), (blockIndex 195), ByShape.mark98, ByShape.mark195, ByShape.template192, [
       (EN.Certificate.SharedKeys.v26595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 98), (blockIndex 196), ByShape.mark98, ByShape.mark196, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 98), (blockIndex 197), ByShape.mark98, ByShape.mark197, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26762,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 98), (blockIndex 198), ByShape.mark98, ByShape.mark198, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 98), (blockIndex 199), ByShape.mark98, ByShape.mark199, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 98), (blockIndex 200), ByShape.mark98, ByShape.mark200, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 98), (blockIndex 201), ByShape.mark98, ByShape.mark201, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 98), (blockIndex 202), ByShape.mark98, ByShape.mark202, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 98), (blockIndex 203), ByShape.mark98, ByShape.mark203, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 98), (blockIndex 204), ByShape.mark98, ByShape.mark204, ByShape.template193, [
       (EN.Certificate.SharedKeys.v26761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 98), (blockIndex 205), ByShape.mark98, ByShape.mark205, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30919,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 98), (blockIndex 206), ByShape.mark98, ByShape.mark206, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 98), (blockIndex 207), ByShape.mark98, ByShape.mark207, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39002,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 98), (blockIndex 208), ByShape.mark98, ByShape.mark208, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 98), (blockIndex 209), ByShape.mark98, ByShape.mark209, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v38964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15776
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15808


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 98), (blockIndex 210), ByShape.mark98, ByShape.mark210, ByShape.template194, [
      (EN.Certificate.SharedKeys.v30936,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
      (EN.Certificate.SharedKeys.v39029,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 98), (blockIndex 211), ByShape.mark98, ByShape.mark211, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 98), (blockIndex 212), ByShape.mark98, ByShape.mark212, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v38975,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 98), (blockIndex 213), ByShape.mark98, ByShape.mark213, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 98), (blockIndex 214), ByShape.mark98, ByShape.mark214, ByShape.template194, [
       (EN.Certificate.SharedKeys.v30937,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v38985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 98), (blockIndex 215), ByShape.mark98, ByShape.mark215, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 98), (blockIndex 216), ByShape.mark98, ByShape.mark216, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 98), (blockIndex 217), ByShape.mark98, ByShape.mark217, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 98), (blockIndex 218), ByShape.mark98, ByShape.mark218, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 98), (blockIndex 219), ByShape.mark98, ByShape.mark219, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39186,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 98), (blockIndex 220), ByShape.mark98, ByShape.mark220, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 98), (blockIndex 221), ByShape.mark98, ByShape.mark221, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28137,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 98), (blockIndex 222), ByShape.mark98, ByShape.mark222, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39132,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 98), (blockIndex 223), ByShape.mark98, ByShape.mark223, ByShape.template195, [
       (EN.Certificate.SharedKeys.v28158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 98), (blockIndex 224), ByShape.mark98, ByShape.mark224, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 98), (blockIndex 225), ByShape.mark98, ByShape.mark225, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 98), (blockIndex 226), ByShape.mark98, ByShape.mark226, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 98), (blockIndex 227), ByShape.mark98, ByShape.mark227, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 98), (blockIndex 228), ByShape.mark98, ByShape.mark228, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v39277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 98), (blockIndex 229), ByShape.mark98, ByShape.mark229, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 98), (blockIndex 230), ByShape.mark98, ByShape.mark230, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 98), (blockIndex 231), ByShape.mark98, ByShape.mark231, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 98), (blockIndex 232), ByShape.mark98, ByShape.mark232, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 98), (blockIndex 233), ByShape.mark98, ByShape.mark233, ByShape.template196, [
       (EN.Certificate.SharedKeys.v34899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 98), (blockIndex 234), ByShape.mark98, ByShape.mark234, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39502,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 98), (blockIndex 235), ByShape.mark98, ByShape.mark235, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39506,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 98), (blockIndex 236), ByShape.mark98, ByShape.mark236, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 98), (blockIndex 237), ByShape.mark98, ByShape.mark237, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39509,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 98), (blockIndex 238), ByShape.mark98, ByShape.mark238, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39511,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 98), (blockIndex 239), ByShape.mark98, ByShape.mark239, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39512,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 98), (blockIndex 240), ByShape.mark98, ByShape.mark240, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 98), (blockIndex 241), ByShape.mark98, ByShape.mark241, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39491,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15808
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15840


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 98), (blockIndex 242), ByShape.mark98, ByShape.mark242, ByShape.template197, [
      (EN.Certificate.SharedKeys.v36801,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
      (EN.Certificate.SharedKeys.v39457,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 98), (blockIndex 243), ByShape.mark98, ByShape.mark243, ByShape.template197, [
       (EN.Certificate.SharedKeys.v36803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39467,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 98), (blockIndex 244), ByShape.mark98, ByShape.mark244, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 98), (blockIndex 245), ByShape.mark98, ByShape.mark245, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 98), (blockIndex 246), ByShape.mark98, ByShape.mark246, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39666,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 98), (blockIndex 247), ByShape.mark98, ByShape.mark247, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 98), (blockIndex 248), ByShape.mark98, ByShape.mark248, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove412),
       (EN.Certificate.SharedKeys.v39616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 98), (blockIndex 249), ByShape.mark98, ByShape.mark249, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 98), (blockIndex 250), ByShape.mark98, ByShape.mark250, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37919,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 98), (blockIndex 251), ByShape.mark98, ByShape.mark251, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 98), (blockIndex 252), ByShape.mark98, ByShape.mark252, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 98), (blockIndex 253), ByShape.mark98, ByShape.mark253, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37920,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 98), (blockIndex 254), ByShape.mark98, ByShape.mark254, ByShape.template198, [
       (EN.Certificate.SharedKeys.v37921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39649,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 98), (blockIndex 255), ByShape.mark98, ByShape.mark255, ByShape.template199, [
       (EN.Certificate.SharedKeys.v23006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 98), (blockIndex 256), ByShape.mark98, ByShape.mark256, ByShape.template199, [
       (EN.Certificate.SharedKeys.v23008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 98), (blockIndex 257), ByShape.mark98, ByShape.mark257, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 98), (blockIndex 258), ByShape.mark98, ByShape.mark258, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 98), (blockIndex 259), ByShape.mark98, ByShape.mark259, ByShape.template199, [
       (EN.Certificate.SharedKeys.v23009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 98), (blockIndex 260), ByShape.mark98, ByShape.mark260, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 98), (blockIndex 261), ByShape.mark98, ByShape.mark261, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22973,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 98), (blockIndex 262), ByShape.mark98, ByShape.mark262, ByShape.template199, [
       (EN.Certificate.SharedKeys.v22981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 98), (blockIndex 263), ByShape.mark98, ByShape.mark263, ByShape.template199, [
       (EN.Certificate.SharedKeys.v23003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 98), (blockIndex 264), ByShape.mark98, ByShape.mark264, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 98), (blockIndex 265), ByShape.mark98, ByShape.mark265, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 98), (blockIndex 266), ByShape.mark98, ByShape.mark266, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 98), (blockIndex 267), ByShape.mark98, ByShape.mark267, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 98), (blockIndex 268), ByShape.mark98, ByShape.mark268, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 98), (blockIndex 269), ByShape.mark98, ByShape.mark269, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 98), (blockIndex 270), ByShape.mark98, ByShape.mark270, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 98), (blockIndex 271), ByShape.mark98, ByShape.mark271, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 98), (blockIndex 272), ByShape.mark98, ByShape.mark272, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 98), (blockIndex 273), ByShape.mark98, ByShape.mark273, ByShape.template200, [
       (EN.Certificate.SharedKeys.v27051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15840
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15872


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 98), (blockIndex 274), ByShape.mark98, ByShape.mark274, ByShape.template201, [
      (EN.Certificate.SharedKeys.v27093,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
      (EN.Certificate.SharedKeys.v38947,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 98), (blockIndex 275), ByShape.mark98, ByShape.mark275, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 98), (blockIndex 276), ByShape.mark98, ByShape.mark276, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 98), (blockIndex 277), ByShape.mark98, ByShape.mark277, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38953,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 98), (blockIndex 278), ByShape.mark98, ByShape.mark278, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27108,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38952,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 98), (blockIndex 279), ByShape.mark98, ByShape.mark279, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38949,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 98), (blockIndex 280), ByShape.mark98, ByShape.mark280, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 98), (blockIndex 281), ByShape.mark98, ByShape.mark281, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38935,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 98), (blockIndex 282), ByShape.mark98, ByShape.mark282, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 98), (blockIndex 283), ByShape.mark98, ByShape.mark283, ByShape.template201, [
       (EN.Certificate.SharedKeys.v27111,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38936,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 98), (blockIndex 284), ByShape.mark98, ByShape.mark284, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39111,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 98), (blockIndex 285), ByShape.mark98, ByShape.mark285, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 98), (blockIndex 286), ByShape.mark98, ByShape.mark286, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 98), (blockIndex 287), ByShape.mark98, ByShape.mark287, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39118,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 98), (blockIndex 288), ByShape.mark98, ByShape.mark288, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 98), (blockIndex 289), ByShape.mark98, ByShape.mark289, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39120,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 98), (blockIndex 290), ByShape.mark98, ByShape.mark290, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 98), (blockIndex 291), ByShape.mark98, ByShape.mark291, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 98), (blockIndex 292), ByShape.mark98, ByShape.mark292, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 98), (blockIndex 293), ByShape.mark98, ByShape.mark293, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 98), (blockIndex 294), ByShape.mark98, ByShape.mark294, ByShape.template202, [
       (EN.Certificate.SharedKeys.v31093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 98), (blockIndex 295), ByShape.mark98, ByShape.mark295, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30569,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39255,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 98), (blockIndex 296), ByShape.mark98, ByShape.mark296, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30558,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 98), (blockIndex 297), ByShape.mark98, ByShape.mark297, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30534,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 98), (blockIndex 298), ByShape.mark98, ByShape.mark298, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30566,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 98), (blockIndex 299), ByShape.mark98, ByShape.mark299, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30564,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 98), (blockIndex 300), ByShape.mark98, ByShape.mark300, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30567,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 98), (blockIndex 301), ByShape.mark98, ByShape.mark301, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30524,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39244,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 98), (blockIndex 302), ByShape.mark98, ByShape.mark302, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30565,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39210,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 98), (blockIndex 303), ByShape.mark98, ByShape.mark303, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 98), (blockIndex 304), ByShape.mark98, ByShape.mark304, ByShape.template203, [
       (EN.Certificate.SharedKeys.v30568,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 98), (blockIndex 305), ByShape.mark98, ByShape.mark305, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15872
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15904


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 98), (blockIndex 306), ByShape.mark98, ByShape.mark306, ByShape.template204, [
      (EN.Certificate.SharedKeys.v36847,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
      (EN.Certificate.SharedKeys.v39428,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 98), (blockIndex 307), ByShape.mark98, ByShape.mark307, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 98), (blockIndex 308), ByShape.mark98, ByShape.mark308, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 98), (blockIndex 309), ByShape.mark98, ByShape.mark309, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 98), (blockIndex 310), ByShape.mark98, ByShape.mark310, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39433,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 98), (blockIndex 311), ByShape.mark98, ByShape.mark311, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39434,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 98), (blockIndex 312), ByShape.mark98, ByShape.mark312, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 98), (blockIndex 313), ByShape.mark98, ByShape.mark313, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 98), (blockIndex 314), ByShape.mark98, ByShape.mark314, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 98), (blockIndex 315), ByShape.mark98, ByShape.mark315, ByShape.template204, [
       (EN.Certificate.SharedKeys.v36860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 98), (blockIndex 316), ByShape.mark98, ByShape.mark316, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 98), (blockIndex 317), ByShape.mark98, ByShape.mark317, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 98), (blockIndex 318), ByShape.mark98, ByShape.mark318, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 98), (blockIndex 319), ByShape.mark98, ByShape.mark319, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 98), (blockIndex 320), ByShape.mark98, ByShape.mark320, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 98), (blockIndex 321), ByShape.mark98, ByShape.mark321, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 98), (blockIndex 322), ByShape.mark98, ByShape.mark322, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove596),
       (EN.Certificate.SharedKeys.v39537,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 98), (blockIndex 323), ByShape.mark98, ByShape.mark323, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 98), (blockIndex 324), ByShape.mark98, ByShape.mark324, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove596),
       (EN.Certificate.SharedKeys.v39548,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 98), (blockIndex 325), ByShape.mark98, ByShape.mark325, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove596),
       (EN.Certificate.SharedKeys.v39525,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 98), (blockIndex 326), ByShape.mark98, ByShape.mark326, ByShape.template205, [
       (EN.Certificate.SharedKeys.v36899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove596),
       (EN.Certificate.SharedKeys.v39558,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 98), (blockIndex 327), ByShape.mark98, ByShape.mark327, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 98), (blockIndex 328), ByShape.mark98, ByShape.mark328, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 98), (blockIndex 329), ByShape.mark98, ByShape.mark329, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37935,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 98), (blockIndex 330), ByShape.mark98, ByShape.mark330, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37974,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 98), (blockIndex 331), ByShape.mark98, ByShape.mark331, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37956,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 98), (blockIndex 332), ByShape.mark98, ByShape.mark332, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37976,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 98), (blockIndex 333), ByShape.mark98, ByShape.mark333, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37977,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 98), (blockIndex 334), ByShape.mark98, ByShape.mark334, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove599),
       (EN.Certificate.SharedKeys.v39733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 98), (blockIndex 335), ByShape.mark98, ByShape.mark335, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37943,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 98), (blockIndex 336), ByShape.mark98, ByShape.mark336, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove599),
       (EN.Certificate.SharedKeys.v39744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 98), (blockIndex 337), ByShape.mark98, ByShape.mark337, ByShape.template206, [
       (EN.Certificate.SharedKeys.v37935,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove599),
       (EN.Certificate.SharedKeys.v39708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15904
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15936


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 98), (blockIndex 338), ByShape.mark98, ByShape.mark338, ByShape.template206, [
      (EN.Certificate.SharedKeys.v37974,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove599),
      (EN.Certificate.SharedKeys.v39754,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 99), (blockIndex 99), ByShape.mark99, ByShape.mark99, ByShape.template152, [
       (EN.Certificate.SharedKeys.v03060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 99), (blockIndex 100), ByShape.mark99, ByShape.mark100, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 99), (blockIndex 101), ByShape.mark99, ByShape.mark101, ByShape.template152, [
       (EN.Certificate.SharedKeys.v03078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 99), (blockIndex 102), ByShape.mark99, ByShape.mark102, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 99), (blockIndex 103), ByShape.mark99, ByShape.mark103, ByShape.template153, [
       (EN.Certificate.SharedKeys.v08802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 99), (blockIndex 104), ByShape.mark99, ByShape.mark104, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 99), (blockIndex 105), ByShape.mark99, ByShape.mark105, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10135,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 99), (blockIndex 106), ByShape.mark99, ByShape.mark106, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 99), (blockIndex 107), ByShape.mark99, ByShape.mark107, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 99), (blockIndex 108), ByShape.mark99, ByShape.mark108, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 99), (blockIndex 109), ByShape.mark99, ByShape.mark109, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 99), (blockIndex 110), ByShape.mark99, ByShape.mark110, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10208,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 99), (blockIndex 111), ByShape.mark99, ByShape.mark111, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 99), (blockIndex 112), ByShape.mark99, ByShape.mark112, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10214,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 99), (blockIndex 113), ByShape.mark99, ByShape.mark113, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 99), (blockIndex 114), ByShape.mark99, ByShape.mark114, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 99), (blockIndex 115), ByShape.mark99, ByShape.mark115, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 99), (blockIndex 116), ByShape.mark99, ByShape.mark116, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 99), (blockIndex 117), ByShape.mark99, ByShape.mark117, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10492,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 99), (blockIndex 118), ByShape.mark99, ByShape.mark118, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 99), (blockIndex 119), ByShape.mark99, ByShape.mark119, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10541,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 99), (blockIndex 120), ByShape.mark99, ByShape.mark120, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 99), (blockIndex 121), ByShape.mark99, ByShape.mark121, ByShape.template155, [
       (EN.Certificate.SharedKeys.v10618,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 99), (blockIndex 122), ByShape.mark99, ByShape.mark122, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 99), (blockIndex 123), ByShape.mark99, ByShape.mark123, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 99), (blockIndex 124), ByShape.mark99, ByShape.mark124, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 99), (blockIndex 125), ByShape.mark99, ByShape.mark125, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 99), (blockIndex 126), ByShape.mark99, ByShape.mark126, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 99), (blockIndex 127), ByShape.mark99, ByShape.mark127, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11438,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 99), (blockIndex 128), ByShape.mark99, ByShape.mark128, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11458,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 99), (blockIndex 129), ByShape.mark99, ByShape.mark129, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11438,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15936
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives15968


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 99), (blockIndex 130), ByShape.mark99, ByShape.mark130, ByShape.template156, [
      (EN.Certificate.SharedKeys.v11465,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 99), (blockIndex 131), ByShape.mark99, ByShape.mark131, ByShape.template156, [
       (EN.Certificate.SharedKeys.v11465,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 99), (blockIndex 132), ByShape.mark99, ByShape.mark132, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 99), (blockIndex 133), ByShape.mark99, ByShape.mark133, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 99), (blockIndex 134), ByShape.mark99, ByShape.mark134, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 99), (blockIndex 135), ByShape.mark99, ByShape.mark135, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 99), (blockIndex 136), ByShape.mark99, ByShape.mark136, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 99), (blockIndex 137), ByShape.mark99, ByShape.mark137, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 99), (blockIndex 138), ByShape.mark99, ByShape.mark138, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 99), (blockIndex 139), ByShape.mark99, ByShape.mark139, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 99), (blockIndex 140), ByShape.mark99, ByShape.mark140, ByShape.template157, [
       (EN.Certificate.SharedKeys.v12744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 99), (blockIndex 141), ByShape.mark99, ByShape.mark141, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 99), (blockIndex 142), ByShape.mark99, ByShape.mark142, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 99), (blockIndex 143), ByShape.mark99, ByShape.mark143, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 99), (blockIndex 144), ByShape.mark99, ByShape.mark144, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 99), (blockIndex 145), ByShape.mark99, ByShape.mark145, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 99), (blockIndex 146), ByShape.mark99, ByShape.mark146, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 99), (blockIndex 147), ByShape.mark99, ByShape.mark147, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 99), (blockIndex 148), ByShape.mark99, ByShape.mark148, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 99), (blockIndex 149), ByShape.mark99, ByShape.mark149, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 99), (blockIndex 150), ByShape.mark99, ByShape.mark150, ByShape.template158, [
       (EN.Certificate.SharedKeys.v13359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 99), (blockIndex 151), ByShape.mark99, ByShape.mark151, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 99), (blockIndex 152), ByShape.mark99, ByShape.mark152, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 99), (blockIndex 153), ByShape.mark99, ByShape.mark153, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 99), (blockIndex 154), ByShape.mark99, ByShape.mark154, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 99), (blockIndex 155), ByShape.mark99, ByShape.mark155, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 99), (blockIndex 156), ByShape.mark99, ByShape.mark156, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 99), (blockIndex 157), ByShape.mark99, ByShape.mark157, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 99), (blockIndex 158), ByShape.mark99, ByShape.mark158, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 99), (blockIndex 159), ByShape.mark99, ByShape.mark159, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 99), (blockIndex 160), ByShape.mark99, ByShape.mark160, ByShape.template159, [
       (EN.Certificate.SharedKeys.v13798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 99), (blockIndex 161), ByShape.mark99, ByShape.mark161, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14085,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives15968
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1600


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 8), (blockIndex 92), ByShape.mark8, ByShape.mark92, ByShape.template228, [
      (EN.Certificate.SharedKeys.v18165,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove136),
      (EN.Certificate.SharedKeys.v27637,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 8), (blockIndex 93), ByShape.mark8, ByShape.mark93, ByShape.template227, [
       (EN.Certificate.SharedKeys.v05701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 94), ByShape.mark8, ByShape.mark94, ByShape.template228, [
       (EN.Certificate.SharedKeys.v18156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 8), (blockIndex 95), ByShape.mark8, ByShape.mark95, ByShape.template227, [
       (EN.Certificate.SharedKeys.v05708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 96), ByShape.mark8, ByShape.mark96, ByShape.template228, [
       (EN.Certificate.SharedKeys.v18166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27639,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 8), (blockIndex 97), ByShape.mark8, ByShape.mark97, ByShape.template227, [
       (EN.Certificate.SharedKeys.v05722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 98), ByShape.mark8, ByShape.mark98, ByShape.template228, [
       (EN.Certificate.SharedKeys.v18170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 8), (blockIndex 99), ByShape.mark8, ByShape.mark99, ByShape.template227, [
       (EN.Certificate.SharedKeys.v05729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 100), ByShape.mark8, ByShape.mark100, ByShape.template228, [
       (EN.Certificate.SharedKeys.v18171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 8), (blockIndex 101), ByShape.mark8, ByShape.mark101, ByShape.template227, [
       (EN.Certificate.SharedKeys.v05736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 102), ByShape.mark8, ByShape.mark102, ByShape.template228, [
       (EN.Certificate.SharedKeys.v18168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 8), (blockIndex 103), ByShape.mark8, ByShape.mark103, ByShape.template228, [
       (EN.Certificate.SharedKeys.v18169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 8), (blockIndex 104), ByShape.mark8, ByShape.mark104, ByShape.template229, [
       (EN.Certificate.SharedKeys.v18343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27690,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 8), (blockIndex 105), ByShape.mark8, ByShape.mark105, ByShape.template229, [
       (EN.Certificate.SharedKeys.v18345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 8), (blockIndex 106), ByShape.mark8, ByShape.mark106, ByShape.template229, [
       (EN.Certificate.SharedKeys.v18344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 8), (blockIndex 107), ByShape.mark8, ByShape.mark107, ByShape.template229, [
       (EN.Certificate.SharedKeys.v18347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 8), (blockIndex 108), ByShape.mark8, ByShape.mark108, ByShape.template229, [
       (EN.Certificate.SharedKeys.v18346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 8), (blockIndex 109), ByShape.mark8, ByShape.mark109, ByShape.template229, [
       (EN.Certificate.SharedKeys.v18349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 8), (blockIndex 110), ByShape.mark8, ByShape.mark110, ByShape.template229, [
       (EN.Certificate.SharedKeys.v18350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 8), (blockIndex 111), ByShape.mark8, ByShape.mark111, ByShape.template229, [
       (EN.Certificate.SharedKeys.v18351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 8), (blockIndex 112), ByShape.mark8, ByShape.mark112, ByShape.template229, [
       (EN.Certificate.SharedKeys.v18352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 8), (blockIndex 113), ByShape.mark8, ByShape.mark113, ByShape.template230, [
       (EN.Certificate.SharedKeys.v19143,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v27965,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 8), (blockIndex 114), ByShape.mark8, ByShape.mark114, ByShape.template230, [
       (EN.Certificate.SharedKeys.v19145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v27967,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 8), (blockIndex 115), ByShape.mark8, ByShape.mark115, ByShape.template230, [
       (EN.Certificate.SharedKeys.v19144,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v27966,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 8), (blockIndex 116), ByShape.mark8, ByShape.mark116, ByShape.template230, [
       (EN.Certificate.SharedKeys.v19146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v27969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 8), (blockIndex 117), ByShape.mark8, ByShape.mark117, ByShape.template230, [
       (EN.Certificate.SharedKeys.v19148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v27971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 8), (blockIndex 118), ByShape.mark8, ByShape.mark118, ByShape.template230, [
       (EN.Certificate.SharedKeys.v19150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v27972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 8), (blockIndex 119), ByShape.mark8, ByShape.mark119, ByShape.template230, [
       (EN.Certificate.SharedKeys.v19149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v27970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 8), (blockIndex 120), ByShape.mark8, ByShape.mark120, ByShape.template230, [
       (EN.Certificate.SharedKeys.v19151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v27975,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 8), (blockIndex 121), ByShape.mark8, ByShape.mark121, ByShape.template230, [
       (EN.Certificate.SharedKeys.v19152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v27973,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 8), (blockIndex 122), ByShape.mark8, ByShape.mark122, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 8), (blockIndex 123), ByShape.mark8, ByShape.mark123, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove787)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1600
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives16000


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 99), (blockIndex 162), ByShape.mark99, ByShape.mark162, ByShape.template160, [
      (EN.Certificate.SharedKeys.v14145,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 99), (blockIndex 163), ByShape.mark99, ByShape.mark163, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 99), (blockIndex 164), ByShape.mark99, ByShape.mark164, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 99), (blockIndex 165), ByShape.mark99, ByShape.mark165, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 99), (blockIndex 166), ByShape.mark99, ByShape.mark166, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 99), (blockIndex 167), ByShape.mark99, ByShape.mark167, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 99), (blockIndex 168), ByShape.mark99, ByShape.mark168, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 99), (blockIndex 169), ByShape.mark99, ByShape.mark169, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 99), (blockIndex 170), ByShape.mark99, ByShape.mark170, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 99), (blockIndex 171), ByShape.mark99, ByShape.mark171, ByShape.template160, [
       (EN.Certificate.SharedKeys.v14296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 99), (blockIndex 172), ByShape.mark99, ByShape.mark172, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 99), (blockIndex 173), ByShape.mark99, ByShape.mark173, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 99), (blockIndex 174), ByShape.mark99, ByShape.mark174, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 99), (blockIndex 175), ByShape.mark99, ByShape.mark175, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 99), (blockIndex 176), ByShape.mark99, ByShape.mark176, ByShape.template161, [
       (EN.Certificate.SharedKeys.v02983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 99), (blockIndex 177), ByShape.mark99, ByShape.mark177, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 99), (blockIndex 178), ByShape.mark99, ByShape.mark178, ByShape.template161, [
       (EN.Certificate.SharedKeys.v03004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 99), (blockIndex 179), ByShape.mark99, ByShape.mark179, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08665,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 99), (blockIndex 180), ByShape.mark99, ByShape.mark180, ByShape.template161, [
       (EN.Certificate.SharedKeys.v03038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 99), (blockIndex 181), ByShape.mark99, ByShape.mark181, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 99), (blockIndex 182), ByShape.mark99, ByShape.mark182, ByShape.template161, [
       (EN.Certificate.SharedKeys.v03059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 99), (blockIndex 183), ByShape.mark99, ByShape.mark183, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08714,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 99), (blockIndex 184), ByShape.mark99, ByShape.mark184, ByShape.template161, [
       (EN.Certificate.SharedKeys.v03079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 99), (blockIndex 185), ByShape.mark99, ByShape.mark185, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 99), (blockIndex 186), ByShape.mark99, ByShape.mark186, ByShape.template162, [
       (EN.Certificate.SharedKeys.v08721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 99), (blockIndex 187), ByShape.mark99, ByShape.mark187, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10126,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 99), (blockIndex 188), ByShape.mark99, ByShape.mark188, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 99), (blockIndex 189), ByShape.mark99, ByShape.mark189, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 99), (blockIndex 190), ByShape.mark99, ByShape.mark190, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 99), (blockIndex 191), ByShape.mark99, ByShape.mark191, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 99), (blockIndex 192), ByShape.mark99, ByShape.mark192, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 99), (blockIndex 193), ByShape.mark99, ByShape.mark193, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives16000
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives16032


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 99), (blockIndex 194), ByShape.mark99, ByShape.mark194, ByShape.template163, [
      (EN.Certificate.SharedKeys.v10199,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 99), (blockIndex 195), ByShape.mark99, ByShape.mark195, ByShape.template163, [
       (EN.Certificate.SharedKeys.v10187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 99), (blockIndex 196), ByShape.mark99, ByShape.mark196, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 99), (blockIndex 197), ByShape.mark99, ByShape.mark197, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 99), (blockIndex 198), ByShape.mark99, ByShape.mark198, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12634,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 99), (blockIndex 199), ByShape.mark99, ByShape.mark199, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12616,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 99), (blockIndex 200), ByShape.mark99, ByShape.mark200, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 99), (blockIndex 201), ByShape.mark99, ByShape.mark201, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 99), (blockIndex 202), ByShape.mark99, ByShape.mark202, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 99), (blockIndex 203), ByShape.mark99, ByShape.mark203, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 99), (blockIndex 204), ByShape.mark99, ByShape.mark204, ByShape.template164, [
       (EN.Certificate.SharedKeys.v12623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 99), (blockIndex 205), ByShape.mark99, ByShape.mark205, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13221,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 99), (blockIndex 206), ByShape.mark99, ByShape.mark206, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 99), (blockIndex 207), ByShape.mark99, ByShape.mark207, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 99), (blockIndex 208), ByShape.mark99, ByShape.mark208, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 99), (blockIndex 209), ByShape.mark99, ByShape.mark209, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 99), (blockIndex 210), ByShape.mark99, ByShape.mark210, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 99), (blockIndex 211), ByShape.mark99, ByShape.mark211, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 99), (blockIndex 212), ByShape.mark99, ByShape.mark212, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 99), (blockIndex 213), ByShape.mark99, ByShape.mark213, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 99), (blockIndex 214), ByShape.mark99, ByShape.mark214, ByShape.template165, [
       (EN.Certificate.SharedKeys.v13377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 99), (blockIndex 215), ByShape.mark99, ByShape.mark215, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10671,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 99), (blockIndex 216), ByShape.mark99, ByShape.mark216, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10461,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 99), (blockIndex 217), ByShape.mark99, ByShape.mark217, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 99), (blockIndex 218), ByShape.mark99, ByShape.mark218, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10643,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 99), (blockIndex 219), ByShape.mark99, ByShape.mark219, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10517,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 99), (blockIndex 220), ByShape.mark99, ByShape.mark220, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 99), (blockIndex 221), ByShape.mark99, ByShape.mark221, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 99), (blockIndex 222), ByShape.mark99, ByShape.mark222, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10566,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 99), (blockIndex 223), ByShape.mark99, ByShape.mark223, ByShape.template166, [
       (EN.Certificate.SharedKeys.v10713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 99), (blockIndex 224), ByShape.mark99, ByShape.mark224, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 99), (blockIndex 225), ByShape.mark99, ByShape.mark225, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives16032
end
end
end

/- ENReplay.Batches.ProofsBlock345.B0030 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives16064


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 99), (blockIndex 226), ByShape.mark99, ByShape.mark226, ByShape.template167, [
      (EN.Certificate.SharedKeys.v11415,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 99), (blockIndex 227), ByShape.mark99, ByShape.mark227, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 99), (blockIndex 228), ByShape.mark99, ByShape.mark228, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 99), (blockIndex 229), ByShape.mark99, ByShape.mark229, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 99), (blockIndex 230), ByShape.mark99, ByShape.mark230, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11469,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 99), (blockIndex 231), ByShape.mark99, ByShape.mark231, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11462,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 99), (blockIndex 232), ByShape.mark99, ByShape.mark232, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 99), (blockIndex 233), ByShape.mark99, ByShape.mark233, ByShape.template167, [
       (EN.Certificate.SharedKeys.v11476,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 99), (blockIndex 234), ByShape.mark99, ByShape.mark234, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 99), (blockIndex 235), ByShape.mark99, ByShape.mark235, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 99), (blockIndex 236), ByShape.mark99, ByShape.mark236, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 99), (blockIndex 237), ByShape.mark99, ByShape.mark237, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 99), (blockIndex 238), ByShape.mark99, ByShape.mark238, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 99), (blockIndex 239), ByShape.mark99, ByShape.mark239, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 99), (blockIndex 240), ByShape.mark99, ByShape.mark240, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13810,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 99), (blockIndex 241), ByShape.mark99, ByShape.mark241, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 99), (blockIndex 242), ByShape.mark99, ByShape.mark242, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 99), (blockIndex 243), ByShape.mark99, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v13815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 99), (blockIndex 244), ByShape.mark99, ByShape.mark244, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 99), (blockIndex 245), ByShape.mark99, ByShape.mark245, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 99), (blockIndex 246), ByShape.mark99, ByShape.mark246, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 99), (blockIndex 247), ByShape.mark99, ByShape.mark247, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 99), (blockIndex 248), ByShape.mark99, ByShape.mark248, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 99), (blockIndex 249), ByShape.mark99, ByShape.mark249, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 99), (blockIndex 250), ByShape.mark99, ByShape.mark250, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 99), (blockIndex 251), ByShape.mark99, ByShape.mark251, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 99), (blockIndex 252), ByShape.mark99, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 99), (blockIndex 253), ByShape.mark99, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 99), (blockIndex 254), ByShape.mark99, ByShape.mark254, ByShape.template169, [
       (EN.Certificate.SharedKeys.v14322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 99), (blockIndex 255), ByShape.mark99, ByShape.mark255, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13557,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 99), (blockIndex 256), ByShape.mark99, ByShape.mark256, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13550,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 99), (blockIndex 257), ByShape.mark99, ByShape.mark257, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13490,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives16064
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives16096


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 99), (blockIndex 258), ByShape.mark99, ByShape.mark258, ByShape.template170, [
      (EN.Certificate.SharedKeys.v13470,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 99), (blockIndex 259), ByShape.mark99, ByShape.mark259, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13564,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 99), (blockIndex 260), ByShape.mark99, ByShape.mark260, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13524,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 99), (blockIndex 261), ByShape.mark99, ByShape.mark261, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13537,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 99), (blockIndex 262), ByShape.mark99, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 99), (blockIndex 263), ByShape.mark99, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v13531,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 99), (blockIndex 264), ByShape.mark99, ByShape.mark264, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 99), (blockIndex 265), ByShape.mark99, ByShape.mark265, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 99), (blockIndex 266), ByShape.mark99, ByShape.mark266, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 99), (blockIndex 267), ByShape.mark99, ByShape.mark267, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 99), (blockIndex 268), ByShape.mark99, ByShape.mark268, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 99), (blockIndex 269), ByShape.mark99, ByShape.mark269, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 99), (blockIndex 270), ByShape.mark99, ByShape.mark270, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 99), (blockIndex 271), ByShape.mark99, ByShape.mark271, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 99), (blockIndex 272), ByShape.mark99, ByShape.mark272, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 99), (blockIndex 273), ByShape.mark99, ByShape.mark273, ByShape.template171, [
       (EN.Certificate.SharedKeys.v14641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 99), (blockIndex 274), ByShape.mark99, ByShape.mark274, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14699,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 99), (blockIndex 275), ByShape.mark99, ByShape.mark275, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 99), (blockIndex 276), ByShape.mark99, ByShape.mark276, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 99), (blockIndex 277), ByShape.mark99, ByShape.mark277, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 99), (blockIndex 278), ByShape.mark99, ByShape.mark278, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 99), (blockIndex 279), ByShape.mark99, ByShape.mark279, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 99), (blockIndex 280), ByShape.mark99, ByShape.mark280, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 99), (blockIndex 281), ByShape.mark99, ByShape.mark281, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14816,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 99), (blockIndex 282), ByShape.mark99, ByShape.mark282, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 99), (blockIndex 283), ByShape.mark99, ByShape.mark283, ByShape.template172, [
       (EN.Certificate.SharedKeys.v14823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 99), (blockIndex 284), ByShape.mark99, ByShape.mark284, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 99), (blockIndex 285), ByShape.mark99, ByShape.mark285, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 99), (blockIndex 286), ByShape.mark99, ByShape.mark286, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 99), (blockIndex 287), ByShape.mark99, ByShape.mark287, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 99), (blockIndex 288), ByShape.mark99, ByShape.mark288, ByShape.template173, [
       (EN.Certificate.SharedKeys.v14943,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 99), (blockIndex 289), ByShape.mark99, ByShape.mark289, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives16096
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives16128


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 99), (blockIndex 290), ByShape.mark99, ByShape.mark290, ByShape.template173, [
      (EN.Certificate.SharedKeys.v15105,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 99), (blockIndex 291), ByShape.mark99, ByShape.mark291, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 99), (blockIndex 292), ByShape.mark99, ByShape.mark292, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 99), (blockIndex 293), ByShape.mark99, ByShape.mark293, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 99), (blockIndex 294), ByShape.mark99, ByShape.mark294, ByShape.template173, [
       (EN.Certificate.SharedKeys.v15111,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 99), (blockIndex 295), ByShape.mark99, ByShape.mark295, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 99), (blockIndex 296), ByShape.mark99, ByShape.mark296, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 99), (blockIndex 297), ByShape.mark99, ByShape.mark297, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 99), (blockIndex 298), ByShape.mark99, ByShape.mark298, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 99), (blockIndex 299), ByShape.mark99, ByShape.mark299, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 99), (blockIndex 300), ByShape.mark99, ByShape.mark300, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 99), (blockIndex 301), ByShape.mark99, ByShape.mark301, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 99), (blockIndex 302), ByShape.mark99, ByShape.mark302, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 99), (blockIndex 303), ByShape.mark99, ByShape.mark303, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 99), (blockIndex 304), ByShape.mark99, ByShape.mark304, ByShape.template174, [
       (EN.Certificate.SharedKeys.v14864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 99), (blockIndex 305), ByShape.mark99, ByShape.mark305, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 99), (blockIndex 306), ByShape.mark99, ByShape.mark306, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14949,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 99), (blockIndex 307), ByShape.mark99, ByShape.mark307, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 99), (blockIndex 308), ByShape.mark99, ByShape.mark308, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 99), (blockIndex 309), ByShape.mark99, ByShape.mark309, ByShape.template175, [
       (EN.Certificate.SharedKeys.v14949,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 99), (blockIndex 310), ByShape.mark99, ByShape.mark310, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 99), (blockIndex 311), ByShape.mark99, ByShape.mark311, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 99), (blockIndex 312), ByShape.mark99, ByShape.mark312, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 99), (blockIndex 313), ByShape.mark99, ByShape.mark313, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 99), (blockIndex 314), ByShape.mark99, ByShape.mark314, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 99), (blockIndex 315), ByShape.mark99, ByShape.mark315, ByShape.template175, [
       (EN.Certificate.SharedKeys.v15096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 99), (blockIndex 316), ByShape.mark99, ByShape.mark316, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 99), (blockIndex 317), ByShape.mark99, ByShape.mark317, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 99), (blockIndex 318), ByShape.mark99, ByShape.mark318, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 99), (blockIndex 319), ByShape.mark99, ByShape.mark319, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 99), (blockIndex 320), ByShape.mark99, ByShape.mark320, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 99), (blockIndex 321), ByShape.mark99, ByShape.mark321, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15252,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives16128
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives16160


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 99), (blockIndex 322), ByShape.mark99, ByShape.mark322, ByShape.template176, [
      (EN.Certificate.SharedKeys.v15185,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 99), (blockIndex 323), ByShape.mark99, ByShape.mark323, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 99), (blockIndex 324), ByShape.mark99, ByShape.mark324, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 99), (blockIndex 325), ByShape.mark99, ByShape.mark325, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 99), (blockIndex 326), ByShape.mark99, ByShape.mark326, ByShape.template176, [
       (EN.Certificate.SharedKeys.v15234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 99), (blockIndex 327), ByShape.mark99, ByShape.mark327, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 99), (blockIndex 328), ByShape.mark99, ByShape.mark328, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 99), (blockIndex 329), ByShape.mark99, ByShape.mark329, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 99), (blockIndex 330), ByShape.mark99, ByShape.mark330, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 99), (blockIndex 331), ByShape.mark99, ByShape.mark331, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 99), (blockIndex 332), ByShape.mark99, ByShape.mark332, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 99), (blockIndex 333), ByShape.mark99, ByShape.mark333, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 99), (blockIndex 334), ByShape.mark99, ByShape.mark334, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 99), (blockIndex 335), ByShape.mark99, ByShape.mark335, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 99), (blockIndex 336), ByShape.mark99, ByShape.mark336, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 99), (blockIndex 337), ByShape.mark99, ByShape.mark337, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 99), (blockIndex 338), ByShape.mark99, ByShape.mark338, ByShape.template177, [
       (EN.Certificate.SharedKeys.v15396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 100), (blockIndex 100), ByShape.mark100, ByShape.mark100, ByShape.template178,
       [(EN.Certificate.SharedKeys.v17822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 100), (blockIndex 101), ByShape.mark100, ByShape.mark101, ByShape.template179,
       [(EN.Certificate.SharedKeys.v08760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 100), (blockIndex 102), ByShape.mark100, ByShape.mark102, ByShape.template178,
       [(EN.Certificate.SharedKeys.v17800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v32119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove836)]⟩,
     ⟨(blockIndex 100), (blockIndex 103), ByShape.mark100, ByShape.mark103, ByShape.template178,
       [(EN.Certificate.SharedKeys.v17807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32118,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove837)]⟩,
     ⟨(blockIndex 100), (blockIndex 104), ByShape.mark100, ByShape.mark104, ByShape.template180,
       [(EN.Certificate.SharedKeys.v19589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 100), (blockIndex 105), ByShape.mark100, ByShape.mark105, ByShape.template180,
       [(EN.Certificate.SharedKeys.v19594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 100), (blockIndex 106), ByShape.mark100, ByShape.mark106, ByShape.template180,
       [(EN.Certificate.SharedKeys.v19559,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 100), (blockIndex 107), ByShape.mark100, ByShape.mark107, ByShape.template180,
       [(EN.Certificate.SharedKeys.v19598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 100), (blockIndex 108), ByShape.mark100, ByShape.mark108, ByShape.template180,
       [(EN.Certificate.SharedKeys.v19601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 100), (blockIndex 109), ByShape.mark100, ByShape.mark109, ByShape.template180,
       [(EN.Certificate.SharedKeys.v19603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 100), (blockIndex 110), ByShape.mark100, ByShape.mark110, ByShape.template180,
       [(EN.Certificate.SharedKeys.v19604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 100), (blockIndex 111), ByShape.mark100, ByShape.mark111, ByShape.template180,
       [(EN.Certificate.SharedKeys.v19568,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 100), (blockIndex 112), ByShape.mark100, ByShape.mark112, ByShape.template180,
       [(EN.Certificate.SharedKeys.v19576,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 100), (blockIndex 113), ByShape.mark100, ByShape.mark113, ByShape.template181,
       [(EN.Certificate.SharedKeys.v19641,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 100), (blockIndex 114), ByShape.mark100, ByShape.mark114, ByShape.template181,
       [(EN.Certificate.SharedKeys.v19652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives16160
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives16192


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 100), (blockIndex 115), ByShape.mark100, ByShape.mark115, ByShape.template181,
      [(EN.Certificate.SharedKeys.v19611,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
      (EN.Certificate.SharedKeys.v32673,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 100), (blockIndex 116), ByShape.mark100, ByShape.mark116, ByShape.template181,
       [(EN.Certificate.SharedKeys.v19653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32675,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 100), (blockIndex 117), ByShape.mark100, ByShape.mark117, ByShape.template181,
       [(EN.Certificate.SharedKeys.v19646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 100), (blockIndex 118), ByShape.mark100, ByShape.mark118, ByShape.template181,
       [(EN.Certificate.SharedKeys.v19650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32672,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 100), (blockIndex 119), ByShape.mark100, ByShape.mark119, ByShape.template181,
       [(EN.Certificate.SharedKeys.v19651,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 100), (blockIndex 120), ByShape.mark100, ByShape.mark120, ByShape.template181,
       [(EN.Certificate.SharedKeys.v19620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 100), (blockIndex 121), ByShape.mark100, ByShape.mark121, ByShape.template181,
       [(EN.Certificate.SharedKeys.v19628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v32676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 100), (blockIndex 122), ByShape.mark100, ByShape.mark122, ByShape.template185,
       [(EN.Certificate.SharedKeys.v20981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 100), (blockIndex 123), ByShape.mark100, ByShape.mark123, ByShape.template185,
       [(EN.Certificate.SharedKeys.v20987,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 100), (blockIndex 124), ByShape.mark100, ByShape.mark124, ByShape.template185,
       [(EN.Certificate.SharedKeys.v20960,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33245,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 100), (blockIndex 125), ByShape.mark100, ByShape.mark125, ByShape.template185,
       [(EN.Certificate.SharedKeys.v20990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 100), (blockIndex 126), ByShape.mark100, ByShape.mark126, ByShape.template185,
       [(EN.Certificate.SharedKeys.v20987,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v33255,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 100), (blockIndex 127), ByShape.mark100, ByShape.mark127, ByShape.template185,
       [(EN.Certificate.SharedKeys.v20993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 100), (blockIndex 128), ByShape.mark100, ByShape.mark128, ByShape.template185,
       [(EN.Certificate.SharedKeys.v20994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 100), (blockIndex 129), ByShape.mark100, ByShape.mark129, ByShape.template185,
       [(EN.Certificate.SharedKeys.v20993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v33279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 100), (blockIndex 130), ByShape.mark100, ByShape.mark130, ByShape.template185,
       [(EN.Certificate.SharedKeys.v20970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v33293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 100), (blockIndex 131), ByShape.mark100, ByShape.mark131, ByShape.template185,
       [(EN.Certificate.SharedKeys.v20970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v33291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 100), (blockIndex 132), ByShape.mark100, ByShape.mark132, ByShape.template186,
       [(EN.Certificate.SharedKeys.v22805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 100), (blockIndex 133), ByShape.mark100, ByShape.mark133, ByShape.template186,
       [(EN.Certificate.SharedKeys.v22793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 100), (blockIndex 134), ByShape.mark100, ByShape.mark134, ByShape.template186,
       [(EN.Certificate.SharedKeys.v22772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 100), (blockIndex 135), ByShape.mark100, ByShape.mark135, ByShape.template186,
       [(EN.Certificate.SharedKeys.v22807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 100), (blockIndex 136), ByShape.mark100, ByShape.mark136, ByShape.template186,
       [(EN.Certificate.SharedKeys.v22798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 100), (blockIndex 137), ByShape.mark100, ByShape.mark137, ByShape.template186,
       [(EN.Certificate.SharedKeys.v22808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 100), (blockIndex 138), ByShape.mark100, ByShape.mark138, ByShape.template186,
       [(EN.Certificate.SharedKeys.v22763,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 100), (blockIndex 139), ByShape.mark100, ByShape.mark139, ByShape.template186,
       [(EN.Certificate.SharedKeys.v22802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 100), (blockIndex 140), ByShape.mark100, ByShape.mark140, ByShape.template186,
       [(EN.Certificate.SharedKeys.v22780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v38156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 100), (blockIndex 141), ByShape.mark100, ByShape.mark141, ByShape.template187,
       [(EN.Certificate.SharedKeys.v26816,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 100), (blockIndex 142), ByShape.mark100, ByShape.mark142, ByShape.template187,
       [(EN.Certificate.SharedKeys.v26822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38205,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 100), (blockIndex 143), ByShape.mark100, ByShape.mark143, ByShape.template187,
       [(EN.Certificate.SharedKeys.v26782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 100), (blockIndex 144), ByShape.mark100, ByShape.mark144, ByShape.template187,
       [(EN.Certificate.SharedKeys.v26831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 100), (blockIndex 145), ByShape.mark100, ByShape.mark145, ByShape.template187,
       [(EN.Certificate.SharedKeys.v26827,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 100), (blockIndex 146), ByShape.mark100, ByShape.mark146, ByShape.template187,
       [(EN.Certificate.SharedKeys.v26834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38216,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives16192
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives16224


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 100), (blockIndex 147), ByShape.mark100, ByShape.mark147, ByShape.template187,
      [(EN.Certificate.SharedKeys.v26836,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
      (EN.Certificate.SharedKeys.v38220,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 100), (blockIndex 148), ByShape.mark100, ByShape.mark148, ByShape.template187,
       [(EN.Certificate.SharedKeys.v26792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 100), (blockIndex 149), ByShape.mark100, ByShape.mark149, ByShape.template187,
       [(EN.Certificate.SharedKeys.v26837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 100), (blockIndex 150), ByShape.mark100, ByShape.mark150, ByShape.template187,
       [(EN.Certificate.SharedKeys.v26801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v38221,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 100), (blockIndex 151), ByShape.mark100, ByShape.mark151, ByShape.template188,
       [(EN.Certificate.SharedKeys.v26880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 100), (blockIndex 152), ByShape.mark100, ByShape.mark152, ByShape.template188,
       [(EN.Certificate.SharedKeys.v26896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38738,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 100), (blockIndex 153), ByShape.mark100, ByShape.mark153, ByShape.template188,
       [(EN.Certificate.SharedKeys.v26846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 100), (blockIndex 154), ByShape.mark100, ByShape.mark154, ByShape.template188,
       [(EN.Certificate.SharedKeys.v26897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 100), (blockIndex 155), ByShape.mark100, ByShape.mark155, ByShape.template188,
       [(EN.Certificate.SharedKeys.v26886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 100), (blockIndex 156), ByShape.mark100, ByShape.mark156, ByShape.template188,
       [(EN.Certificate.SharedKeys.v26895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 100), (blockIndex 157), ByShape.mark100, ByShape.mark157, ByShape.template188,
       [(EN.Certificate.SharedKeys.v26891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 100), (blockIndex 158), ByShape.mark100, ByShape.mark158, ByShape.template188,
       [(EN.Certificate.SharedKeys.v26856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 100), (blockIndex 159), ByShape.mark100, ByShape.mark159, ByShape.template188,
       [(EN.Certificate.SharedKeys.v26898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 100), (blockIndex 160), ByShape.mark100, ByShape.mark160, ByShape.template188,
       [(EN.Certificate.SharedKeys.v26865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v38728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 100), (blockIndex 161), ByShape.mark100, ByShape.mark161, ByShape.template189,
       [(EN.Certificate.SharedKeys.v30807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 100), (blockIndex 162), ByShape.mark100, ByShape.mark162, ByShape.template189,
       [(EN.Certificate.SharedKeys.v30814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 100), (blockIndex 163), ByShape.mark100, ByShape.mark163, ByShape.template189,
       [(EN.Certificate.SharedKeys.v30783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 100), (blockIndex 164), ByShape.mark100, ByShape.mark164, ByShape.template189,
       [(EN.Certificate.SharedKeys.v30818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 100), (blockIndex 165), ByShape.mark100, ByShape.mark165, ByShape.template189,
       [(EN.Certificate.SharedKeys.v30814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v38765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 100), (blockIndex 166), ByShape.mark100, ByShape.mark166, ByShape.template189,
       [(EN.Certificate.SharedKeys.v30822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 100), (blockIndex 167), ByShape.mark100, ByShape.mark167, ByShape.template189,
       [(EN.Certificate.SharedKeys.v30824,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 100), (blockIndex 168), ByShape.mark100, ByShape.mark168, ByShape.template189,
       [(EN.Certificate.SharedKeys.v30822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v38775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 100), (blockIndex 169), ByShape.mark100, ByShape.mark169, ByShape.template189,
       [(EN.Certificate.SharedKeys.v30794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 100), (blockIndex 170), ByShape.mark100, ByShape.mark170, ByShape.template189,
       [(EN.Certificate.SharedKeys.v30825,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v38783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 100), (blockIndex 171), ByShape.mark100, ByShape.mark171, ByShape.template189,
       [(EN.Certificate.SharedKeys.v30794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v38759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 100), (blockIndex 172), ByShape.mark100, ByShape.mark172, ByShape.template190,
       [(EN.Certificate.SharedKeys.v08833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 100), (blockIndex 173), ByShape.mark100, ByShape.mark173, ByShape.template191,
       [(EN.Certificate.SharedKeys.v22536,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 100), (blockIndex 174), ByShape.mark100, ByShape.mark174, ByShape.template190,
       [(EN.Certificate.SharedKeys.v08861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 100), (blockIndex 175), ByShape.mark100, ByShape.mark175, ByShape.template191,
       [(EN.Certificate.SharedKeys.v22535,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 100), (blockIndex 176), ByShape.mark100, ByShape.mark176, ByShape.template190,
       [(EN.Certificate.SharedKeys.v08707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 100), (blockIndex 177), ByShape.mark100, ByShape.mark177, ByShape.template191,
       [(EN.Certificate.SharedKeys.v22526,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 100), (blockIndex 178), ByShape.mark100, ByShape.mark178, ByShape.template190,
       [(EN.Certificate.SharedKeys.v08882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives16224
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives16256


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 100), (blockIndex 179), ByShape.mark100, ByShape.mark179, ByShape.template191,
      [(EN.Certificate.SharedKeys.v22523,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
      (EN.Certificate.SharedKeys.v38257,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 100), (blockIndex 180), ByShape.mark100, ByShape.mark180, ByShape.template190,
       [(EN.Certificate.SharedKeys.v08896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 100), (blockIndex 181), ByShape.mark100, ByShape.mark181, ByShape.template191,
       [(EN.Certificate.SharedKeys.v22537,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 100), (blockIndex 182), ByShape.mark100, ByShape.mark182, ByShape.template190,
       [(EN.Certificate.SharedKeys.v08903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 100), (blockIndex 183), ByShape.mark100, ByShape.mark183, ByShape.template191,
       [(EN.Certificate.SharedKeys.v22531,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 100), (blockIndex 184), ByShape.mark100, ByShape.mark184, ByShape.template190,
       [(EN.Certificate.SharedKeys.v08756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 100), (blockIndex 185), ByShape.mark100, ByShape.mark185, ByShape.template191,
       [(EN.Certificate.SharedKeys.v22533,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v38272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 100), (blockIndex 186), ByShape.mark100, ByShape.mark186, ByShape.template191,
       [(EN.Certificate.SharedKeys.v22532,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove330),
       (EN.Certificate.SharedKeys.v38267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 100), (blockIndex 187), ByShape.mark100, ByShape.mark187, ByShape.template192,
       [(EN.Certificate.SharedKeys.v26579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38825,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 100), (blockIndex 188), ByShape.mark100, ByShape.mark188, ByShape.template192,
       [(EN.Certificate.SharedKeys.v26584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38829,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 100), (blockIndex 189), ByShape.mark100, ByShape.mark189, ByShape.template192,
       [(EN.Certificate.SharedKeys.v26549,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 100), (blockIndex 190), ByShape.mark100, ByShape.mark190, ByShape.template192,
       [(EN.Certificate.SharedKeys.v26573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38828,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 100), (blockIndex 191), ByShape.mark100, ByShape.mark191, ByShape.template192,
       [(EN.Certificate.SharedKeys.v26588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 100), (blockIndex 192), ByShape.mark100, ByShape.mark192, ByShape.template192,
       [(EN.Certificate.SharedKeys.v26593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38831,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 100), (blockIndex 193), ByShape.mark100, ByShape.mark193, ByShape.template192,
       [(EN.Certificate.SharedKeys.v26591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38830,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 100), (blockIndex 194), ByShape.mark100, ByShape.mark194, ByShape.template192,
       [(EN.Certificate.SharedKeys.v26558,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 100), (blockIndex 195), ByShape.mark100, ByShape.mark195, ByShape.template192,
       [(EN.Certificate.SharedKeys.v26592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v38815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove986)]⟩,
     ⟨(blockIndex 100), (blockIndex 196), ByShape.mark100, ByShape.mark196, ByShape.template193,
       [(EN.Certificate.SharedKeys.v26746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 100), (blockIndex 197), ByShape.mark100, ByShape.mark197, ByShape.template193,
       [(EN.Certificate.SharedKeys.v26751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 100), (blockIndex 198), ByShape.mark100, ByShape.mark198, ByShape.template193,
       [(EN.Certificate.SharedKeys.v26721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 100), (blockIndex 199), ByShape.mark100, ByShape.mark199, ByShape.template193,
       [(EN.Certificate.SharedKeys.v26749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38907,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 100), (blockIndex 200), ByShape.mark100, ByShape.mark200, ByShape.template193,
       [(EN.Certificate.SharedKeys.v26747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38906,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 100), (blockIndex 201), ByShape.mark100, ByShape.mark201, ByShape.template193,
       [(EN.Certificate.SharedKeys.v26745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 100), (blockIndex 202), ByShape.mark100, ByShape.mark202, ByShape.template193,
       [(EN.Certificate.SharedKeys.v26748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 100), (blockIndex 203), ByShape.mark100, ByShape.mark203, ByShape.template193,
       [(EN.Certificate.SharedKeys.v26730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 100), (blockIndex 204), ByShape.mark100, ByShape.mark204, ByShape.template193,
       [(EN.Certificate.SharedKeys.v26750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v38894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 100), (blockIndex 205), ByShape.mark100, ByShape.mark205, ByShape.template194,
       [(EN.Certificate.SharedKeys.v30918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 100), (blockIndex 206), ByShape.mark100, ByShape.mark206, ByShape.template194,
       [(EN.Certificate.SharedKeys.v30929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 100), (blockIndex 207), ByShape.mark100, ByShape.mark207, ByShape.template194,
       [(EN.Certificate.SharedKeys.v30897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 100), (blockIndex 208), ByShape.mark100, ByShape.mark208, ByShape.template194,
       [(EN.Certificate.SharedKeys.v30924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 100), (blockIndex 209), ByShape.mark100, ByShape.mark209, ByShape.template194,
       [(EN.Certificate.SharedKeys.v30925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove344),
       (EN.Certificate.SharedKeys.v38965,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 100), (blockIndex 210), ByShape.mark100, ByShape.mark210, ByShape.template194,
       [(EN.Certificate.SharedKeys.v30934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives16256
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives16288


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 100), (blockIndex 211), ByShape.mark100, ByShape.mark211, ByShape.template194,
      [(EN.Certificate.SharedKeys.v30932,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
      (EN.Certificate.SharedKeys.v39031,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 100), (blockIndex 212), ByShape.mark100, ByShape.mark212, ByShape.template194,
       [(EN.Certificate.SharedKeys.v30933,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v38976,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 100), (blockIndex 213), ByShape.mark100, ByShape.mark213, ByShape.template194,
       [(EN.Certificate.SharedKeys.v30905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v39010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 100), (blockIndex 214), ByShape.mark100, ByShape.mark214, ByShape.template194,
       [(EN.Certificate.SharedKeys.v30935,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove343),
       (EN.Certificate.SharedKeys.v38986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 100), (blockIndex 215), ByShape.mark100, ByShape.mark215, ByShape.template195,
       [(EN.Certificate.SharedKeys.v28179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 100), (blockIndex 216), ByShape.mark100, ByShape.mark216, ByShape.template195,
       [(EN.Certificate.SharedKeys.v28149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 100), (blockIndex 217), ByShape.mark100, ByShape.mark217, ByShape.template195,
       [(EN.Certificate.SharedKeys.v28177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 100), (blockIndex 218), ByShape.mark100, ByShape.mark218, ByShape.template195,
       [(EN.Certificate.SharedKeys.v28170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 100), (blockIndex 219), ByShape.mark100, ByShape.mark219, ByShape.template195,
       [(EN.Certificate.SharedKeys.v28157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 100), (blockIndex 220), ByShape.mark100, ByShape.mark220, ByShape.template195,
       [(EN.Certificate.SharedKeys.v28175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 100), (blockIndex 221), ByShape.mark100, ByShape.mark221, ByShape.template195,
       [(EN.Certificate.SharedKeys.v28140,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 100), (blockIndex 222), ByShape.mark100, ByShape.mark222, ByShape.template195,
       [(EN.Certificate.SharedKeys.v28164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 100), (blockIndex 223), ByShape.mark100, ByShape.mark223, ByShape.template195,
       [(EN.Certificate.SharedKeys.v28176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v39143,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 100), (blockIndex 224), ByShape.mark100, ByShape.mark224, ByShape.template196,
       [(EN.Certificate.SharedKeys.v34889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 100), (blockIndex 225), ByShape.mark100, ByShape.mark225, ByShape.template196,
       [(EN.Certificate.SharedKeys.v34869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 100), (blockIndex 226), ByShape.mark100, ByShape.mark226, ByShape.template196,
       [(EN.Certificate.SharedKeys.v34882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 100), (blockIndex 227), ByShape.mark100, ByShape.mark227, ByShape.template196,
       [(EN.Certificate.SharedKeys.v34876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 100), (blockIndex 228), ByShape.mark100, ByShape.mark228, ByShape.template196,
       [(EN.Certificate.SharedKeys.v34890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v39278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 100), (blockIndex 229), ByShape.mark100, ByShape.mark229, ByShape.template196,
       [(EN.Certificate.SharedKeys.v34898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 100), (blockIndex 230), ByShape.mark100, ByShape.mark230, ByShape.template196,
       [(EN.Certificate.SharedKeys.v34901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 100), (blockIndex 231), ByShape.mark100, ByShape.mark231, ByShape.template196,
       [(EN.Certificate.SharedKeys.v34894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 100), (blockIndex 232), ByShape.mark100, ByShape.mark232, ByShape.template196,
       [(EN.Certificate.SharedKeys.v34899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v39289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 100), (blockIndex 233), ByShape.mark100, ByShape.mark233, ByShape.template196,
       [(EN.Certificate.SharedKeys.v34902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v39299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 100), (blockIndex 234), ByShape.mark100, ByShape.mark234, ByShape.template197,
       [(EN.Certificate.SharedKeys.v36799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39503,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 100), (blockIndex 235), ByShape.mark100, ByShape.mark235, ByShape.template197,
       [(EN.Certificate.SharedKeys.v36806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39507,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 100), (blockIndex 236), ByShape.mark100, ByShape.mark236, ByShape.template197,
       [(EN.Certificate.SharedKeys.v36785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39485,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 100), (blockIndex 237), ByShape.mark100, ByShape.mark237, ByShape.template197,
       [(EN.Certificate.SharedKeys.v36808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39510,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 100), (blockIndex 238), ByShape.mark100, ByShape.mark238, ByShape.template197,
       [(EN.Certificate.SharedKeys.v36797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39512,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 100), (blockIndex 239), ByShape.mark100, ByShape.mark239, ByShape.template197,
       [(EN.Certificate.SharedKeys.v36804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39513,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 100), (blockIndex 240), ByShape.mark100, ByShape.mark240, ByShape.template197,
       [(EN.Certificate.SharedKeys.v36805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v39447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 100), (blockIndex 241), ByShape.mark100, ByShape.mark241, ByShape.template197,
       [(EN.Certificate.SharedKeys.v36783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39492,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 100), (blockIndex 242), ByShape.mark100, ByShape.mark242, ByShape.template197,
       [(EN.Certificate.SharedKeys.v36807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v39458,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives16288
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1632


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 8), (blockIndex 124), ByShape.mark8, ByShape.mark124, ByShape.template231, [
      (EN.Certificate.SharedKeys.v19294,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove146),
      (EN.Certificate.SharedKeys.v28033,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 8), (blockIndex 125), ByShape.mark8, ByShape.mark125, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 8), (blockIndex 126), ByShape.mark8, ByShape.mark126, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v28032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 8), (blockIndex 127), ByShape.mark8, ByShape.mark127, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 8), (blockIndex 128), ByShape.mark8, ByShape.mark128, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 8), (blockIndex 129), ByShape.mark8, ByShape.mark129, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v28037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 8), (blockIndex 130), ByShape.mark8, ByShape.mark130, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 8), (blockIndex 131), ByShape.mark8, ByShape.mark131, ByShape.template231, [
       (EN.Certificate.SharedKeys.v19300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v28040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 8), (blockIndex 132), ByShape.mark8, ByShape.mark132, ByShape.template232, [
       (EN.Certificate.SharedKeys.v22271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 8), (blockIndex 133), ByShape.mark8, ByShape.mark133, ByShape.template232, [
       (EN.Certificate.SharedKeys.v22272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 8), (blockIndex 134), ByShape.mark8, ByShape.mark134, ByShape.template232, [
       (EN.Certificate.SharedKeys.v22273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 8), (blockIndex 135), ByShape.mark8, ByShape.mark135, ByShape.template232, [
       (EN.Certificate.SharedKeys.v22274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 8), (blockIndex 136), ByShape.mark8, ByShape.mark136, ByShape.template232, [
       (EN.Certificate.SharedKeys.v22276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 8), (blockIndex 137), ByShape.mark8, ByShape.mark137, ByShape.template232, [
       (EN.Certificate.SharedKeys.v22277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 8), (blockIndex 138), ByShape.mark8, ByShape.mark138, ByShape.template232, [
       (EN.Certificate.SharedKeys.v22278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 8), (blockIndex 139), ByShape.mark8, ByShape.mark139, ByShape.template232, [
       (EN.Certificate.SharedKeys.v22279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 8), (blockIndex 140), ByShape.mark8, ByShape.mark140, ByShape.template232, [
       (EN.Certificate.SharedKeys.v22280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove809)]⟩,
     ⟨(blockIndex 8), (blockIndex 141), ByShape.mark8, ByShape.mark141, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 8), (blockIndex 142), ByShape.mark8, ByShape.mark142, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 8), (blockIndex 143), ByShape.mark8, ByShape.mark143, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 8), (blockIndex 144), ByShape.mark8, ByShape.mark144, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22438,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 8), (blockIndex 145), ByShape.mark8, ByShape.mark145, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v28842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 8), (blockIndex 146), ByShape.mark8, ByShape.mark146, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22440,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 8), (blockIndex 147), ByShape.mark8, ByShape.mark147, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22441,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 8), (blockIndex 148), ByShape.mark8, ByShape.mark148, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 8), (blockIndex 149), ByShape.mark8, ByShape.mark149, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v28858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 8), (blockIndex 150), ByShape.mark8, ByShape.mark150, ByShape.template233, [
       (EN.Certificate.SharedKeys.v22443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 8), (blockIndex 151), ByShape.mark8, ByShape.mark151, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29491,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 8), (blockIndex 152), ByShape.mark8, ByShape.mark152, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29492,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 8), (blockIndex 153), ByShape.mark8, ByShape.mark153, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29493,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 8), (blockIndex 154), ByShape.mark8, ByShape.mark154, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29494,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove815)]⟩,
     ⟨(blockIndex 8), (blockIndex 155), ByShape.mark8, ByShape.mark155, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29500,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove815)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1632
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives16320


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 100), (blockIndex 243), ByShape.mark100, ByShape.mark243, ByShape.template197,
      [(EN.Certificate.SharedKeys.v36809,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove409),
      (EN.Certificate.SharedKeys.v39468,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 100), (blockIndex 244), ByShape.mark100, ByShape.mark244, ByShape.template198,
       [(EN.Certificate.SharedKeys.v37903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 100), (blockIndex 245), ByShape.mark100, ByShape.mark245, ByShape.template198,
       [(EN.Certificate.SharedKeys.v37910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39689,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 100), (blockIndex 246), ByShape.mark100, ByShape.mark246, ByShape.template198,
       [(EN.Certificate.SharedKeys.v37881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 100), (blockIndex 247), ByShape.mark100, ByShape.mark247, ByShape.template198,
       [(EN.Certificate.SharedKeys.v37914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 100), (blockIndex 248), ByShape.mark100, ByShape.mark248, ByShape.template198,
       [(EN.Certificate.SharedKeys.v37905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove412),
       (EN.Certificate.SharedKeys.v39617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 100), (blockIndex 249), ByShape.mark100, ByShape.mark249, ByShape.template198,
       [(EN.Certificate.SharedKeys.v37919,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 100), (blockIndex 250), ByShape.mark100, ByShape.mark250, ByShape.template198,
       [(EN.Certificate.SharedKeys.v37922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 100), (blockIndex 251), ByShape.mark100, ByShape.mark251, ByShape.template198,
       [(EN.Certificate.SharedKeys.v37917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 100), (blockIndex 252), ByShape.mark100, ByShape.mark252, ByShape.template198,
       [(EN.Certificate.SharedKeys.v37889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 100), (blockIndex 253), ByShape.mark100, ByShape.mark253, ByShape.template198,
       [(EN.Certificate.SharedKeys.v37921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove412),
       (EN.Certificate.SharedKeys.v39640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 100), (blockIndex 254), ByShape.mark100, ByShape.mark254, ByShape.template198,
       [(EN.Certificate.SharedKeys.v37923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v39650,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 100), (blockIndex 255), ByShape.mark100, ByShape.mark255, ByShape.template199,
       [(EN.Certificate.SharedKeys.v22997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 100), (blockIndex 256), ByShape.mark100, ByShape.mark256, ByShape.template199,
       [(EN.Certificate.SharedKeys.v22998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 100), (blockIndex 257), ByShape.mark100, ByShape.mark257, ByShape.template199,
       [(EN.Certificate.SharedKeys.v22960,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 100), (blockIndex 258), ByShape.mark100, ByShape.mark258, ByShape.template199,
       [(EN.Certificate.SharedKeys.v22990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 100), (blockIndex 259), ByShape.mark100, ByShape.mark259, ByShape.template199,
       [(EN.Certificate.SharedKeys.v22999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 100), (blockIndex 260), ByShape.mark100, ByShape.mark260, ByShape.template199,
       [(EN.Certificate.SharedKeys.v22995,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 100), (blockIndex 261), ByShape.mark100, ByShape.mark261, ByShape.template199,
       [(EN.Certificate.SharedKeys.v22969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 100), (blockIndex 262), ByShape.mark100, ByShape.mark262, ByShape.template199,
       [(EN.Certificate.SharedKeys.v22977,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 100), (blockIndex 263), ByShape.mark100, ByShape.mark263, ByShape.template199,
       [(EN.Certificate.SharedKeys.v22996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove529),
       (EN.Certificate.SharedKeys.v38330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1204)]⟩,
     ⟨(blockIndex 100), (blockIndex 264), ByShape.mark100, ByShape.mark264, ByShape.template200,
       [(EN.Certificate.SharedKeys.v27040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 100), (blockIndex 265), ByShape.mark100, ByShape.mark265, ByShape.template200,
       [(EN.Certificate.SharedKeys.v27045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 100), (blockIndex 266), ByShape.mark100, ByShape.mark266, ByShape.template200,
       [(EN.Certificate.SharedKeys.v27019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 100), (blockIndex 267), ByShape.mark100, ByShape.mark267, ByShape.template200,
       [(EN.Certificate.SharedKeys.v27040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 100), (blockIndex 268), ByShape.mark100, ByShape.mark268, ByShape.template200,
       [(EN.Certificate.SharedKeys.v27045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 100), (blockIndex 269), ByShape.mark100, ByShape.mark269, ByShape.template200,
       [(EN.Certificate.SharedKeys.v27049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 100), (blockIndex 270), ByShape.mark100, ByShape.mark270, ByShape.template200,
       [(EN.Certificate.SharedKeys.v27048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 100), (blockIndex 271), ByShape.mark100, ByShape.mark271, ByShape.template200,
       [(EN.Certificate.SharedKeys.v27028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 100), (blockIndex 272), ByShape.mark100, ByShape.mark272, ByShape.template200,
       [(EN.Certificate.SharedKeys.v27028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove531),
       (EN.Certificate.SharedKeys.v38838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1207)]⟩,
     ⟨(blockIndex 100), (blockIndex 273), ByShape.mark100, ByShape.mark273, ByShape.template200,
       [(EN.Certificate.SharedKeys.v27049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove532),
       (EN.Certificate.SharedKeys.v38858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1206)]⟩,
     ⟨(blockIndex 100), (blockIndex 274), ByShape.mark100, ByShape.mark274, ByShape.template201,
       [(EN.Certificate.SharedKeys.v27091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38946,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives16320
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives16352


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 100), (blockIndex 275), ByShape.mark100, ByShape.mark275, ByShape.template201,
      [(EN.Certificate.SharedKeys.v27101,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
      (EN.Certificate.SharedKeys.v38951,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 100), (blockIndex 276), ByShape.mark100, ByShape.mark276, ByShape.template201,
       [(EN.Certificate.SharedKeys.v27057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 100), (blockIndex 277), ByShape.mark100, ByShape.mark277, ByShape.template201,
       [(EN.Certificate.SharedKeys.v27100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 100), (blockIndex 278), ByShape.mark100, ByShape.mark278, ByShape.template201,
       [(EN.Certificate.SharedKeys.v27099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38949,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 100), (blockIndex 279), ByShape.mark100, ByShape.mark279, ByShape.template201,
       [(EN.Certificate.SharedKeys.v27097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38948,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 100), (blockIndex 280), ByShape.mark100, ByShape.mark280, ByShape.template201,
       [(EN.Certificate.SharedKeys.v27098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 100), (blockIndex 281), ByShape.mark100, ByShape.mark281, ByShape.template201,
       [(EN.Certificate.SharedKeys.v27076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 100), (blockIndex 282), ByShape.mark100, ByShape.mark282, ByShape.template201,
       [(EN.Certificate.SharedKeys.v27067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1217)]⟩,
     ⟨(blockIndex 100), (blockIndex 283), ByShape.mark100, ByShape.mark283, ByShape.template201,
       [(EN.Certificate.SharedKeys.v27102,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v38937,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1216)]⟩,
     ⟨(blockIndex 100), (blockIndex 284), ByShape.mark100, ByShape.mark284, ByShape.template202,
       [(EN.Certificate.SharedKeys.v31064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 100), (blockIndex 285), ByShape.mark100, ByShape.mark285, ByShape.template202,
       [(EN.Certificate.SharedKeys.v31082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 100), (blockIndex 286), ByShape.mark100, ByShape.mark286, ByShape.template202,
       [(EN.Certificate.SharedKeys.v31026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39094,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 100), (blockIndex 287), ByShape.mark100, ByShape.mark287, ByShape.template202,
       [(EN.Certificate.SharedKeys.v31077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 100), (blockIndex 288), ByShape.mark100, ByShape.mark288, ByShape.template202,
       [(EN.Certificate.SharedKeys.v31071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 100), (blockIndex 289), ByShape.mark100, ByShape.mark289, ByShape.template202,
       [(EN.Certificate.SharedKeys.v31090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 100), (blockIndex 290), ByShape.mark100, ByShape.mark290, ByShape.template202,
       [(EN.Certificate.SharedKeys.v31089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 100), (blockIndex 291), ByShape.mark100, ByShape.mark291, ByShape.template202,
       [(EN.Certificate.SharedKeys.v31086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 100), (blockIndex 292), ByShape.mark100, ByShape.mark292, ByShape.template202,
       [(EN.Certificate.SharedKeys.v31047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 100), (blockIndex 293), ByShape.mark100, ByShape.mark293, ByShape.template202,
       [(EN.Certificate.SharedKeys.v31037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 100), (blockIndex 294), ByShape.mark100, ByShape.mark294, ByShape.template202,
       [(EN.Certificate.SharedKeys.v31091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove546),
       (EN.Certificate.SharedKeys.v39077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1220)]⟩,
     ⟨(blockIndex 100), (blockIndex 295), ByShape.mark100, ByShape.mark295, ByShape.template203,
       [(EN.Certificate.SharedKeys.v30581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 100), (blockIndex 296), ByShape.mark100, ByShape.mark296, ByShape.template203,
       [(EN.Certificate.SharedKeys.v30561,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39260,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 100), (blockIndex 297), ByShape.mark100, ByShape.mark297, ByShape.template203,
       [(EN.Certificate.SharedKeys.v30537,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 100), (blockIndex 298), ByShape.mark100, ByShape.mark298, ByShape.template203,
       [(EN.Certificate.SharedKeys.v30576,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 100), (blockIndex 299), ByShape.mark100, ByShape.mark299, ByShape.template203,
       [(EN.Certificate.SharedKeys.v30567,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 100), (blockIndex 300), ByShape.mark100, ByShape.mark300, ByShape.template203,
       [(EN.Certificate.SharedKeys.v30579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 100), (blockIndex 301), ByShape.mark100, ByShape.mark301, ByShape.template203,
       [(EN.Certificate.SharedKeys.v30527,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39245,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 100), (blockIndex 302), ByShape.mark100, ByShape.mark302, ByShape.template203,
       [(EN.Certificate.SharedKeys.v30572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39211,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 100), (blockIndex 303), ByShape.mark100, ByShape.mark303, ByShape.template203,
       [(EN.Certificate.SharedKeys.v30546,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 100), (blockIndex 304), ByShape.mark100, ByShape.mark304, ByShape.template203,
       [(EN.Certificate.SharedKeys.v30580,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v39221,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1268)]⟩,
     ⟨(blockIndex 100), (blockIndex 305), ByShape.mark100, ByShape.mark305, ByShape.template204,
       [(EN.Certificate.SharedKeys.v36855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39425,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 100), (blockIndex 306), ByShape.mark100, ByShape.mark306, ByShape.template204,
       [(EN.Certificate.SharedKeys.v36849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives16352
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives16384


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 100), (blockIndex 307), ByShape.mark100, ByShape.mark307, ByShape.template204,
      [(EN.Certificate.SharedKeys.v36824,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
      (EN.Certificate.SharedKeys.v39407,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 100), (blockIndex 308), ByShape.mark100, ByShape.mark308, ByShape.template204,
       [(EN.Certificate.SharedKeys.v36855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 100), (blockIndex 309), ByShape.mark100, ByShape.mark309, ByShape.template204,
       [(EN.Certificate.SharedKeys.v36849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 100), (blockIndex 310), ByShape.mark100, ByShape.mark310, ByShape.template204,
       [(EN.Certificate.SharedKeys.v36861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39434,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 100), (blockIndex 311), ByShape.mark100, ByShape.mark311, ByShape.template204,
       [(EN.Certificate.SharedKeys.v36862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 100), (blockIndex 312), ByShape.mark100, ByShape.mark312, ByShape.template204,
       [(EN.Certificate.SharedKeys.v36835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 100), (blockIndex 313), ByShape.mark100, ByShape.mark313, ByShape.template204,
       [(EN.Certificate.SharedKeys.v36858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove586),
       (EN.Certificate.SharedKeys.v39380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 100), (blockIndex 314), ByShape.mark100, ByShape.mark314, ByShape.template204,
       [(EN.Certificate.SharedKeys.v36835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 100), (blockIndex 315), ByShape.mark100, ByShape.mark315, ByShape.template204,
       [(EN.Certificate.SharedKeys.v36861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v39390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1270)]⟩,
     ⟨(blockIndex 100), (blockIndex 316), ByShape.mark100, ByShape.mark316, ByShape.template205,
       [(EN.Certificate.SharedKeys.v36891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 100), (blockIndex 317), ByShape.mark100, ByShape.mark317, ByShape.template205,
       [(EN.Certificate.SharedKeys.v36901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 100), (blockIndex 318), ByShape.mark100, ByShape.mark318, ByShape.template205,
       [(EN.Certificate.SharedKeys.v36870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39576,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 100), (blockIndex 319), ByShape.mark100, ByShape.mark319, ByShape.template205,
       [(EN.Certificate.SharedKeys.v36902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 100), (blockIndex 320), ByShape.mark100, ByShape.mark320, ByShape.template205,
       [(EN.Certificate.SharedKeys.v36897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 100), (blockIndex 321), ByShape.mark100, ByShape.mark321, ByShape.template205,
       [(EN.Certificate.SharedKeys.v36900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 100), (blockIndex 322), ByShape.mark100, ByShape.mark322, ByShape.template205,
       [(EN.Certificate.SharedKeys.v36891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove596),
       (EN.Certificate.SharedKeys.v39538,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 100), (blockIndex 323), ByShape.mark100, ByShape.mark323, ByShape.template205,
       [(EN.Certificate.SharedKeys.v36879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v39583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 100), (blockIndex 324), ByShape.mark100, ByShape.mark324, ByShape.template205,
       [(EN.Certificate.SharedKeys.v36901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove596),
       (EN.Certificate.SharedKeys.v39549,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 100), (blockIndex 325), ByShape.mark100, ByShape.mark325, ByShape.template205,
       [(EN.Certificate.SharedKeys.v36870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove596),
       (EN.Certificate.SharedKeys.v39526,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 100), (blockIndex 326), ByShape.mark100, ByShape.mark326, ByShape.template205,
       [(EN.Certificate.SharedKeys.v36902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove596),
       (EN.Certificate.SharedKeys.v39559,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1279)]⟩,
     ⟨(blockIndex 100), (blockIndex 327), ByShape.mark100, ByShape.mark327, ByShape.template206,
       [(EN.Certificate.SharedKeys.v37965,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 100), (blockIndex 328), ByShape.mark100, ByShape.mark328, ByShape.template206,
       [(EN.Certificate.SharedKeys.v37971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 100), (blockIndex 329), ByShape.mark100, ByShape.mark329, ByShape.template206,
       [(EN.Certificate.SharedKeys.v37936,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 100), (blockIndex 330), ByShape.mark100, ByShape.mark330, ByShape.template206,
       [(EN.Certificate.SharedKeys.v37975,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 100), (blockIndex 331), ByShape.mark100, ByShape.mark331, ByShape.template206,
       [(EN.Certificate.SharedKeys.v37957,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 100), (blockIndex 332), ByShape.mark100, ByShape.mark332, ByShape.template206,
       [(EN.Certificate.SharedKeys.v37977,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 100), (blockIndex 333), ByShape.mark100, ByShape.mark333, ByShape.template206,
       [(EN.Certificate.SharedKeys.v37978,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 100), (blockIndex 334), ByShape.mark100, ByShape.mark334, ByShape.template206,
       [(EN.Certificate.SharedKeys.v37965,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove599),
       (EN.Certificate.SharedKeys.v39734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 100), (blockIndex 335), ByShape.mark100, ByShape.mark335, ByShape.template206,
       [(EN.Certificate.SharedKeys.v37944,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v39779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 100), (blockIndex 336), ByShape.mark100, ByShape.mark336, ByShape.template206,
       [(EN.Certificate.SharedKeys.v37971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove599),
       (EN.Certificate.SharedKeys.v39745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 100), (blockIndex 337), ByShape.mark100, ByShape.mark337, ByShape.template206,
       [(EN.Certificate.SharedKeys.v37936,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove599),
       (EN.Certificate.SharedKeys.v39709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩,
     ⟨(blockIndex 100), (blockIndex 338), ByShape.mark100, ByShape.mark338, ByShape.template206,
       [(EN.Certificate.SharedKeys.v37975,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove599),
       (EN.Certificate.SharedKeys.v39755,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0010.maskMove1284)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives16384
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives16416


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 101), (blockIndex 101), ByShape.mark101, ByShape.mark101, ByShape.template152,
      [(EN.Certificate.SharedKeys.v03057,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 101), (blockIndex 102), ByShape.mark101, ByShape.mark102, ByShape.template153,
       [(EN.Certificate.SharedKeys.v08718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 101), (blockIndex 103), ByShape.mark101, ByShape.mark103, ByShape.template153,
       [(EN.Certificate.SharedKeys.v08725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 101), (blockIndex 104), ByShape.mark101, ByShape.mark104, ByShape.template154,
       [(EN.Certificate.SharedKeys.v10102,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 101), (blockIndex 105), ByShape.mark101, ByShape.mark105, ByShape.template154,
       [(EN.Certificate.SharedKeys.v10129,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 101), (blockIndex 106), ByShape.mark101, ByShape.mark106, ByShape.template154,
       [(EN.Certificate.SharedKeys.v10089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 101), (blockIndex 107), ByShape.mark101, ByShape.mark107, ByShape.template154,
       [(EN.Certificate.SharedKeys.v10155,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 101), (blockIndex 108), ByShape.mark101, ByShape.mark108, ByShape.template154,
       [(EN.Certificate.SharedKeys.v10168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 101), (blockIndex 109), ByShape.mark101, ByShape.mark109, ByShape.template154,
       [(EN.Certificate.SharedKeys.v10195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 101), (blockIndex 110), ByShape.mark101, ByShape.mark110, ByShape.template154,
       [(EN.Certificate.SharedKeys.v10202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 101), (blockIndex 111), ByShape.mark101, ByShape.mark111, ByShape.template154,
       [(EN.Certificate.SharedKeys.v10183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 101), (blockIndex 112), ByShape.mark101, ByShape.mark112, ByShape.template154,
       [(EN.Certificate.SharedKeys.v10190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 101), (blockIndex 113), ByShape.mark101, ByShape.mark113, ByShape.template155,
       [(EN.Certificate.SharedKeys.v10464,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 101), (blockIndex 114), ByShape.mark101, ByShape.mark114, ByShape.template155,
       [(EN.Certificate.SharedKeys.v10674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 101), (blockIndex 115), ByShape.mark101, ByShape.mark115, ByShape.template155,
       [(EN.Certificate.SharedKeys.v10646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 101), (blockIndex 116), ByShape.mark101, ByShape.mark116, ByShape.template155,
       [(EN.Certificate.SharedKeys.v10695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 101), (blockIndex 117), ByShape.mark101, ByShape.mark117, ByShape.template155,
       [(EN.Certificate.SharedKeys.v10520,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 101), (blockIndex 118), ByShape.mark101, ByShape.mark118, ByShape.template155,
       [(EN.Certificate.SharedKeys.v10611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 101), (blockIndex 119), ByShape.mark101, ByShape.mark119, ByShape.template155,
       [(EN.Certificate.SharedKeys.v10569,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 101), (blockIndex 120), ByShape.mark101, ByShape.mark120, ByShape.template155,
       [(EN.Certificate.SharedKeys.v10709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 101), (blockIndex 121), ByShape.mark101, ByShape.mark121, ByShape.template155,
       [(EN.Certificate.SharedKeys.v10716,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 101), (blockIndex 122), ByShape.mark101, ByShape.mark122, ByShape.template156,
       [(EN.Certificate.SharedKeys.v11298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 101), (blockIndex 123), ByShape.mark101, ByShape.mark123, ByShape.template156,
       [(EN.Certificate.SharedKeys.v11385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 101), (blockIndex 124), ByShape.mark101, ByShape.mark124, ByShape.template156,
       [(EN.Certificate.SharedKeys.v11337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 101), (blockIndex 125), ByShape.mark101, ByShape.mark125, ByShape.template156,
       [(EN.Certificate.SharedKeys.v11418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 101), (blockIndex 126), ByShape.mark101, ByShape.mark126, ByShape.template156,
       [(EN.Certificate.SharedKeys.v11392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 101), (blockIndex 127), ByShape.mark101, ByShape.mark127, ByShape.template156,
       [(EN.Certificate.SharedKeys.v11445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 101), (blockIndex 128), ByShape.mark101, ByShape.mark128, ByShape.template156,
       [(EN.Certificate.SharedKeys.v11465,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 101), (blockIndex 129), ByShape.mark101, ByShape.mark129, ByShape.template156,
       [(EN.Certificate.SharedKeys.v11452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 101), (blockIndex 130), ByShape.mark101, ByShape.mark130, ByShape.template156,
       [(EN.Certificate.SharedKeys.v11472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 101), (blockIndex 131), ByShape.mark101, ByShape.mark131, ByShape.template156,
       [(EN.Certificate.SharedKeys.v11478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 101), (blockIndex 132), ByShape.mark101, ByShape.mark132, ByShape.template157,
       [(EN.Certificate.SharedKeys.v12630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives16416
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives16448


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 101), (blockIndex 133), ByShape.mark101, ByShape.mark133, ByShape.template157,
      [(EN.Certificate.SharedKeys.v12598,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 101), (blockIndex 134), ByShape.mark101, ByShape.mark134, ByShape.template157,
       [(EN.Certificate.SharedKeys.v12619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 101), (blockIndex 135), ByShape.mark101, ByShape.mark135, ByShape.template157,
       [(EN.Certificate.SharedKeys.v12637,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 101), (blockIndex 136), ByShape.mark101, ByShape.mark136, ByShape.template157,
       [(EN.Certificate.SharedKeys.v12605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 101), (blockIndex 137), ByShape.mark101, ByShape.mark137, ByShape.template157,
       [(EN.Certificate.SharedKeys.v12644,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 101), (blockIndex 138), ByShape.mark101, ByShape.mark138, ByShape.template157,
       [(EN.Certificate.SharedKeys.v12591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 101), (blockIndex 139), ByShape.mark101, ByShape.mark139, ByShape.template157,
       [(EN.Certificate.SharedKeys.v12612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 101), (blockIndex 140), ByShape.mark101, ByShape.mark140, ByShape.template157,
       [(EN.Certificate.SharedKeys.v12626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 101), (blockIndex 141), ByShape.mark101, ByShape.mark141, ByShape.template158,
       [(EN.Certificate.SharedKeys.v13179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 101), (blockIndex 142), ByShape.mark101, ByShape.mark142, ByShape.template158,
       [(EN.Certificate.SharedKeys.v13223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 101), (blockIndex 143), ByShape.mark101, ByShape.mark143, ByShape.template158,
       [(EN.Certificate.SharedKeys.v13270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 101), (blockIndex 144), ByShape.mark101, ByShape.mark144, ByShape.template158,
       [(EN.Certificate.SharedKeys.v13309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 101), (blockIndex 145), ByShape.mark101, ByShape.mark145, ByShape.template158,
       [(EN.Certificate.SharedKeys.v13276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 101), (blockIndex 146), ByShape.mark101, ByShape.mark146, ByShape.template158,
       [(EN.Certificate.SharedKeys.v13334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 101), (blockIndex 147), ByShape.mark101, ByShape.mark147, ByShape.template158,
       [(EN.Certificate.SharedKeys.v13353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 101), (blockIndex 148), ByShape.mark101, ByShape.mark148, ByShape.template158,
       [(EN.Certificate.SharedKeys.v13366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 101), (blockIndex 149), ByShape.mark101, ByShape.mark149, ByShape.template158,
       [(EN.Certificate.SharedKeys.v13372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 101), (blockIndex 150), ByShape.mark101, ByShape.mark150, ByShape.template158,
       [(EN.Certificate.SharedKeys.v13379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 101), (blockIndex 151), ByShape.mark101, ByShape.mark151, ByShape.template159,
       [(EN.Certificate.SharedKeys.v13652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 101), (blockIndex 152), ByShape.mark101, ByShape.mark152, ByShape.template159,
       [(EN.Certificate.SharedKeys.v13710,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 101), (blockIndex 153), ByShape.mark101, ByShape.mark153, ByShape.template159,
       [(EN.Certificate.SharedKeys.v13757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 101), (blockIndex 154), ByShape.mark101, ByShape.mark154, ByShape.template159,
       [(EN.Certificate.SharedKeys.v13790,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 101), (blockIndex 155), ByShape.mark101, ByShape.mark155, ByShape.template159,
       [(EN.Certificate.SharedKeys.v13704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 101), (blockIndex 156), ByShape.mark101, ByShape.mark156, ByShape.template159,
       [(EN.Certificate.SharedKeys.v13784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 101), (blockIndex 157), ByShape.mark101, ByShape.mark157, ByShape.template159,
       [(EN.Certificate.SharedKeys.v13751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 101), (blockIndex 158), ByShape.mark101, ByShape.mark158, ByShape.template159,
       [(EN.Certificate.SharedKeys.v13805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 101), (blockIndex 159), ByShape.mark101, ByShape.mark159, ByShape.template159,
       [(EN.Certificate.SharedKeys.v13811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 101), (blockIndex 160), ByShape.mark101, ByShape.mark160, ByShape.template159,
       [(EN.Certificate.SharedKeys.v13817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 101), (blockIndex 161), ByShape.mark101, ByShape.mark161, ByShape.template160,
       [(EN.Certificate.SharedKeys.v14097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 101), (blockIndex 162), ByShape.mark101, ByShape.mark162, ByShape.template160,
       [(EN.Certificate.SharedKeys.v14159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 101), (blockIndex 163), ByShape.mark101, ByShape.mark163, ByShape.template160,
       [(EN.Certificate.SharedKeys.v14204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 101), (blockIndex 164), ByShape.mark101, ByShape.mark164, ByShape.template160,
       [(EN.Certificate.SharedKeys.v14236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives16448
end
end
end
