/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block313.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0006843
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007866
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007930
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007931
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GroupedProofsBlock313.B0012 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives2112


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 207), mark15, mark207, template131, [
      (EN.Certificate.SharedKeys.v07703, maskMove72)]⟩,
     ⟨(blockIndex 15), (blockIndex 208), mark15, mark208, template131, [
       (EN.Certificate.SharedKeys.v07669, maskMove74)]⟩,
     ⟨(blockIndex 15), (blockIndex 209), mark15, mark209, template131, [
       (EN.Certificate.SharedKeys.v07694, maskMove72)]⟩,
     ⟨(blockIndex 15), (blockIndex 210), mark15, mark210, template131, [
       (EN.Certificate.SharedKeys.v07698, maskMove72)]⟩,
     ⟨(blockIndex 15), (blockIndex 211), mark15, mark211, template132, [
       (EN.Certificate.SharedKeys.v07832, maskMove76)]⟩,
     ⟨(blockIndex 15), (blockIndex 212), mark15, mark212, template132, [
       (EN.Certificate.SharedKeys.v07845, maskMove76)]⟩,
     ⟨(blockIndex 15), (blockIndex 213), mark15, mark213, template132, [
       (EN.Certificate.SharedKeys.v07851, maskMove76)]⟩,
     ⟨(blockIndex 15), (blockIndex 214), mark15, mark214, template132, [
       (EN.Certificate.SharedKeys.v07858, maskMove76)]⟩,
     ⟨(blockIndex 15), (blockIndex 215), mark15, mark215, template132, [
       (EN.Certificate.SharedKeys.v07740, maskMove76)]⟩,
     ⟨(blockIndex 15), (blockIndex 216), mark15, mark216, template132, [
       (EN.Certificate.SharedKeys.v07772, maskMove76)]⟩,
     ⟨(blockIndex 15), (blockIndex 217), mark15, mark217, template132, [
       (EN.Certificate.SharedKeys.v07805, maskMove76)]⟩,
     ⟨(blockIndex 15), (blockIndex 218), mark15, mark218, template132, [
       (EN.Certificate.SharedKeys.v07812, maskMove77)]⟩,
     ⟨(blockIndex 15), (blockIndex 219), mark15, mark219, template133, [
       (EN.Certificate.SharedKeys.v08032, maskMove78)]⟩,
     ⟨(blockIndex 15), (blockIndex 220), mark15, mark220, template133, [
       (EN.Certificate.SharedKeys.v08045, maskMove78)]⟩,
     ⟨(blockIndex 15), (blockIndex 221), mark15, mark221, template133, [
       (EN.Certificate.SharedKeys.v08051, maskMove78)]⟩,
     ⟨(blockIndex 15), (blockIndex 222), mark15, mark222, template133, [
       (EN.Certificate.SharedKeys.v07902, maskMove78)]⟩,
     ⟨(blockIndex 15), (blockIndex 223), mark15, mark223, template133, [
       (EN.Certificate.SharedKeys.v08058, maskMove78)]⟩,
     ⟨(blockIndex 15), (blockIndex 224), mark15, mark224, template133, [
       (EN.Certificate.SharedKeys.v07940, maskMove78)]⟩,
     ⟨(blockIndex 15), (blockIndex 225), mark15, mark225, template133, [
       (EN.Certificate.SharedKeys.v07972, maskMove78)]⟩,
     ⟨(blockIndex 15), (blockIndex 226), mark15, mark226, template133, [
       (EN.Certificate.SharedKeys.v08005, maskMove78)]⟩,
     ⟨(blockIndex 15), (blockIndex 227), mark15, mark227, template133, [
       (EN.Certificate.SharedKeys.v08012, maskMove79)]⟩,
     ⟨(blockIndex 16), (blockIndex 16), mark16, mark16, template134, [
       (EN.Certificate.SharedKeys.v15962, maskMove93), (EN.Certificate.SharedKeys.v16403,
       maskMove762)]⟩,
     ⟨(blockIndex 16), (blockIndex 18), mark16, mark18, template134, [
       (EN.Certificate.SharedKeys.v15963, maskMove93), (EN.Certificate.SharedKeys.v16404,
       maskMove762)]⟩,
     ⟨(blockIndex 16), (blockIndex 19), mark16, mark19, template135, [
       (EN.Certificate.SharedKeys.v03896, maskMove8)]⟩,
     ⟨(blockIndex 16), (blockIndex 20), mark16, mark20, template134, [
       (EN.Certificate.SharedKeys.v15961, maskMove93), (EN.Certificate.SharedKeys.v16406,
       maskMove762)]⟩,
     ⟨(blockIndex 16), (blockIndex 21), mark16, mark21, template134, [
       (EN.Certificate.SharedKeys.v15961, maskMove95), (EN.Certificate.SharedKeys.v16405,
       maskMove763)]⟩,
     ⟨(blockIndex 16), (blockIndex 22), mark16, mark22, template136, [
       (EN.Certificate.SharedKeys.v16024, maskMove97), (EN.Certificate.SharedKeys.v16439,
       maskMove764)]⟩,
     ⟨(blockIndex 16), (blockIndex 23), mark16, mark23, template136, [
       (EN.Certificate.SharedKeys.v16029, maskMove97), (EN.Certificate.SharedKeys.v16450,
       maskMove764)]⟩,
     ⟨(blockIndex 16), (blockIndex 24), mark16, mark24, template136, [
       (EN.Certificate.SharedKeys.v16030, maskMove97), (EN.Certificate.SharedKeys.v16451,
       maskMove764)]⟩,
     ⟨(blockIndex 16), (blockIndex 25), mark16, mark25, template136, [
       (EN.Certificate.SharedKeys.v16026, maskMove97), (EN.Certificate.SharedKeys.v16445,
       maskMove764)]⟩,
     ⟨(blockIndex 16), (blockIndex 26), mark16, mark26, template136, [
       (EN.Certificate.SharedKeys.v16031, maskMove97), (EN.Certificate.SharedKeys.v16454,
       maskMove764)]⟩,
     ⟨(blockIndex 16), (blockIndex 27), mark16, mark27, template136, [
       (EN.Certificate.SharedKeys.v16028, maskMove99), (EN.Certificate.SharedKeys.v16452,
       maskMove764)]⟩] (by checked_rfl)

end Representatives2112

namespace Representatives2144


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 28), mark16, mark28, template137, [
      (EN.Certificate.SharedKeys.v03879, maskMove10)]⟩,
     ⟨(blockIndex 16), (blockIndex 29), mark16, mark29, template138, [
       (EN.Certificate.SharedKeys.v16215, maskMove111), (EN.Certificate.SharedKeys.v17654,
       maskMove770)]⟩,
     ⟨(blockIndex 16), (blockIndex 30), mark16, mark30, template137, [
       (EN.Certificate.SharedKeys.v03885, maskMove10)]⟩,
     ⟨(blockIndex 16), (blockIndex 31), mark16, mark31, template138, [
       (EN.Certificate.SharedKeys.v16219, maskMove111), (EN.Certificate.SharedKeys.v17657,
       maskMove770)]⟩,
     ⟨(blockIndex 16), (blockIndex 32), mark16, mark32, template137, [
       (EN.Certificate.SharedKeys.v03890, maskMove10)]⟩,
     ⟨(blockIndex 16), (blockIndex 33), mark16, mark33, template138, [
       (EN.Certificate.SharedKeys.v16220, maskMove111), (EN.Certificate.SharedKeys.v17658,
       maskMove770)]⟩,
     ⟨(blockIndex 16), (blockIndex 34), mark16, mark34, template137, [
       (EN.Certificate.SharedKeys.v03895, maskMove12)]⟩,
     ⟨(blockIndex 16), (blockIndex 35), mark16, mark35, template138, [
       (EN.Certificate.SharedKeys.v16221, maskMove111), (EN.Certificate.SharedKeys.v17659,
       maskMove770)]⟩,
     ⟨(blockIndex 16), (blockIndex 36), mark16, mark36, template138, [
       (EN.Certificate.SharedKeys.v16223, maskMove111), (EN.Certificate.SharedKeys.v17660,
       maskMove770)]⟩,
     ⟨(blockIndex 16), (blockIndex 37), mark16, mark37, template139, [
       (EN.Certificate.SharedKeys.v16262, maskMove113), (EN.Certificate.SharedKeys.v17669,
       maskMove774)]⟩,
     ⟨(blockIndex 16), (blockIndex 38), mark16, mark38, template139, [
       (EN.Certificate.SharedKeys.v16271, maskMove113), (EN.Certificate.SharedKeys.v17672,
       maskMove774)]⟩,
     ⟨(blockIndex 16), (blockIndex 39), mark16, mark39, template139, [
       (EN.Certificate.SharedKeys.v16272, maskMove113), (EN.Certificate.SharedKeys.v17673,
       maskMove774)]⟩,
     ⟨(blockIndex 16), (blockIndex 40), mark16, mark40, template139, [
       (EN.Certificate.SharedKeys.v16267, maskMove113), (EN.Certificate.SharedKeys.v17669,
       maskMove776)]⟩,
     ⟨(blockIndex 16), (blockIndex 41), mark16, mark41, template139, [
       (EN.Certificate.SharedKeys.v16273, maskMove113), (EN.Certificate.SharedKeys.v17674,
       maskMove774)]⟩,
     ⟨(blockIndex 16), (blockIndex 42), mark16, mark42, template139, [
       (EN.Certificate.SharedKeys.v16275, maskMove113), (EN.Certificate.SharedKeys.v17674,
       maskMove776)]⟩,
     ⟨(blockIndex 16), (blockIndex 43), mark16, mark43, template140, [
       (EN.Certificate.SharedKeys.v16399, maskMove125), (EN.Certificate.SharedKeys.v17733,
       maskMove782)]⟩,
     ⟨(blockIndex 16), (blockIndex 44), mark16, mark44, template140, [
       (EN.Certificate.SharedKeys.v16403, maskMove125), (EN.Certificate.SharedKeys.v17737,
       maskMove782)]⟩,
     ⟨(blockIndex 16), (blockIndex 45), mark16, mark45, template140, [
       (EN.Certificate.SharedKeys.v16404, maskMove125), (EN.Certificate.SharedKeys.v17738,
       maskMove782)]⟩,
     ⟨(blockIndex 16), (blockIndex 46), mark16, mark46, template140, [
       (EN.Certificate.SharedKeys.v16405, maskMove125), (EN.Certificate.SharedKeys.v17740,
       maskMove782)]⟩,
     ⟨(blockIndex 16), (blockIndex 47), mark16, mark47, template140, [
       (EN.Certificate.SharedKeys.v16405, maskMove126), (EN.Certificate.SharedKeys.v17739,
       maskMove782)]⟩,
     ⟨(blockIndex 16), (blockIndex 48), mark16, mark48, template140, [
       (EN.Certificate.SharedKeys.v16407, maskMove125), (EN.Certificate.SharedKeys.v17741,
       maskMove782)]⟩,
     ⟨(blockIndex 16), (blockIndex 49), mark16, mark49, template141, [
       (EN.Certificate.SharedKeys.v16439, maskMove129), (EN.Certificate.SharedKeys.v17753,
       maskMove785)]⟩,
     ⟨(blockIndex 16), (blockIndex 50), mark16, mark50, template141, [
       (EN.Certificate.SharedKeys.v16450, maskMove129), (EN.Certificate.SharedKeys.v17757,
       maskMove785)]⟩,
     ⟨(blockIndex 16), (blockIndex 51), mark16, mark51, template141, [
       (EN.Certificate.SharedKeys.v16451, maskMove129), (EN.Certificate.SharedKeys.v17758,
       maskMove785)]⟩,
     ⟨(blockIndex 16), (blockIndex 52), mark16, mark52, template141, [
       (EN.Certificate.SharedKeys.v16445, maskMove129), (EN.Certificate.SharedKeys.v17753,
       maskMove787)]⟩,
     ⟨(blockIndex 16), (blockIndex 53), mark16, mark53, template141, [
       (EN.Certificate.SharedKeys.v16453, maskMove129), (EN.Certificate.SharedKeys.v17760,
       maskMove785)]⟩,
     ⟨(blockIndex 16), (blockIndex 54), mark16, mark54, template141, [
       (EN.Certificate.SharedKeys.v16452, maskMove129), (EN.Certificate.SharedKeys.v17759,
       maskMove785)]⟩,
     ⟨(blockIndex 16), (blockIndex 55), mark16, mark55, template141, [
       (EN.Certificate.SharedKeys.v16455, maskMove129), (EN.Certificate.SharedKeys.v17760,
       maskMove787)]⟩,
     ⟨(blockIndex 16), (blockIndex 56), mark16, mark56, template142, [
       (EN.Certificate.SharedKeys.v03878, maskMove8)]⟩,
     ⟨(blockIndex 16), (blockIndex 57), mark16, mark57, template143, [
       (EN.Certificate.SharedKeys.v16216, maskMove162), (EN.Certificate.SharedKeys.v17976,
       maskMove824)]⟩,
     ⟨(blockIndex 16), (blockIndex 58), mark16, mark58, template142, [
       (EN.Certificate.SharedKeys.v03884, maskMove8)]⟩,
     ⟨(blockIndex 16), (blockIndex 59), mark16, mark59, template143, [
       (EN.Certificate.SharedKeys.v16224, maskMove162), (EN.Certificate.SharedKeys.v17979,
       maskMove824)]⟩] (by checked_rfl)

end Representatives2144

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives2176


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 60), mark16, mark60, template142, [
      (EN.Certificate.SharedKeys.v03889, maskMove9)]⟩,
     ⟨(blockIndex 16), (blockIndex 61), mark16, mark61, template143, [
       (EN.Certificate.SharedKeys.v16225, maskMove162), (EN.Certificate.SharedKeys.v17980,
       maskMove824)]⟩,
     ⟨(blockIndex 16), (blockIndex 62), mark16, mark62, template142, [
       (EN.Certificate.SharedKeys.v03895, maskMove8)]⟩,
     ⟨(blockIndex 16), (blockIndex 63), mark16, mark63, template143, [
       (EN.Certificate.SharedKeys.v16221, maskMove162), (EN.Certificate.SharedKeys.v17982,
       maskMove824)]⟩,
     ⟨(blockIndex 16), (blockIndex 64), mark16, mark64, template143, [
       (EN.Certificate.SharedKeys.v16226, maskMove162), (EN.Certificate.SharedKeys.v17984,
       maskMove824)]⟩,
     ⟨(blockIndex 16), (blockIndex 65), mark16, mark65, template144, [
       (EN.Certificate.SharedKeys.v16400, maskMove165), (EN.Certificate.SharedKeys.v18021,
       maskMove827)]⟩,
     ⟨(blockIndex 16), (blockIndex 66), mark16, mark66, template144, [
       (EN.Certificate.SharedKeys.v16408, maskMove165), (EN.Certificate.SharedKeys.v18034,
       maskMove827)]⟩,
     ⟨(blockIndex 16), (blockIndex 67), mark16, mark67, template144, [
       (EN.Certificate.SharedKeys.v16410, maskMove165), (EN.Certificate.SharedKeys.v18035,
       maskMove827)]⟩,
     ⟨(blockIndex 16), (blockIndex 68), mark16, mark68, template144, [
       (EN.Certificate.SharedKeys.v16409, maskMove165), (EN.Certificate.SharedKeys.v18028,
       maskMove827)]⟩,
     ⟨(blockIndex 16), (blockIndex 69), mark16, mark69, template144, [
       (EN.Certificate.SharedKeys.v16405, maskMove165), (EN.Certificate.SharedKeys.v18037,
       maskMove827)]⟩,
     ⟨(blockIndex 16), (blockIndex 70), mark16, mark70, template144, [
       (EN.Certificate.SharedKeys.v16411, maskMove165), (EN.Certificate.SharedKeys.v18039,
       maskMove827)]⟩,
     ⟨(blockIndex 16), (blockIndex 71), mark16, mark71, template145, [
       (EN.Certificate.SharedKeys.v16263, maskMove175), (EN.Certificate.SharedKeys.v18023,
       maskMove833)]⟩,
     ⟨(blockIndex 16), (blockIndex 72), mark16, mark72, template145, [
       (EN.Certificate.SharedKeys.v16276, maskMove175), (EN.Certificate.SharedKeys.v18045,
       maskMove833)]⟩,
     ⟨(blockIndex 16), (blockIndex 73), mark16, mark73, template145, [
       (EN.Certificate.SharedKeys.v16277, maskMove175), (EN.Certificate.SharedKeys.v18046,
       maskMove833)]⟩,
     ⟨(blockIndex 16), (blockIndex 74), mark16, mark74, template145, [
       (EN.Certificate.SharedKeys.v16273, maskMove175), (EN.Certificate.SharedKeys.v18041,
       maskMove833)]⟩,
     ⟨(blockIndex 16), (blockIndex 75), mark16, mark75, template145, [
       (EN.Certificate.SharedKeys.v16268, maskMove175), (EN.Certificate.SharedKeys.v18030,
       maskMove833)]⟩,
     ⟨(blockIndex 16), (blockIndex 76), mark16, mark76, template145, [
       (EN.Certificate.SharedKeys.v16278, maskMove175), (EN.Certificate.SharedKeys.v18047,
       maskMove833)]⟩,
     ⟨(blockIndex 16), (blockIndex 77), mark16, mark77, template146, [
       (EN.Certificate.SharedKeys.v16441, maskMove179), (EN.Certificate.SharedKeys.v18408,
       maskMove835)]⟩,
     ⟨(blockIndex 16), (blockIndex 78), mark16, mark78, template146, [
       (EN.Certificate.SharedKeys.v16460, maskMove179), (EN.Certificate.SharedKeys.v18419,
       maskMove835)]⟩,
     ⟨(blockIndex 16), (blockIndex 79), mark16, mark79, template146, [
       (EN.Certificate.SharedKeys.v16461, maskMove179), (EN.Certificate.SharedKeys.v18420,
       maskMove835)]⟩,
     ⟨(blockIndex 16), (blockIndex 80), mark16, mark80, template146, [
       (EN.Certificate.SharedKeys.v16457, maskMove179), (EN.Certificate.SharedKeys.v18412,
       maskMove835)]⟩,
     ⟨(blockIndex 16), (blockIndex 81), mark16, mark81, template146, [
       (EN.Certificate.SharedKeys.v16453, maskMove179), (EN.Certificate.SharedKeys.v18422,
       maskMove835)]⟩,
     ⟨(blockIndex 16), (blockIndex 82), mark16, mark82, template146, [
       (EN.Certificate.SharedKeys.v16447, maskMove179), (EN.Certificate.SharedKeys.v18415,
       maskMove836)]⟩,
     ⟨(blockIndex 16), (blockIndex 83), mark16, mark83, template146, [
       (EN.Certificate.SharedKeys.v16462, maskMove179), (EN.Certificate.SharedKeys.v18424,
       maskMove835)]⟩,
     ⟨(blockIndex 16), (blockIndex 84), mark16, mark84, template147, [
       (EN.Certificate.SharedKeys.v17976, maskMove220), (EN.Certificate.SharedKeys.v18963,
       maskMove864)]⟩,
     ⟨(blockIndex 16), (blockIndex 85), mark16, mark85, template147, [
       (EN.Certificate.SharedKeys.v17979, maskMove220), (EN.Certificate.SharedKeys.v18968,
       maskMove864)]⟩,
     ⟨(blockIndex 16), (blockIndex 86), mark16, mark86, template147, [
       (EN.Certificate.SharedKeys.v17980, maskMove220), (EN.Certificate.SharedKeys.v18969,
       maskMove864)]⟩,
     ⟨(blockIndex 16), (blockIndex 87), mark16, mark87, template147, [
       (EN.Certificate.SharedKeys.v17981, maskMove220), (EN.Certificate.SharedKeys.v18972,
       maskMove864)]⟩,
     ⟨(blockIndex 16), (blockIndex 88), mark16, mark88, template147, [
       (EN.Certificate.SharedKeys.v17983, maskMove220), (EN.Certificate.SharedKeys.v18970,
       maskMove864)]⟩,
     ⟨(blockIndex 16), (blockIndex 89), mark16, mark89, template147, [
       (EN.Certificate.SharedKeys.v17984, maskMove220), (EN.Certificate.SharedKeys.v18971,
       maskMove864)]⟩,
     ⟨(blockIndex 16), (blockIndex 90), mark16, mark90, template148, [
       (EN.Certificate.SharedKeys.v18021, maskMove223), (EN.Certificate.SharedKeys.v18994,
       maskMove867)]⟩,
     ⟨(blockIndex 16), (blockIndex 91), mark16, mark91, template148, [
       (EN.Certificate.SharedKeys.v18034, maskMove223), (EN.Certificate.SharedKeys.v18999,
       maskMove867)]⟩] (by checked_rfl)

end Representatives2176

namespace Representatives2208


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 92), mark16, mark92, template148, [
      (EN.Certificate.SharedKeys.v18035, maskMove223), (EN.Certificate.SharedKeys.v19000,
      maskMove867)]⟩,
     ⟨(blockIndex 16), (blockIndex 93), mark16, mark93, template148, [
       (EN.Certificate.SharedKeys.v18028, maskMove223), (EN.Certificate.SharedKeys.v18988,
       maskMove867)]⟩,
     ⟨(blockIndex 16), (blockIndex 94), mark16, mark94, template148, [
       (EN.Certificate.SharedKeys.v18036, maskMove223), (EN.Certificate.SharedKeys.v19003,
       maskMove867)]⟩,
     ⟨(blockIndex 16), (blockIndex 95), mark16, mark95, template148, [
       (EN.Certificate.SharedKeys.v18038, maskMove223), (EN.Certificate.SharedKeys.v19001,
       maskMove867)]⟩,
     ⟨(blockIndex 16), (blockIndex 96), mark16, mark96, template148, [
       (EN.Certificate.SharedKeys.v18039, maskMove223), (EN.Certificate.SharedKeys.v19002,
       maskMove867)]⟩,
     ⟨(blockIndex 16), (blockIndex 97), mark16, mark97, template149, [
       (EN.Certificate.SharedKeys.v18023, maskMove230), (EN.Certificate.SharedKeys.v19436,
       maskMove874)]⟩,
     ⟨(blockIndex 16), (blockIndex 98), mark16, mark98, template149, [
       (EN.Certificate.SharedKeys.v18045, maskMove230), (EN.Certificate.SharedKeys.v19442,
       maskMove874)]⟩,
     ⟨(blockIndex 16), (blockIndex 99), mark16, mark99, template149, [
       (EN.Certificate.SharedKeys.v18046, maskMove230), (EN.Certificate.SharedKeys.v19443,
       maskMove874)]⟩,
     ⟨(blockIndex 16), (blockIndex 100), mark16, mark100, template149, [
       (EN.Certificate.SharedKeys.v18036, maskMove230), (EN.Certificate.SharedKeys.v19447,
       maskMove874)]⟩,
     ⟨(blockIndex 16), (blockIndex 101), mark16, mark101, template149, [
       (EN.Certificate.SharedKeys.v18030, maskMove230), (EN.Certificate.SharedKeys.v19444,
       maskMove874)]⟩,
     ⟨(blockIndex 16), (blockIndex 102), mark16, mark102, template149, [
       (EN.Certificate.SharedKeys.v18048, maskMove230), (EN.Certificate.SharedKeys.v19445,
       maskMove874)]⟩,
     ⟨(blockIndex 16), (blockIndex 103), mark16, mark103, template149, [
       (EN.Certificate.SharedKeys.v18047, maskMove230), (EN.Certificate.SharedKeys.v19446,
       maskMove874)]⟩,
     ⟨(blockIndex 16), (blockIndex 104), mark16, mark104, template150, [
       (EN.Certificate.SharedKeys.v18408, maskMove232), (EN.Certificate.SharedKeys.v19475,
       maskMove877)]⟩,
     ⟨(blockIndex 16), (blockIndex 105), mark16, mark105, template150, [
       (EN.Certificate.SharedKeys.v18419, maskMove232), (EN.Certificate.SharedKeys.v19481,
       maskMove877)]⟩,
     ⟨(blockIndex 16), (blockIndex 106), mark16, mark106, template150, [
       (EN.Certificate.SharedKeys.v18420, maskMove232), (EN.Certificate.SharedKeys.v19482,
       maskMove877)]⟩,
     ⟨(blockIndex 16), (blockIndex 107), mark16, mark107, template150, [
       (EN.Certificate.SharedKeys.v18412, maskMove232), (EN.Certificate.SharedKeys.v19468,
       maskMove877)]⟩,
     ⟨(blockIndex 16), (blockIndex 108), mark16, mark108, template150, [
       (EN.Certificate.SharedKeys.v18421, maskMove232), (EN.Certificate.SharedKeys.v19486,
       maskMove877)]⟩,
     ⟨(blockIndex 16), (blockIndex 109), mark16, mark109, template150, [
       (EN.Certificate.SharedKeys.v18415, maskMove233), (EN.Certificate.SharedKeys.v19483,
       maskMove877)]⟩,
     ⟨(blockIndex 16), (blockIndex 110), mark16, mark110, template150, [
       (EN.Certificate.SharedKeys.v18423, maskMove232), (EN.Certificate.SharedKeys.v19484,
       maskMove877)]⟩,
     ⟨(blockIndex 16), (blockIndex 111), mark16, mark111, template150, [
       (EN.Certificate.SharedKeys.v18424, maskMove232), (EN.Certificate.SharedKeys.v19485,
       maskMove877)]⟩,
     ⟨(blockIndex 16), (blockIndex 112), mark16, mark112, template168, [
       (EN.Certificate.SharedKeys.v03877, maskMove8)]⟩,
     ⟨(blockIndex 16), (blockIndex 113), mark16, mark113, template169, [
       (EN.Certificate.SharedKeys.v16217, maskMove316), (EN.Certificate.SharedKeys.v17977,
       maskMove968)]⟩,
     ⟨(blockIndex 16), (blockIndex 114), mark16, mark114, template168, [
       (EN.Certificate.SharedKeys.v03883, maskMove8)]⟩,
     ⟨(blockIndex 16), (blockIndex 115), mark16, mark115, template169, [
       (EN.Certificate.SharedKeys.v16227, maskMove316), (EN.Certificate.SharedKeys.v17985,
       maskMove968)]⟩,
     ⟨(blockIndex 16), (blockIndex 116), mark16, mark116, template168, [
       (EN.Certificate.SharedKeys.v03889, maskMove8)]⟩,
     ⟨(blockIndex 16), (blockIndex 117), mark16, mark117, template169, [
       (EN.Certificate.SharedKeys.v16225, maskMove316), (EN.Certificate.SharedKeys.v17980,
       maskMove968)]⟩,
     ⟨(blockIndex 16), (blockIndex 118), mark16, mark118, template168, [
       (EN.Certificate.SharedKeys.v03894, maskMove8)]⟩,
     ⟨(blockIndex 16), (blockIndex 119), mark16, mark119, template169, [
       (EN.Certificate.SharedKeys.v16222, maskMove316), (EN.Certificate.SharedKeys.v17986,
       maskMove968)]⟩,
     ⟨(blockIndex 16), (blockIndex 120), mark16, mark120, template169, [
       (EN.Certificate.SharedKeys.v16228, maskMove316), (EN.Certificate.SharedKeys.v17988,
       maskMove968)]⟩,
     ⟨(blockIndex 16), (blockIndex 121), mark16, mark121, template170, [
       (EN.Certificate.SharedKeys.v16401, maskMove318), (EN.Certificate.SharedKeys.v18022,
       maskMove970)]⟩,
     ⟨(blockIndex 16), (blockIndex 122), mark16, mark122, template170, [
       (EN.Certificate.SharedKeys.v16412, maskMove318), (EN.Certificate.SharedKeys.v18040,
       maskMove970)]⟩,
     ⟨(blockIndex 16), (blockIndex 123), mark16, mark123, template170, [
       (EN.Certificate.SharedKeys.v16410, maskMove318), (EN.Certificate.SharedKeys.v18035,
       maskMove970)]⟩] (by checked_rfl)

end Representatives2208

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives2240


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 124), mark16, mark124, template170, [
      (EN.Certificate.SharedKeys.v16410, maskMove319), (EN.Certificate.SharedKeys.v18029,
      maskMove970)]⟩,
     ⟨(blockIndex 16), (blockIndex 125), mark16, mark125, template170, [
       (EN.Certificate.SharedKeys.v16406, maskMove318), (EN.Certificate.SharedKeys.v18042,
       maskMove970)]⟩,
     ⟨(blockIndex 16), (blockIndex 126), mark16, mark126, template170, [
       (EN.Certificate.SharedKeys.v16413, maskMove318), (EN.Certificate.SharedKeys.v18044,
       maskMove970)]⟩,
     ⟨(blockIndex 16), (blockIndex 127), mark16, mark127, template171, [
       (EN.Certificate.SharedKeys.v16264, maskMove324), (EN.Certificate.SharedKeys.v18024,
       maskMove974)]⟩,
     ⟨(blockIndex 16), (blockIndex 128), mark16, mark128, template171, [
       (EN.Certificate.SharedKeys.v16279, maskMove324), (EN.Certificate.SharedKeys.v18049,
       maskMove974)]⟩,
     ⟨(blockIndex 16), (blockIndex 129), mark16, mark129, template171, [
       (EN.Certificate.SharedKeys.v16277, maskMove324), (EN.Certificate.SharedKeys.v18046,
       maskMove974)]⟩,
     ⟨(blockIndex 16), (blockIndex 130), mark16, mark130, template171, [
       (EN.Certificate.SharedKeys.v16274, maskMove324), (EN.Certificate.SharedKeys.v18042,
       maskMove974)]⟩,
     ⟨(blockIndex 16), (blockIndex 131), mark16, mark131, template171, [
       (EN.Certificate.SharedKeys.v16269, maskMove324), (EN.Certificate.SharedKeys.v18031,
       maskMove974)]⟩,
     ⟨(blockIndex 16), (blockIndex 132), mark16, mark132, template171, [
       (EN.Certificate.SharedKeys.v16280, maskMove324), (EN.Certificate.SharedKeys.v18050,
       maskMove974)]⟩,
     ⟨(blockIndex 16), (blockIndex 133), mark16, mark133, template172, [
       (EN.Certificate.SharedKeys.v16442, maskMove327), (EN.Certificate.SharedKeys.v18409,
       maskMove976)]⟩,
     ⟨(blockIndex 16), (blockIndex 134), mark16, mark134, template172, [
       (EN.Certificate.SharedKeys.v16463, maskMove327), (EN.Certificate.SharedKeys.v18425,
       maskMove976)]⟩,
     ⟨(blockIndex 16), (blockIndex 135), mark16, mark135, template172, [
       (EN.Certificate.SharedKeys.v16461, maskMove327), (EN.Certificate.SharedKeys.v18420,
       maskMove976)]⟩,
     ⟨(blockIndex 16), (blockIndex 136), mark16, mark136, template172, [
       (EN.Certificate.SharedKeys.v16458, maskMove327), (EN.Certificate.SharedKeys.v18413,
       maskMove976)]⟩,
     ⟨(blockIndex 16), (blockIndex 137), mark16, mark137, template172, [
       (EN.Certificate.SharedKeys.v16454, maskMove327), (EN.Certificate.SharedKeys.v18426,
       maskMove976)]⟩,
     ⟨(blockIndex 16), (blockIndex 138), mark16, mark138, template172, [
       (EN.Certificate.SharedKeys.v16448, maskMove327), (EN.Certificate.SharedKeys.v18416,
       maskMove977)]⟩,
     ⟨(blockIndex 16), (blockIndex 139), mark16, mark139, template172, [
       (EN.Certificate.SharedKeys.v16464, maskMove327), (EN.Certificate.SharedKeys.v18428,
       maskMove976)]⟩,
     ⟨(blockIndex 16), (blockIndex 140), mark16, mark140, template173, [
       (EN.Certificate.SharedKeys.v17977, maskMove353), (EN.Certificate.SharedKeys.v18964,
       maskMove999)]⟩,
     ⟨(blockIndex 16), (blockIndex 141), mark16, mark141, template173, [
       (EN.Certificate.SharedKeys.v17985, maskMove353), (EN.Certificate.SharedKeys.v18973,
       maskMove999)]⟩,
     ⟨(blockIndex 16), (blockIndex 142), mark16, mark142, template173, [
       (EN.Certificate.SharedKeys.v17980, maskMove353), (EN.Certificate.SharedKeys.v18969,
       maskMove999)]⟩,
     ⟨(blockIndex 16), (blockIndex 143), mark16, mark143, template173, [
       (EN.Certificate.SharedKeys.v17982, maskMove354), (EN.Certificate.SharedKeys.v18976,
       maskMove999)]⟩,
     ⟨(blockIndex 16), (blockIndex 144), mark16, mark144, template173, [
       (EN.Certificate.SharedKeys.v17987, maskMove353), (EN.Certificate.SharedKeys.v18974,
       maskMove999)]⟩,
     ⟨(blockIndex 16), (blockIndex 145), mark16, mark145, template173, [
       (EN.Certificate.SharedKeys.v17988, maskMove353), (EN.Certificate.SharedKeys.v18975,
       maskMove999)]⟩,
     ⟨(blockIndex 16), (blockIndex 146), mark16, mark146, template174, [
       (EN.Certificate.SharedKeys.v18022, maskMove356), (EN.Certificate.SharedKeys.v18995,
       maskMove1001)]⟩,
     ⟨(blockIndex 16), (blockIndex 147), mark16, mark147, template174, [
       (EN.Certificate.SharedKeys.v18040, maskMove356), (EN.Certificate.SharedKeys.v19004,
       maskMove1001)]⟩,
     ⟨(blockIndex 16), (blockIndex 148), mark16, mark148, template174, [
       (EN.Certificate.SharedKeys.v18035, maskMove356), (EN.Certificate.SharedKeys.v19000,
       maskMove1001)]⟩,
     ⟨(blockIndex 16), (blockIndex 149), mark16, mark149, template174, [
       (EN.Certificate.SharedKeys.v18029, maskMove356), (EN.Certificate.SharedKeys.v18989,
       maskMove1001)]⟩,
     ⟨(blockIndex 16), (blockIndex 150), mark16, mark150, template174, [
       (EN.Certificate.SharedKeys.v18041, maskMove356), (EN.Certificate.SharedKeys.v19007,
       maskMove1001)]⟩,
     ⟨(blockIndex 16), (blockIndex 151), mark16, mark151, template174, [
       (EN.Certificate.SharedKeys.v18043, maskMove356), (EN.Certificate.SharedKeys.v19005,
       maskMove1001)]⟩,
     ⟨(blockIndex 16), (blockIndex 152), mark16, mark152, template174, [
       (EN.Certificate.SharedKeys.v18044, maskMove356), (EN.Certificate.SharedKeys.v19006,
       maskMove1001)]⟩,
     ⟨(blockIndex 16), (blockIndex 153), mark16, mark153, template175, [
       (EN.Certificate.SharedKeys.v18024, maskMove361), (EN.Certificate.SharedKeys.v19437,
       maskMove1005)]⟩,
     ⟨(blockIndex 16), (blockIndex 154), mark16, mark154, template175, [
       (EN.Certificate.SharedKeys.v18049, maskMove361), (EN.Certificate.SharedKeys.v19448,
       maskMove1005)]⟩,
     ⟨(blockIndex 16), (blockIndex 155), mark16, mark155, template175, [
       (EN.Certificate.SharedKeys.v18046, maskMove361), (EN.Certificate.SharedKeys.v19443,
       maskMove1005)]⟩] (by checked_rfl)

end Representatives2240

namespace Representatives2272


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 156), mark16, mark156, template175, [
      (EN.Certificate.SharedKeys.v18037, maskMove361), (EN.Certificate.SharedKeys.v19452,
      maskMove1005)]⟩,
     ⟨(blockIndex 16), (blockIndex 157), mark16, mark157, template175, [
       (EN.Certificate.SharedKeys.v18031, maskMove361), (EN.Certificate.SharedKeys.v19449,
       maskMove1005)]⟩,
     ⟨(blockIndex 16), (blockIndex 158), mark16, mark158, template175, [
       (EN.Certificate.SharedKeys.v18051, maskMove361), (EN.Certificate.SharedKeys.v19450,
       maskMove1005)]⟩,
     ⟨(blockIndex 16), (blockIndex 159), mark16, mark159, template175, [
       (EN.Certificate.SharedKeys.v18050, maskMove361), (EN.Certificate.SharedKeys.v19451,
       maskMove1005)]⟩,
     ⟨(blockIndex 16), (blockIndex 160), mark16, mark160, template176, [
       (EN.Certificate.SharedKeys.v18409, maskMove363), (EN.Certificate.SharedKeys.v19476,
       maskMove1007)]⟩,
     ⟨(blockIndex 16), (blockIndex 161), mark16, mark161, template176, [
       (EN.Certificate.SharedKeys.v18425, maskMove363), (EN.Certificate.SharedKeys.v19487,
       maskMove1007)]⟩,
     ⟨(blockIndex 16), (blockIndex 162), mark16, mark162, template176, [
       (EN.Certificate.SharedKeys.v18420, maskMove363), (EN.Certificate.SharedKeys.v19482,
       maskMove1007)]⟩,
     ⟨(blockIndex 16), (blockIndex 163), mark16, mark163, template176, [
       (EN.Certificate.SharedKeys.v18413, maskMove363), (EN.Certificate.SharedKeys.v19469,
       maskMove1007)]⟩,
     ⟨(blockIndex 16), (blockIndex 164), mark16, mark164, template176, [
       (EN.Certificate.SharedKeys.v18422, maskMove364), (EN.Certificate.SharedKeys.v19491,
       maskMove1007)]⟩,
     ⟨(blockIndex 16), (blockIndex 165), mark16, mark165, template176, [
       (EN.Certificate.SharedKeys.v18416, maskMove364), (EN.Certificate.SharedKeys.v19488,
       maskMove1007)]⟩,
     ⟨(blockIndex 16), (blockIndex 166), mark16, mark166, template176, [
       (EN.Certificate.SharedKeys.v18427, maskMove363), (EN.Certificate.SharedKeys.v19489,
       maskMove1007)]⟩,
     ⟨(blockIndex 16), (blockIndex 167), mark16, mark167, template176, [
       (EN.Certificate.SharedKeys.v18428, maskMove363), (EN.Certificate.SharedKeys.v19490,
       maskMove1007)]⟩,
     ⟨(blockIndex 16), (blockIndex 168), mark16, mark168, template151, [
       (EN.Certificate.SharedKeys.v17655, maskMove455), (EN.Certificate.SharedKeys.v18967,
       maskMove1095)]⟩,
     ⟨(blockIndex 16), (blockIndex 169), mark16, mark169, template151, [
       (EN.Certificate.SharedKeys.v17661, maskMove455), (EN.Certificate.SharedKeys.v18984,
       maskMove1095)]⟩,
     ⟨(blockIndex 16), (blockIndex 170), mark16, mark170, template151, [
       (EN.Certificate.SharedKeys.v17662, maskMove455), (EN.Certificate.SharedKeys.v18985,
       maskMove1095)]⟩,
     ⟨(blockIndex 16), (blockIndex 171), mark16, mark171, template151, [
       (EN.Certificate.SharedKeys.v17659, maskMove455), (EN.Certificate.SharedKeys.v18976,
       maskMove1095)]⟩,
     ⟨(blockIndex 16), (blockIndex 172), mark16, mark172, template151, [
       (EN.Certificate.SharedKeys.v17663, maskMove455), (EN.Certificate.SharedKeys.v18980,
       maskMove1095)]⟩,
     ⟨(blockIndex 16), (blockIndex 173), mark16, mark173, template151, [
       (EN.Certificate.SharedKeys.v17664, maskMove455), (EN.Certificate.SharedKeys.v18981,
       maskMove1096)]⟩,
     ⟨(blockIndex 16), (blockIndex 174), mark16, mark174, template152, [
       (EN.Certificate.SharedKeys.v17735, maskMove458), (EN.Certificate.SharedKeys.v19441,
       maskMove1098)]⟩,
     ⟨(blockIndex 16), (blockIndex 175), mark16, mark175, template152, [
       (EN.Certificate.SharedKeys.v17745, maskMove458), (EN.Certificate.SharedKeys.v19464,
       maskMove1098)]⟩,
     ⟨(blockIndex 16), (blockIndex 176), mark16, mark176, template152, [
       (EN.Certificate.SharedKeys.v17746, maskMove458), (EN.Certificate.SharedKeys.v19465,
       maskMove1098)]⟩,
     ⟨(blockIndex 16), (blockIndex 177), mark16, mark177, template152, [
       (EN.Certificate.SharedKeys.v17743, maskMove458), (EN.Certificate.SharedKeys.v19456,
       maskMove1098)]⟩,
     ⟨(blockIndex 16), (blockIndex 178), mark16, mark178, template152, [
       (EN.Certificate.SharedKeys.v17740, maskMove458), (EN.Certificate.SharedKeys.v19452,
       maskMove1098)]⟩,
     ⟨(blockIndex 16), (blockIndex 179), mark16, mark179, template152, [
       (EN.Certificate.SharedKeys.v17747, maskMove458), (EN.Certificate.SharedKeys.v19460,
       maskMove1098)]⟩,
     ⟨(blockIndex 16), (blockIndex 180), mark16, mark180, template152, [
       (EN.Certificate.SharedKeys.v17748, maskMove458), (EN.Certificate.SharedKeys.v19461,
       maskMove1099)]⟩,
     ⟨(blockIndex 16), (blockIndex 181), mark16, mark181, template153, [
       (EN.Certificate.SharedKeys.v17670, maskMove463), (EN.Certificate.SharedKeys.v18998,
       maskMove1111)]⟩,
     ⟨(blockIndex 16), (blockIndex 182), mark16, mark182, template153, [
       (EN.Certificate.SharedKeys.v17675, maskMove463), (EN.Certificate.SharedKeys.v19015,
       maskMove1111)]⟩,
     ⟨(blockIndex 16), (blockIndex 183), mark16, mark183, template153, [
       (EN.Certificate.SharedKeys.v17676, maskMove463), (EN.Certificate.SharedKeys.v19016,
       maskMove1111)]⟩,
     ⟨(blockIndex 16), (blockIndex 184), mark16, mark184, template153, [
       (EN.Certificate.SharedKeys.v17674, maskMove463), (EN.Certificate.SharedKeys.v19007,
       maskMove1111)]⟩,
     ⟨(blockIndex 16), (blockIndex 185), mark16, mark185, template153, [
       (EN.Certificate.SharedKeys.v17671, maskMove465), (EN.Certificate.SharedKeys.v18992,
       maskMove1111)]⟩,
     ⟨(blockIndex 16), (blockIndex 186), mark16, mark186, template153, [
       (EN.Certificate.SharedKeys.v17677, maskMove463), (EN.Certificate.SharedKeys.v19011,
       maskMove1111)]⟩,
     ⟨(blockIndex 16), (blockIndex 187), mark16, mark187, template153, [
       (EN.Certificate.SharedKeys.v17678, maskMove463), (EN.Certificate.SharedKeys.v19012,
       maskMove1112)]⟩] (by checked_rfl)

end Representatives2272

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives2304


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 188), mark16, mark188, template154, [
      (EN.Certificate.SharedKeys.v17755, maskMove468), (EN.Certificate.SharedKeys.v19480,
      maskMove1115)]⟩,
     ⟨(blockIndex 16), (blockIndex 189), mark16, mark189, template154, [
       (EN.Certificate.SharedKeys.v17763, maskMove468), (EN.Certificate.SharedKeys.v19503,
       maskMove1115)]⟩,
     ⟨(blockIndex 16), (blockIndex 190), mark16, mark190, template154, [
       (EN.Certificate.SharedKeys.v17764, maskMove468), (EN.Certificate.SharedKeys.v19504,
       maskMove1115)]⟩,
     ⟨(blockIndex 16), (blockIndex 191), mark16, mark191, template154, [
       (EN.Certificate.SharedKeys.v17762, maskMove468), (EN.Certificate.SharedKeys.v19495,
       maskMove1115)]⟩,
     ⟨(blockIndex 16), (blockIndex 192), mark16, mark192, template154, [
       (EN.Certificate.SharedKeys.v17760, maskMove468), (EN.Certificate.SharedKeys.v19491,
       maskMove1115)]⟩,
     ⟨(blockIndex 16), (blockIndex 193), mark16, mark193, template154, [
       (EN.Certificate.SharedKeys.v17756, maskMove470), (EN.Certificate.SharedKeys.v19473,
       maskMove1115)]⟩,
     ⟨(blockIndex 16), (blockIndex 194), mark16, mark194, template154, [
       (EN.Certificate.SharedKeys.v17765, maskMove468), (EN.Certificate.SharedKeys.v19499,
       maskMove1115)]⟩,
     ⟨(blockIndex 16), (blockIndex 195), mark16, mark195, template154, [
       (EN.Certificate.SharedKeys.v17766, maskMove468), (EN.Certificate.SharedKeys.v19500,
       maskMove1116)]⟩,
     ⟨(blockIndex 16), (blockIndex 196), mark16, mark196, template155, [
       (EN.Certificate.SharedKeys.v18967, maskMove507), (EN.Certificate.SharedKeys.v19948,
       maskMove1165)]⟩,
     ⟨(blockIndex 16), (blockIndex 197), mark16, mark197, template155, [
       (EN.Certificate.SharedKeys.v18984, maskMove507), (EN.Certificate.SharedKeys.v19949,
       maskMove1165)]⟩,
     ⟨(blockIndex 16), (blockIndex 198), mark16, mark198, template155, [
       (EN.Certificate.SharedKeys.v18985, maskMove507), (EN.Certificate.SharedKeys.v19950,
       maskMove1165)]⟩,
     ⟨(blockIndex 16), (blockIndex 199), mark16, mark199, template155, [
       (EN.Certificate.SharedKeys.v18972, maskMove507), (EN.Certificate.SharedKeys.v19951,
       maskMove1165)]⟩,
     ⟨(blockIndex 16), (blockIndex 200), mark16, mark200, template155, [
       (EN.Certificate.SharedKeys.v18983, maskMove507), (EN.Certificate.SharedKeys.v19944,
       maskMove1165)]⟩,
     ⟨(blockIndex 16), (blockIndex 201), mark16, mark201, template155, [
       (EN.Certificate.SharedKeys.v18980, maskMove507), (EN.Certificate.SharedKeys.v19945,
       maskMove1167)]⟩,
     ⟨(blockIndex 16), (blockIndex 202), mark16, mark202, template155, [
       (EN.Certificate.SharedKeys.v18981, maskMove508), (EN.Certificate.SharedKeys.v19946,
       maskMove1168)]⟩,
     ⟨(blockIndex 16), (blockIndex 203), mark16, mark203, template156, [
       (EN.Certificate.SharedKeys.v19441, maskMove510), (EN.Certificate.SharedKeys.v19972,
       maskMove1173)]⟩,
     ⟨(blockIndex 16), (blockIndex 204), mark16, mark204, template156, [
       (EN.Certificate.SharedKeys.v19464, maskMove510), (EN.Certificate.SharedKeys.v19974,
       maskMove1173)]⟩,
     ⟨(blockIndex 16), (blockIndex 205), mark16, mark205, template156, [
       (EN.Certificate.SharedKeys.v19465, maskMove510), (EN.Certificate.SharedKeys.v19975,
       maskMove1173)]⟩,
     ⟨(blockIndex 16), (blockIndex 206), mark16, mark206, template156, [
       (EN.Certificate.SharedKeys.v19456, maskMove510), (EN.Certificate.SharedKeys.v19956,
       maskMove1173)]⟩,
     ⟨(blockIndex 16), (blockIndex 207), mark16, mark207, template156, [
       (EN.Certificate.SharedKeys.v19447, maskMove510), (EN.Certificate.SharedKeys.v19976,
       maskMove1173)]⟩,
     ⟨(blockIndex 16), (blockIndex 208), mark16, mark208, template156, [
       (EN.Certificate.SharedKeys.v19463, maskMove510), (EN.Certificate.SharedKeys.v19962,
       maskMove1173)]⟩,
     ⟨(blockIndex 16), (blockIndex 209), mark16, mark209, template156, [
       (EN.Certificate.SharedKeys.v19460, maskMove510), (EN.Certificate.SharedKeys.v19968,
       maskMove1173)]⟩,
     ⟨(blockIndex 16), (blockIndex 210), mark16, mark210, template156, [
       (EN.Certificate.SharedKeys.v19461, maskMove511), (EN.Certificate.SharedKeys.v19969,
       maskMove1174)]⟩,
     ⟨(blockIndex 16), (blockIndex 211), mark16, mark211, template157, [
       (EN.Certificate.SharedKeys.v18998, maskMove515), (EN.Certificate.SharedKeys.v19973,
       maskMove1186)]⟩,
     ⟨(blockIndex 16), (blockIndex 212), mark16, mark212, template157, [
       (EN.Certificate.SharedKeys.v19015, maskMove515), (EN.Certificate.SharedKeys.v19977,
       maskMove1186)]⟩,
     ⟨(blockIndex 16), (blockIndex 213), mark16, mark213, template157, [
       (EN.Certificate.SharedKeys.v19016, maskMove515), (EN.Certificate.SharedKeys.v19978,
       maskMove1186)]⟩,
     ⟨(blockIndex 16), (blockIndex 214), mark16, mark214, template157, [
       (EN.Certificate.SharedKeys.v19003, maskMove515), (EN.Certificate.SharedKeys.v19976,
       maskMove1186)]⟩,
     ⟨(blockIndex 16), (blockIndex 215), mark16, mark215, template157, [
       (EN.Certificate.SharedKeys.v18992, maskMove515), (EN.Certificate.SharedKeys.v19957,
       maskMove1186)]⟩,
     ⟨(blockIndex 16), (blockIndex 216), mark16, mark216, template157, [
       (EN.Certificate.SharedKeys.v19014, maskMove515), (EN.Certificate.SharedKeys.v19970,
       maskMove1186)]⟩,
     ⟨(blockIndex 16), (blockIndex 217), mark16, mark217, template157, [
       (EN.Certificate.SharedKeys.v19011, maskMove515), (EN.Certificate.SharedKeys.v19963,
       maskMove1186)]⟩,
     ⟨(blockIndex 16), (blockIndex 218), mark16, mark218, template157, [
       (EN.Certificate.SharedKeys.v19012, maskMove516), (EN.Certificate.SharedKeys.v19964,
       maskMove1187)]⟩,
     ⟨(blockIndex 16), (blockIndex 219), mark16, mark219, template158, [
       (EN.Certificate.SharedKeys.v19480, maskMove519), (EN.Certificate.SharedKeys.v19994,
       maskMove1191)]⟩] (by checked_rfl)

end Representatives2304

namespace Representatives2336


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 220), mark16, mark220, template158, [
      (EN.Certificate.SharedKeys.v19503, maskMove519), (EN.Certificate.SharedKeys.v19995,
      maskMove1191)]⟩,
     ⟨(blockIndex 16), (blockIndex 221), mark16, mark221, template158, [
       (EN.Certificate.SharedKeys.v19504, maskMove519), (EN.Certificate.SharedKeys.v19996,
       maskMove1191)]⟩,
     ⟨(blockIndex 16), (blockIndex 222), mark16, mark222, template158, [
       (EN.Certificate.SharedKeys.v19495, maskMove519), (EN.Certificate.SharedKeys.v19984,
       maskMove1191)]⟩,
     ⟨(blockIndex 16), (blockIndex 223), mark16, mark223, template158, [
       (EN.Certificate.SharedKeys.v19486, maskMove519), (EN.Certificate.SharedKeys.v19997,
       maskMove1191)]⟩,
     ⟨(blockIndex 16), (blockIndex 224), mark16, mark224, template158, [
       (EN.Certificate.SharedKeys.v19473, maskMove519), (EN.Certificate.SharedKeys.v19985,
       maskMove1193)]⟩,
     ⟨(blockIndex 16), (blockIndex 225), mark16, mark225, template158, [
       (EN.Certificate.SharedKeys.v19502, maskMove519), (EN.Certificate.SharedKeys.v19990,
       maskMove1191)]⟩,
     ⟨(blockIndex 16), (blockIndex 226), mark16, mark226, template158, [
       (EN.Certificate.SharedKeys.v19499, maskMove519), (EN.Certificate.SharedKeys.v19991,
       maskMove1193)]⟩,
     ⟨(blockIndex 16), (blockIndex 227), mark16, mark227, template158, [
       (EN.Certificate.SharedKeys.v19500, maskMove520), (EN.Certificate.SharedKeys.v19992,
       maskMove1194)]⟩,
     ⟨(blockIndex 19), (blockIndex 19), mark19, mark19, template109, [
       (EN.Certificate.SharedKeys.v00870, maskMove0)]⟩,
     ⟨(blockIndex 19), (blockIndex 20), mark19, mark20, template110, [
       (EN.Certificate.SharedKeys.v03887, maskMove12)]⟩,
     ⟨(blockIndex 19), (blockIndex 21), mark19, mark21, template110, [
       (EN.Certificate.SharedKeys.v03892, maskMove12)]⟩,
     ⟨(blockIndex 19), (blockIndex 22), mark19, mark22, template111, [
       (EN.Certificate.SharedKeys.v03996, maskMove16)]⟩,
     ⟨(blockIndex 19), (blockIndex 23), mark19, mark23, template111, [
       (EN.Certificate.SharedKeys.v04048, maskMove16)]⟩,
     ⟨(blockIndex 19), (blockIndex 25), mark19, mark25, template111, [
       (EN.Certificate.SharedKeys.v04021, maskMove16)]⟩,
     ⟨(blockIndex 19), (blockIndex 26), mark19, mark26, template111, [
       (EN.Certificate.SharedKeys.v04066, maskMove16)]⟩,
     ⟨(blockIndex 19), (blockIndex 27), mark19, mark27, template111, [
       (EN.Certificate.SharedKeys.v04060, maskMove16)]⟩,
     ⟨(blockIndex 19), (blockIndex 28), mark19, mark28, template112, [
       (EN.Certificate.SharedKeys.v00795, maskMove0)]⟩,
     ⟨(blockIndex 19), (blockIndex 29), mark19, mark29, template113, [
       (EN.Certificate.SharedKeys.v03913, maskMove18)]⟩,
     ⟨(blockIndex 19), (blockIndex 30), mark19, mark30, template112, [
       (EN.Certificate.SharedKeys.v00852, maskMove0)]⟩,
     ⟨(blockIndex 19), (blockIndex 31), mark19, mark31, template113, [
       (EN.Certificate.SharedKeys.v03939, maskMove18)]⟩,
     ⟨(blockIndex 19), (blockIndex 34), mark19, mark34, template112, [
       (EN.Certificate.SharedKeys.v00869, maskMove0)]⟩,
     ⟨(blockIndex 19), (blockIndex 35), mark19, mark35, template113, [
       (EN.Certificate.SharedKeys.v03952, maskMove18)]⟩,
     ⟨(blockIndex 19), (blockIndex 36), mark19, mark36, template113, [
       (EN.Certificate.SharedKeys.v03958, maskMove18)]⟩,
     ⟨(blockIndex 19), (blockIndex 37), mark19, mark37, template114, [
       (EN.Certificate.SharedKeys.v04089, maskMove20)]⟩,
     ⟨(blockIndex 19), (blockIndex 38), mark19, mark38, template114, [
       (EN.Certificate.SharedKeys.v04113, maskMove20)]⟩,
     ⟨(blockIndex 19), (blockIndex 40), mark19, mark40, template114, [
       (EN.Certificate.SharedKeys.v04094, maskMove22)]⟩,
     ⟨(blockIndex 19), (blockIndex 41), mark19, mark41, template114, [
       (EN.Certificate.SharedKeys.v04119, maskMove20)]⟩,
     ⟨(blockIndex 19), (blockIndex 42), mark19, mark42, template114, [
       (EN.Certificate.SharedKeys.v04124, maskMove22)]⟩,
     ⟨(blockIndex 19), (blockIndex 43), mark19, mark43, template115, [
       (EN.Certificate.SharedKeys.v04507, maskMove24)]⟩,
     ⟨(blockIndex 19), (blockIndex 44), mark19, mark44, template115, [
       (EN.Certificate.SharedKeys.v04530, maskMove24)]⟩,
     ⟨(blockIndex 19), (blockIndex 46), mark19, mark46, template115, [
       (EN.Certificate.SharedKeys.v04542, maskMove24)]⟩,
     ⟨(blockIndex 19), (blockIndex 47), mark19, mark47, template115, [
       (EN.Certificate.SharedKeys.v04547, maskMove24)]⟩] (by checked_rfl)

end Representatives2336

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives2368


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 48), mark19, mark48, template115, [
      (EN.Certificate.SharedKeys.v04553, maskMove24)]⟩,
     ⟨(blockIndex 19), (blockIndex 49), mark19, mark49, template116, [
       (EN.Certificate.SharedKeys.v04588, maskMove28)]⟩,
     ⟨(blockIndex 19), (blockIndex 50), mark19, mark50, template116, [
       (EN.Certificate.SharedKeys.v04618, maskMove28)]⟩,
     ⟨(blockIndex 19), (blockIndex 52), mark19, mark52, template116, [
       (EN.Certificate.SharedKeys.v04593, maskMove30)]⟩,
     ⟨(blockIndex 19), (blockIndex 53), mark19, mark53, template116, [
       (EN.Certificate.SharedKeys.v04635, maskMove28)]⟩,
     ⟨(blockIndex 19), (blockIndex 54), mark19, mark54, template116, [
       (EN.Certificate.SharedKeys.v04629, maskMove28)]⟩,
     ⟨(blockIndex 19), (blockIndex 55), mark19, mark55, template116, [
       (EN.Certificate.SharedKeys.v04640, maskMove30)]⟩,
     ⟨(blockIndex 19), (blockIndex 56), mark19, mark56, template117, [
       (EN.Certificate.SharedKeys.v00794, maskMove1)]⟩,
     ⟨(blockIndex 19), (blockIndex 57), mark19, mark57, template118, [
       (EN.Certificate.SharedKeys.v04718, maskMove32)]⟩,
     ⟨(blockIndex 19), (blockIndex 58), mark19, mark58, template117, [
       (EN.Certificate.SharedKeys.v00851, maskMove0)]⟩,
     ⟨(blockIndex 19), (blockIndex 59), mark19, mark59, template118, [
       (EN.Certificate.SharedKeys.v04724, maskMove33)]⟩,
     ⟨(blockIndex 19), (blockIndex 60), mark19, mark60, template117, [
       (EN.Certificate.SharedKeys.v00850, maskMove1)]⟩,
     ⟨(blockIndex 19), (blockIndex 61), mark19, mark61, template118, [
       (EN.Certificate.SharedKeys.v04737, maskMove32)]⟩,
     ⟨(blockIndex 19), (blockIndex 62), mark19, mark62, template117, [
       (EN.Certificate.SharedKeys.v00868, maskMove1)]⟩,
     ⟨(blockIndex 19), (blockIndex 63), mark19, mark63, template118, [
       (EN.Certificate.SharedKeys.v04744, maskMove32)]⟩,
     ⟨(blockIndex 19), (blockIndex 64), mark19, mark64, template118, [
       (EN.Certificate.SharedKeys.v04749, maskMove33)]⟩,
     ⟨(blockIndex 19), (blockIndex 65), mark19, mark65, template119, [
       (EN.Certificate.SharedKeys.v04774, maskMove34)]⟩,
     ⟨(blockIndex 19), (blockIndex 66), mark19, mark66, template119, [
       (EN.Certificate.SharedKeys.v04807, maskMove34)]⟩,
     ⟨(blockIndex 19), (blockIndex 67), mark19, mark67, template119, [
       (EN.Certificate.SharedKeys.v04826, maskMove34)]⟩,
     ⟨(blockIndex 19), (blockIndex 68), mark19, mark68, template119, [
       (EN.Certificate.SharedKeys.v04807, maskMove35)]⟩,
     ⟨(blockIndex 19), (blockIndex 69), mark19, mark69, template119, [
       (EN.Certificate.SharedKeys.v04838, maskMove34)]⟩,
     ⟨(blockIndex 19), (blockIndex 70), mark19, mark70, template119, [
       (EN.Certificate.SharedKeys.v04844, maskMove34)]⟩,
     ⟨(blockIndex 19), (blockIndex 71), mark19, mark71, template120, [
       (EN.Certificate.SharedKeys.v05007, maskMove37)]⟩,
     ⟨(blockIndex 19), (blockIndex 72), mark19, mark72, template120, [
       (EN.Certificate.SharedKeys.v05035, maskMove36)]⟩,
     ⟨(blockIndex 19), (blockIndex 73), mark19, mark73, template120, [
       (EN.Certificate.SharedKeys.v05054, maskMove36)]⟩,
     ⟨(blockIndex 19), (blockIndex 74), mark19, mark74, template120, [
       (EN.Certificate.SharedKeys.v05050, maskMove37)]⟩,
     ⟨(blockIndex 19), (blockIndex 75), mark19, mark75, template120, [
       (EN.Certificate.SharedKeys.v05025, maskMove37)]⟩,
     ⟨(blockIndex 19), (blockIndex 76), mark19, mark76, template120, [
       (EN.Certificate.SharedKeys.v05061, maskMove37)]⟩,
     ⟨(blockIndex 19), (blockIndex 77), mark19, mark77, template121, [
       (EN.Certificate.SharedKeys.v05253, maskMove38)]⟩,
     ⟨(blockIndex 19), (blockIndex 78), mark19, mark78, template121, [
       (EN.Certificate.SharedKeys.v05330, maskMove38)]⟩,
     ⟨(blockIndex 19), (blockIndex 79), mark19, mark79, template121, [
       (EN.Certificate.SharedKeys.v05358, maskMove38)]⟩,
     ⟨(blockIndex 19), (blockIndex 80), mark19, mark80, template121, [
       (EN.Certificate.SharedKeys.v05295, maskMove38)]⟩] (by checked_rfl)

end Representatives2368

namespace Representatives2400


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 81), mark19, mark81, template121, [
      (EN.Certificate.SharedKeys.v05393, maskMove38)]⟩,
     ⟨(blockIndex 19), (blockIndex 82), mark19, mark82, template121, [
       (EN.Certificate.SharedKeys.v05379, maskMove38)]⟩,
     ⟨(blockIndex 19), (blockIndex 83), mark19, mark83, template121, [
       (EN.Certificate.SharedKeys.v05400, maskMove38)]⟩,
     ⟨(blockIndex 19), (blockIndex 84), mark19, mark84, template122, [
       (EN.Certificate.SharedKeys.v05445, maskMove39)]⟩,
     ⟨(blockIndex 19), (blockIndex 85), mark19, mark85, template122, [
       (EN.Certificate.SharedKeys.v05437, maskMove40)]⟩,
     ⟨(blockIndex 19), (blockIndex 86), mark19, mark86, template122, [
       (EN.Certificate.SharedKeys.v05461, maskMove40)]⟩,
     ⟨(blockIndex 19), (blockIndex 87), mark19, mark87, template122, [
       (EN.Certificate.SharedKeys.v05480, maskMove40)]⟩,
     ⟨(blockIndex 19), (blockIndex 88), mark19, mark88, template122, [
       (EN.Certificate.SharedKeys.v05473, maskMove40)]⟩,
     ⟨(blockIndex 19), (blockIndex 89), mark19, mark89, template122, [
       (EN.Certificate.SharedKeys.v05487, maskMove40)]⟩,
     ⟨(blockIndex 19), (blockIndex 90), mark19, mark90, template123, [
       (EN.Certificate.SharedKeys.v05577, maskMove41)]⟩,
     ⟨(blockIndex 19), (blockIndex 91), mark19, mark91, template123, [
       (EN.Certificate.SharedKeys.v05612, maskMove41)]⟩,
     ⟨(blockIndex 19), (blockIndex 92), mark19, mark92, template123, [
       (EN.Certificate.SharedKeys.v05640, maskMove41)]⟩,
     ⟨(blockIndex 19), (blockIndex 93), mark19, mark93, template123, [
       (EN.Certificate.SharedKeys.v05535, maskMove41)]⟩,
     ⟨(blockIndex 19), (blockIndex 94), mark19, mark94, template123, [
       (EN.Certificate.SharedKeys.v05682, maskMove41)]⟩,
     ⟨(blockIndex 19), (blockIndex 95), mark19, mark95, template123, [
       (EN.Certificate.SharedKeys.v05661, maskMove41)]⟩,
     ⟨(blockIndex 19), (blockIndex 96), mark19, mark96, template123, [
       (EN.Certificate.SharedKeys.v05675, maskMove41)]⟩,
     ⟨(blockIndex 19), (blockIndex 97), mark19, mark97, template124, [
       (EN.Certificate.SharedKeys.v06253, maskMove42)]⟩,
     ⟨(blockIndex 19), (blockIndex 98), mark19, mark98, template124, [
       (EN.Certificate.SharedKeys.v06295, maskMove42)]⟩,
     ⟨(blockIndex 19), (blockIndex 99), mark19, mark99, template124, [
       (EN.Certificate.SharedKeys.v06330, maskMove42)]⟩,
     ⟨(blockIndex 19), (blockIndex 100), mark19, mark100, template124, [
       (EN.Certificate.SharedKeys.v06400, maskMove42)]⟩,
     ⟨(blockIndex 19), (blockIndex 101), mark19, mark101, template124, [
       (EN.Certificate.SharedKeys.v06358, maskMove42)]⟩,
     ⟨(blockIndex 19), (blockIndex 102), mark19, mark102, template124, [
       (EN.Certificate.SharedKeys.v06379, maskMove42)]⟩,
     ⟨(blockIndex 19), (blockIndex 103), mark19, mark103, template124, [
       (EN.Certificate.SharedKeys.v06393, maskMove42)]⟩,
     ⟨(blockIndex 19), (blockIndex 104), mark19, mark104, template125, [
       (EN.Certificate.SharedKeys.v06505, maskMove43)]⟩,
     ⟨(blockIndex 19), (blockIndex 105), mark19, mark105, template125, [
       (EN.Certificate.SharedKeys.v06547, maskMove43)]⟩,
     ⟨(blockIndex 19), (blockIndex 106), mark19, mark106, template125, [
       (EN.Certificate.SharedKeys.v06582, maskMove43)]⟩,
     ⟨(blockIndex 19), (blockIndex 107), mark19, mark107, template125, [
       (EN.Certificate.SharedKeys.v06456, maskMove43)]⟩,
     ⟨(blockIndex 19), (blockIndex 108), mark19, mark108, template125, [
       (EN.Certificate.SharedKeys.v06652, maskMove43)]⟩,
     ⟨(blockIndex 19), (blockIndex 109), mark19, mark109, template125, [
       (EN.Certificate.SharedKeys.v06610, maskMove43)]⟩,
     ⟨(blockIndex 19), (blockIndex 110), mark19, mark110, template125, [
       (EN.Certificate.SharedKeys.v06631, maskMove43)]⟩,
     ⟨(blockIndex 19), (blockIndex 111), mark19, mark111, template125, [
       (EN.Certificate.SharedKeys.v06645, maskMove43)]⟩,
     ⟨(blockIndex 19), (blockIndex 168), mark19, mark168, template126, [
       (EN.Certificate.SharedKeys.v07034, maskMove56)]⟩] (by checked_rfl)

end Representatives2400

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives2432


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 169), mark19, mark169, template126, [
      (EN.Certificate.SharedKeys.v07068, maskMove56)]⟩,
     ⟨(blockIndex 19), (blockIndex 171), mark19, mark171, template126, [
       (EN.Certificate.SharedKeys.v07094, maskMove56)]⟩,
     ⟨(blockIndex 19), (blockIndex 172), mark19, mark172, template126, [
       (EN.Certificate.SharedKeys.v07088, maskMove56)]⟩,
     ⟨(blockIndex 19), (blockIndex 174), mark19, mark174, template127, [
       (EN.Certificate.SharedKeys.v07152, maskMove58)]⟩,
     ⟨(blockIndex 19), (blockIndex 175), mark19, mark175, template127, [
       (EN.Certificate.SharedKeys.v07186, maskMove58)]⟩,
     ⟨(blockIndex 19), (blockIndex 177), mark19, mark177, template127, [
       (EN.Certificate.SharedKeys.v07126, maskMove58)]⟩,
     ⟨(blockIndex 19), (blockIndex 178), mark19, mark178, template127, [
       (EN.Certificate.SharedKeys.v07212, maskMove58)]⟩,
     ⟨(blockIndex 19), (blockIndex 179), mark19, mark179, template127, [
       (EN.Certificate.SharedKeys.v07206, maskMove58)]⟩,
     ⟨(blockIndex 19), (blockIndex 181), mark19, mark181, template128, [
       (EN.Certificate.SharedKeys.v07435, maskMove60)]⟩,
     ⟨(blockIndex 19), (blockIndex 182), mark19, mark182, template128, [
       (EN.Certificate.SharedKeys.v07466, maskMove60)]⟩,
     ⟨(blockIndex 19), (blockIndex 184), mark19, mark184, template128, [
       (EN.Certificate.SharedKeys.v07472, maskMove60)]⟩,
     ⟨(blockIndex 19), (blockIndex 185), mark19, mark185, template128, [
       (EN.Certificate.SharedKeys.v07435, maskMove62)]⟩,
     ⟨(blockIndex 19), (blockIndex 186), mark19, mark186, template128, [
       (EN.Certificate.SharedKeys.v07466, maskMove62)]⟩,
     ⟨(blockIndex 19), (blockIndex 188), mark19, mark188, template129, [
       (EN.Certificate.SharedKeys.v07525, maskMove64)]⟩,
     ⟨(blockIndex 19), (blockIndex 189), mark19, mark189, template129, [
       (EN.Certificate.SharedKeys.v07556, maskMove64)]⟩,
     ⟨(blockIndex 19), (blockIndex 191), mark19, mark191, template129, [
       (EN.Certificate.SharedKeys.v07495, maskMove64)]⟩,
     ⟨(blockIndex 19), (blockIndex 192), mark19, mark192, template129, [
       (EN.Certificate.SharedKeys.v07562, maskMove64)]⟩,
     ⟨(blockIndex 19), (blockIndex 193), mark19, mark193, template129, [
       (EN.Certificate.SharedKeys.v07525, maskMove66)]⟩,
     ⟨(blockIndex 19), (blockIndex 194), mark19, mark194, template129, [
       (EN.Certificate.SharedKeys.v07556, maskMove66)]⟩,
     ⟨(blockIndex 19), (blockIndex 196), mark19, mark196, template130, [
       (EN.Certificate.SharedKeys.v07590, maskMove68)]⟩,
     ⟨(blockIndex 19), (blockIndex 197), mark19, mark197, template130, [
       (EN.Certificate.SharedKeys.v07619, maskMove68)]⟩,
     ⟨(blockIndex 19), (blockIndex 199), mark19, mark199, template130, [
       (EN.Certificate.SharedKeys.v07625, maskMove68)]⟩,
     ⟨(blockIndex 19), (blockIndex 200), mark19, mark200, template130, [
       (EN.Certificate.SharedKeys.v07591, maskMove70)]⟩,
     ⟨(blockIndex 19), (blockIndex 201), mark19, mark201, template130, [
       (EN.Certificate.SharedKeys.v07620, maskMove70)]⟩,
     ⟨(blockIndex 19), (blockIndex 203), mark19, mark203, template131, [
       (EN.Certificate.SharedKeys.v07674, maskMove72)]⟩,
     ⟨(blockIndex 19), (blockIndex 204), mark19, mark204, template131, [
       (EN.Certificate.SharedKeys.v07703, maskMove72)]⟩,
     ⟨(blockIndex 19), (blockIndex 206), mark19, mark206, template131, [
       (EN.Certificate.SharedKeys.v07646, maskMove72)]⟩,
     ⟨(blockIndex 19), (blockIndex 207), mark19, mark207, template131, [
       (EN.Certificate.SharedKeys.v07709, maskMove72)]⟩,
     ⟨(blockIndex 19), (blockIndex 208), mark19, mark208, template131, [
       (EN.Certificate.SharedKeys.v07675, maskMove74)]⟩,
     ⟨(blockIndex 19), (blockIndex 209), mark19, mark209, template131, [
       (EN.Certificate.SharedKeys.v07704, maskMove74)]⟩,
     ⟨(blockIndex 19), (blockIndex 211), mark19, mark211, template132, [
       (EN.Certificate.SharedKeys.v07838, maskMove76)]⟩,
     ⟨(blockIndex 19), (blockIndex 212), mark19, mark212, template132, [
       (EN.Certificate.SharedKeys.v07858, maskMove76)]⟩] (by checked_rfl)

end Representatives2432

namespace Representatives2464


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 214), mark19, mark214, template132, [
      (EN.Certificate.SharedKeys.v07864, maskMove76)]⟩,
     ⟨(blockIndex 19), (blockIndex 215), mark19, mark215, template132, [
       (EN.Certificate.SharedKeys.v07746, maskMove76)]⟩,
     ⟨(blockIndex 19), (blockIndex 216), mark19, mark216, template132, [
       (EN.Certificate.SharedKeys.v07778, maskMove76)]⟩,
     ⟨(blockIndex 19), (blockIndex 217), mark19, mark217, template132, [
       (EN.Certificate.SharedKeys.v07819, maskMove76)]⟩,
     ⟨(blockIndex 19), (blockIndex 219), mark19, mark219, template133, [
       (EN.Certificate.SharedKeys.v08038, maskMove78)]⟩,
     ⟨(blockIndex 19), (blockIndex 220), mark19, mark220, template133, [
       (EN.Certificate.SharedKeys.v08058, maskMove78)]⟩,
     ⟨(blockIndex 19), (blockIndex 222), mark19, mark222, template133, [
       (EN.Certificate.SharedKeys.v07908, maskMove78)]⟩,
     ⟨(blockIndex 19), (blockIndex 223), mark19, mark223, template133, [
       (EN.Certificate.SharedKeys.v08064, maskMove78)]⟩,
     ⟨(blockIndex 19), (blockIndex 224), mark19, mark224, template133, [
       (EN.Certificate.SharedKeys.v07946, maskMove78)]⟩,
     ⟨(blockIndex 19), (blockIndex 225), mark19, mark225, template133, [
       (EN.Certificate.SharedKeys.v07978, maskMove78)]⟩,
     ⟨(blockIndex 19), (blockIndex 226), mark19, mark226, template133, [
       (EN.Certificate.SharedKeys.v08019, maskMove78)]⟩,
     ⟨(blockIndex 20), (blockIndex 20), mark20, mark20, template134, [
       (EN.Certificate.SharedKeys.v15959, maskMove93), (EN.Certificate.SharedKeys.v16412,
       maskMove762)]⟩,
     ⟨(blockIndex 20), (blockIndex 21), mark20, mark21, template134, [
       (EN.Certificate.SharedKeys.v15960, maskMove94), (EN.Certificate.SharedKeys.v16410,
       maskMove763)]⟩,
     ⟨(blockIndex 20), (blockIndex 22), mark20, mark22, template136, [
       (EN.Certificate.SharedKeys.v16024, maskMove99), (EN.Certificate.SharedKeys.v16442,
       maskMove764)]⟩,
     ⟨(blockIndex 20), (blockIndex 23), mark20, mark23, template136, [
       (EN.Certificate.SharedKeys.v16031, maskMove97), (EN.Certificate.SharedKeys.v16454,
       maskMove764)]⟩,
     ⟨(blockIndex 20), (blockIndex 25), mark20, mark25, template136, [
       (EN.Certificate.SharedKeys.v16028, maskMove97), (EN.Certificate.SharedKeys.v16448,
       maskMove764)]⟩,
     ⟨(blockIndex 20), (blockIndex 26), mark20, mark26, template136, [
       (EN.Certificate.SharedKeys.v16029, maskMove99), (EN.Certificate.SharedKeys.v16463,
       maskMove764)]⟩,
     ⟨(blockIndex 20), (blockIndex 27), mark20, mark27, template136, [
       (EN.Certificate.SharedKeys.v16026, maskMove99), (EN.Certificate.SharedKeys.v16458,
       maskMove764)]⟩,
     ⟨(blockIndex 20), (blockIndex 28), mark20, mark28, template137, [
       (EN.Certificate.SharedKeys.v03878, maskMove12)]⟩,
     ⟨(blockIndex 20), (blockIndex 29), mark20, mark29, template138, [
       (EN.Certificate.SharedKeys.v16216, maskMove111), (EN.Certificate.SharedKeys.v17655,
       maskMove770)]⟩,
     ⟨(blockIndex 20), (blockIndex 30), mark20, mark30, template137, [
       (EN.Certificate.SharedKeys.v03895, maskMove12)]⟩,
     ⟨(blockIndex 20), (blockIndex 31), mark20, mark31, template138, [
       (EN.Certificate.SharedKeys.v16221, maskMove111), (EN.Certificate.SharedKeys.v17659,
       maskMove770)]⟩,
     ⟨(blockIndex 20), (blockIndex 34), mark20, mark34, template137, [
       (EN.Certificate.SharedKeys.v03884, maskMove12)]⟩,
     ⟨(blockIndex 20), (blockIndex 35), mark20, mark35, template138, [
       (EN.Certificate.SharedKeys.v16224, maskMove111), (EN.Certificate.SharedKeys.v17661,
       maskMove770)]⟩,
     ⟨(blockIndex 20), (blockIndex 36), mark20, mark36, template138, [
       (EN.Certificate.SharedKeys.v16226, maskMove111), (EN.Certificate.SharedKeys.v17663,
       maskMove770)]⟩,
     ⟨(blockIndex 20), (blockIndex 37), mark20, mark37, template139, [
       (EN.Certificate.SharedKeys.v16263, maskMove113), (EN.Certificate.SharedKeys.v17670,
       maskMove774)]⟩,
     ⟨(blockIndex 20), (blockIndex 38), mark20, mark38, template139, [
       (EN.Certificate.SharedKeys.v16273, maskMove113), (EN.Certificate.SharedKeys.v17674,
       maskMove774)]⟩,
     ⟨(blockIndex 20), (blockIndex 40), mark20, mark40, template139, [
       (EN.Certificate.SharedKeys.v16268, maskMove113), (EN.Certificate.SharedKeys.v17671,
       maskMove776)]⟩,
     ⟨(blockIndex 20), (blockIndex 41), mark20, mark41, template139, [
       (EN.Certificate.SharedKeys.v16276, maskMove113), (EN.Certificate.SharedKeys.v17675,
       maskMove774)]⟩,
     ⟨(blockIndex 20), (blockIndex 42), mark20, mark42, template139, [
       (EN.Certificate.SharedKeys.v16278, maskMove113), (EN.Certificate.SharedKeys.v17677,
       maskMove774)]⟩,
     ⟨(blockIndex 20), (blockIndex 43), mark20, mark43, template140, [
       (EN.Certificate.SharedKeys.v16400, maskMove125), (EN.Certificate.SharedKeys.v17735,
       maskMove782)]⟩,
     ⟨(blockIndex 20), (blockIndex 44), mark20, mark44, template140, [
       (EN.Certificate.SharedKeys.v16405, maskMove125), (EN.Certificate.SharedKeys.v17740,
       maskMove782)]⟩] (by checked_rfl)

end Representatives2464

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives2496


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 46), mark20, mark46, template140, [
      (EN.Certificate.SharedKeys.v16408, maskMove125), (EN.Certificate.SharedKeys.v17745,
      maskMove782)]⟩,
     ⟨(blockIndex 20), (blockIndex 47), mark20, mark47, template140, [
       (EN.Certificate.SharedKeys.v16409, maskMove125), (EN.Certificate.SharedKeys.v17743,
       maskMove782)]⟩,
     ⟨(blockIndex 20), (blockIndex 48), mark20, mark48, template140, [
       (EN.Certificate.SharedKeys.v16411, maskMove125), (EN.Certificate.SharedKeys.v17747,
       maskMove782)]⟩,
     ⟨(blockIndex 20), (blockIndex 49), mark20, mark49, template141, [
       (EN.Certificate.SharedKeys.v16441, maskMove129), (EN.Certificate.SharedKeys.v17755,
       maskMove785)]⟩,
     ⟨(blockIndex 20), (blockIndex 50), mark20, mark50, template141, [
       (EN.Certificate.SharedKeys.v16453, maskMove129), (EN.Certificate.SharedKeys.v17760,
       maskMove785)]⟩,
     ⟨(blockIndex 20), (blockIndex 52), mark20, mark52, template141, [
       (EN.Certificate.SharedKeys.v16447, maskMove129), (EN.Certificate.SharedKeys.v17756,
       maskMove787)]⟩,
     ⟨(blockIndex 20), (blockIndex 53), mark20, mark53, template141, [
       (EN.Certificate.SharedKeys.v16460, maskMove129), (EN.Certificate.SharedKeys.v17763,
       maskMove785)]⟩,
     ⟨(blockIndex 20), (blockIndex 54), mark20, mark54, template141, [
       (EN.Certificate.SharedKeys.v16457, maskMove129), (EN.Certificate.SharedKeys.v17762,
       maskMove785)]⟩,
     ⟨(blockIndex 20), (blockIndex 55), mark20, mark55, template141, [
       (EN.Certificate.SharedKeys.v16462, maskMove129), (EN.Certificate.SharedKeys.v17765,
       maskMove785)]⟩,
     ⟨(blockIndex 20), (blockIndex 56), mark20, mark56, template142, [
       (EN.Certificate.SharedKeys.v03879, maskMove13)]⟩,
     ⟨(blockIndex 20), (blockIndex 57), mark20, mark57, template143, [
       (EN.Certificate.SharedKeys.v16215, maskMove162), (EN.Certificate.SharedKeys.v17977,
       maskMove825)]⟩,
     ⟨(blockIndex 20), (blockIndex 58), mark20, mark58, template142, [
       (EN.Certificate.SharedKeys.v03895, maskMove8)]⟩,
     ⟨(blockIndex 20), (blockIndex 59), mark20, mark59, template143, [
       (EN.Certificate.SharedKeys.v16221, maskMove162), (EN.Certificate.SharedKeys.v17982,
       maskMove824)]⟩,
     ⟨(blockIndex 20), (blockIndex 60), mark20, mark60, template142, [
       (EN.Certificate.SharedKeys.v03894, maskMove9)]⟩,
     ⟨(blockIndex 20), (blockIndex 61), mark20, mark61, template143, [
       (EN.Certificate.SharedKeys.v16222, maskMove162), (EN.Certificate.SharedKeys.v17986,
       maskMove824)]⟩,
     ⟨(blockIndex 20), (blockIndex 62), mark20, mark62, template142, [
       (EN.Certificate.SharedKeys.v03885, maskMove13)]⟩,
     ⟨(blockIndex 20), (blockIndex 63), mark20, mark63, template143, [
       (EN.Certificate.SharedKeys.v16219, maskMove162), (EN.Certificate.SharedKeys.v17985,
       maskMove825)]⟩,
     ⟨(blockIndex 20), (blockIndex 64), mark20, mark64, template143, [
       (EN.Certificate.SharedKeys.v16223, maskMove162), (EN.Certificate.SharedKeys.v17987,
       maskMove825)]⟩,
     ⟨(blockIndex 20), (blockIndex 65), mark20, mark65, template144, [
       (EN.Certificate.SharedKeys.v16399, maskMove165), (EN.Certificate.SharedKeys.v18024,
       maskMove827)]⟩,
     ⟨(blockIndex 20), (blockIndex 66), mark20, mark66, template144, [
       (EN.Certificate.SharedKeys.v16405, maskMove165), (EN.Certificate.SharedKeys.v18037,
       maskMove827)]⟩,
     ⟨(blockIndex 20), (blockIndex 67), mark20, mark67, template144, [
       (EN.Certificate.SharedKeys.v16406, maskMove165), (EN.Certificate.SharedKeys.v18042,
       maskMove827)]⟩,
     ⟨(blockIndex 20), (blockIndex 68), mark20, mark68, template144, [
       (EN.Certificate.SharedKeys.v16405, maskMove166), (EN.Certificate.SharedKeys.v18031,
       maskMove827)]⟩,
     ⟨(blockIndex 20), (blockIndex 69), mark20, mark69, template144, [
       (EN.Certificate.SharedKeys.v16403, maskMove165), (EN.Certificate.SharedKeys.v18049,
       maskMove827)]⟩,
     ⟨(blockIndex 20), (blockIndex 70), mark20, mark70, template144, [
       (EN.Certificate.SharedKeys.v16407, maskMove165), (EN.Certificate.SharedKeys.v18051,
       maskMove827)]⟩,
     ⟨(blockIndex 20), (blockIndex 71), mark20, mark71, template145, [
       (EN.Certificate.SharedKeys.v16262, maskMove175), (EN.Certificate.SharedKeys.v18022,
       maskMove833)]⟩,
     ⟨(blockIndex 20), (blockIndex 72), mark20, mark72, template145, [
       (EN.Certificate.SharedKeys.v16273, maskMove175), (EN.Certificate.SharedKeys.v18041,
       maskMove833)]⟩,
     ⟨(blockIndex 20), (blockIndex 73), mark20, mark73, template145, [
       (EN.Certificate.SharedKeys.v16274, maskMove175), (EN.Certificate.SharedKeys.v18042,
       maskMove833)]⟩,
     ⟨(blockIndex 20), (blockIndex 74), mark20, mark74, template145, [
       (EN.Certificate.SharedKeys.v16271, maskMove175), (EN.Certificate.SharedKeys.v18040,
       maskMove833)]⟩,
     ⟨(blockIndex 20), (blockIndex 75), mark20, mark75, template145, [
       (EN.Certificate.SharedKeys.v16267, maskMove175), (EN.Certificate.SharedKeys.v18029,
       maskMove833)]⟩,
     ⟨(blockIndex 20), (blockIndex 76), mark20, mark76, template145, [
       (EN.Certificate.SharedKeys.v16275, maskMove175), (EN.Certificate.SharedKeys.v18043,
       maskMove833)]⟩,
     ⟨(blockIndex 20), (blockIndex 77), mark20, mark77, template146, [
       (EN.Certificate.SharedKeys.v16439, maskMove179), (EN.Certificate.SharedKeys.v18409,
       maskMove836)]⟩,
     ⟨(blockIndex 20), (blockIndex 78), mark20, mark78, template146, [
       (EN.Certificate.SharedKeys.v16453, maskMove179), (EN.Certificate.SharedKeys.v18422,
       maskMove835)]⟩] (by checked_rfl)

end Representatives2496

namespace Representatives2528


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 79), mark20, mark79, template146, [
      (EN.Certificate.SharedKeys.v16454, maskMove179), (EN.Certificate.SharedKeys.v18426,
      maskMove835)]⟩,
     ⟨(blockIndex 20), (blockIndex 80), mark20, mark80, template146, [
       (EN.Certificate.SharedKeys.v16452, maskMove179), (EN.Certificate.SharedKeys.v18416,
       maskMove835)]⟩,
     ⟨(blockIndex 20), (blockIndex 81), mark20, mark81, template146, [
       (EN.Certificate.SharedKeys.v16450, maskMove179), (EN.Certificate.SharedKeys.v18425,
       maskMove836)]⟩,
     ⟨(blockIndex 20), (blockIndex 82), mark20, mark82, template146, [
       (EN.Certificate.SharedKeys.v16445, maskMove179), (EN.Certificate.SharedKeys.v18413,
       maskMove836)]⟩,
     ⟨(blockIndex 20), (blockIndex 83), mark20, mark83, template146, [
       (EN.Certificate.SharedKeys.v16455, maskMove179), (EN.Certificate.SharedKeys.v18427,
       maskMove836)]⟩,
     ⟨(blockIndex 20), (blockIndex 84), mark20, mark84, template147, [
       (EN.Certificate.SharedKeys.v17976, maskMove221), (EN.Certificate.SharedKeys.v18967,
       maskMove864)]⟩,
     ⟨(blockIndex 20), (blockIndex 85), mark20, mark85, template147, [
       (EN.Certificate.SharedKeys.v17981, maskMove220), (EN.Certificate.SharedKeys.v18972,
       maskMove864)]⟩,
     ⟨(blockIndex 20), (blockIndex 86), mark20, mark86, template147, [
       (EN.Certificate.SharedKeys.v17982, maskMove221), (EN.Certificate.SharedKeys.v18976,
       maskMove864)]⟩,
     ⟨(blockIndex 20), (blockIndex 87), mark20, mark87, template147, [
       (EN.Certificate.SharedKeys.v17979, maskMove221), (EN.Certificate.SharedKeys.v18984,
       maskMove864)]⟩,
     ⟨(blockIndex 20), (blockIndex 88), mark20, mark88, template147, [
       (EN.Certificate.SharedKeys.v17984, maskMove221), (EN.Certificate.SharedKeys.v18980,
       maskMove864)]⟩,
     ⟨(blockIndex 20), (blockIndex 89), mark20, mark89, template147, [
       (EN.Certificate.SharedKeys.v17983, maskMove221), (EN.Certificate.SharedKeys.v18983,
       maskMove864)]⟩,
     ⟨(blockIndex 20), (blockIndex 90), mark20, mark90, template148, [
       (EN.Certificate.SharedKeys.v18023, maskMove223), (EN.Certificate.SharedKeys.v18998,
       maskMove867)]⟩,
     ⟨(blockIndex 20), (blockIndex 91), mark20, mark91, template148, [
       (EN.Certificate.SharedKeys.v18036, maskMove223), (EN.Certificate.SharedKeys.v19003,
       maskMove867)]⟩,
     ⟨(blockIndex 20), (blockIndex 92), mark20, mark92, template148, [
       (EN.Certificate.SharedKeys.v18041, maskMove223), (EN.Certificate.SharedKeys.v19007,
       maskMove867)]⟩,
     ⟨(blockIndex 20), (blockIndex 93), mark20, mark93, template148, [
       (EN.Certificate.SharedKeys.v18030, maskMove223), (EN.Certificate.SharedKeys.v18992,
       maskMove867)]⟩,
     ⟨(blockIndex 20), (blockIndex 94), mark20, mark94, template148, [
       (EN.Certificate.SharedKeys.v18045, maskMove223), (EN.Certificate.SharedKeys.v19015,
       maskMove867)]⟩,
     ⟨(blockIndex 20), (blockIndex 95), mark20, mark95, template148, [
       (EN.Certificate.SharedKeys.v18047, maskMove223), (EN.Certificate.SharedKeys.v19011,
       maskMove867)]⟩,
     ⟨(blockIndex 20), (blockIndex 96), mark20, mark96, template148, [
       (EN.Certificate.SharedKeys.v18048, maskMove223), (EN.Certificate.SharedKeys.v19014,
       maskMove867)]⟩,
     ⟨(blockIndex 20), (blockIndex 97), mark20, mark97, template149, [
       (EN.Certificate.SharedKeys.v18021, maskMove230), (EN.Certificate.SharedKeys.v19441,
       maskMove874)]⟩,
     ⟨(blockIndex 20), (blockIndex 98), mark20, mark98, template149, [
       (EN.Certificate.SharedKeys.v18036, maskMove230), (EN.Certificate.SharedKeys.v19447,
       maskMove874)]⟩,
     ⟨(blockIndex 20), (blockIndex 99), mark20, mark99, template149, [
       (EN.Certificate.SharedKeys.v18037, maskMove230), (EN.Certificate.SharedKeys.v19452,
       maskMove874)]⟩,
     ⟨(blockIndex 20), (blockIndex 100), mark20, mark100, template149, [
       (EN.Certificate.SharedKeys.v18034, maskMove230), (EN.Certificate.SharedKeys.v19464,
       maskMove874)]⟩,
     ⟨(blockIndex 20), (blockIndex 101), mark20, mark101, template149, [
       (EN.Certificate.SharedKeys.v18028, maskMove230), (EN.Certificate.SharedKeys.v19456,
       maskMove874)]⟩,
     ⟨(blockIndex 20), (blockIndex 102), mark20, mark102, template149, [
       (EN.Certificate.SharedKeys.v18039, maskMove230), (EN.Certificate.SharedKeys.v19460,
       maskMove874)]⟩,
     ⟨(blockIndex 20), (blockIndex 103), mark20, mark103, template149, [
       (EN.Certificate.SharedKeys.v18038, maskMove230), (EN.Certificate.SharedKeys.v19463,
       maskMove874)]⟩,
     ⟨(blockIndex 20), (blockIndex 104), mark20, mark104, template150, [
       (EN.Certificate.SharedKeys.v18408, maskMove233), (EN.Certificate.SharedKeys.v19480,
       maskMove877)]⟩,
     ⟨(blockIndex 20), (blockIndex 105), mark20, mark105, template150, [
       (EN.Certificate.SharedKeys.v18421, maskMove232), (EN.Certificate.SharedKeys.v19486,
       maskMove877)]⟩,
     ⟨(blockIndex 20), (blockIndex 106), mark20, mark106, template150, [
       (EN.Certificate.SharedKeys.v18422, maskMove233), (EN.Certificate.SharedKeys.v19491,
       maskMove877)]⟩,
     ⟨(blockIndex 20), (blockIndex 107), mark20, mark107, template150, [
       (EN.Certificate.SharedKeys.v18415, maskMove232), (EN.Certificate.SharedKeys.v19473,
       maskMove877)]⟩,
     ⟨(blockIndex 20), (blockIndex 108), mark20, mark108, template150, [
       (EN.Certificate.SharedKeys.v18419, maskMove233), (EN.Certificate.SharedKeys.v19503,
       maskMove877)]⟩,
     ⟨(blockIndex 20), (blockIndex 109), mark20, mark109, template150, [
       (EN.Certificate.SharedKeys.v18412, maskMove233), (EN.Certificate.SharedKeys.v19495,
       maskMove877)]⟩,
     ⟨(blockIndex 20), (blockIndex 110), mark20, mark110, template150, [
       (EN.Certificate.SharedKeys.v18424, maskMove233), (EN.Certificate.SharedKeys.v19499,
       maskMove877)]⟩] (by checked_rfl)

end Representatives2528

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives2560


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 111), mark20, mark111, template150, [
      (EN.Certificate.SharedKeys.v18423, maskMove233), (EN.Certificate.SharedKeys.v19502,
      maskMove877)]⟩,
     ⟨(blockIndex 20), (blockIndex 168), mark20, mark168, template151, [
       (EN.Certificate.SharedKeys.v17654, maskMove455), (EN.Certificate.SharedKeys.v18964,
       maskMove1095)]⟩,
     ⟨(blockIndex 20), (blockIndex 169), mark20, mark169, template151, [
       (EN.Certificate.SharedKeys.v17659, maskMove455), (EN.Certificate.SharedKeys.v18976,
       maskMove1095)]⟩,
     ⟨(blockIndex 20), (blockIndex 171), mark20, mark171, template151, [
       (EN.Certificate.SharedKeys.v17657, maskMove455), (EN.Certificate.SharedKeys.v18973,
       maskMove1095)]⟩,
     ⟨(blockIndex 20), (blockIndex 172), mark20, mark172, template151, [
       (EN.Certificate.SharedKeys.v17660, maskMove455), (EN.Certificate.SharedKeys.v18974,
       maskMove1095)]⟩,
     ⟨(blockIndex 20), (blockIndex 174), mark20, mark174, template152, [
       (EN.Certificate.SharedKeys.v17733, maskMove458), (EN.Certificate.SharedKeys.v19437,
       maskMove1098)]⟩,
     ⟨(blockIndex 20), (blockIndex 175), mark20, mark175, template152, [
       (EN.Certificate.SharedKeys.v17740, maskMove458), (EN.Certificate.SharedKeys.v19452,
       maskMove1098)]⟩,
     ⟨(blockIndex 20), (blockIndex 177), mark20, mark177, template152, [
       (EN.Certificate.SharedKeys.v17739, maskMove458), (EN.Certificate.SharedKeys.v19449,
       maskMove1098)]⟩,
     ⟨(blockIndex 20), (blockIndex 178), mark20, mark178, template152, [
       (EN.Certificate.SharedKeys.v17737, maskMove458), (EN.Certificate.SharedKeys.v19448,
       maskMove1098)]⟩,
     ⟨(blockIndex 20), (blockIndex 179), mark20, mark179, template152, [
       (EN.Certificate.SharedKeys.v17741, maskMove458), (EN.Certificate.SharedKeys.v19450,
       maskMove1098)]⟩,
     ⟨(blockIndex 20), (blockIndex 181), mark20, mark181, template153, [
       (EN.Certificate.SharedKeys.v17669, maskMove463), (EN.Certificate.SharedKeys.v18995,
       maskMove1111)]⟩,
     ⟨(blockIndex 20), (blockIndex 182), mark20, mark182, template153, [
       (EN.Certificate.SharedKeys.v17674, maskMove463), (EN.Certificate.SharedKeys.v19007,
       maskMove1111)]⟩,
     ⟨(blockIndex 20), (blockIndex 184), mark20, mark184, template153, [
       (EN.Certificate.SharedKeys.v17672, maskMove463), (EN.Certificate.SharedKeys.v19004,
       maskMove1111)]⟩,
     ⟨(blockIndex 20), (blockIndex 185), mark20, mark185, template153, [
       (EN.Certificate.SharedKeys.v17669, maskMove465), (EN.Certificate.SharedKeys.v18989,
       maskMove1111)]⟩,
     ⟨(blockIndex 20), (blockIndex 186), mark20, mark186, template153, [
       (EN.Certificate.SharedKeys.v17674, maskMove465), (EN.Certificate.SharedKeys.v19005,
       maskMove1111)]⟩,
     ⟨(blockIndex 20), (blockIndex 188), mark20, mark188, template154, [
       (EN.Certificate.SharedKeys.v17753, maskMove468), (EN.Certificate.SharedKeys.v19476,
       maskMove1115)]⟩,
     ⟨(blockIndex 20), (blockIndex 189), mark20, mark189, template154, [
       (EN.Certificate.SharedKeys.v17760, maskMove468), (EN.Certificate.SharedKeys.v19491,
       maskMove1115)]⟩,
     ⟨(blockIndex 20), (blockIndex 191), mark20, mark191, template154, [
       (EN.Certificate.SharedKeys.v17759, maskMove468), (EN.Certificate.SharedKeys.v19488,
       maskMove1115)]⟩,
     ⟨(blockIndex 20), (blockIndex 192), mark20, mark192, template154, [
       (EN.Certificate.SharedKeys.v17757, maskMove468), (EN.Certificate.SharedKeys.v19487,
       maskMove1115)]⟩,
     ⟨(blockIndex 20), (blockIndex 193), mark20, mark193, template154, [
       (EN.Certificate.SharedKeys.v17753, maskMove470), (EN.Certificate.SharedKeys.v19469,
       maskMove1115)]⟩,
     ⟨(blockIndex 20), (blockIndex 194), mark20, mark194, template154, [
       (EN.Certificate.SharedKeys.v17760, maskMove470), (EN.Certificate.SharedKeys.v19489,
       maskMove1115)]⟩,
     ⟨(blockIndex 20), (blockIndex 196), mark20, mark196, template155, [
       (EN.Certificate.SharedKeys.v18963, maskMove507), (EN.Certificate.SharedKeys.v19948,
       maskMove1167)]⟩,
     ⟨(blockIndex 20), (blockIndex 197), mark20, mark197, template155, [
       (EN.Certificate.SharedKeys.v18972, maskMove507), (EN.Certificate.SharedKeys.v19951,
       maskMove1165)]⟩,
     ⟨(blockIndex 20), (blockIndex 199), mark20, mark199, template155, [
       (EN.Certificate.SharedKeys.v18968, maskMove507), (EN.Certificate.SharedKeys.v19949,
       maskMove1167)]⟩,
     ⟨(blockIndex 20), (blockIndex 200), mark20, mark200, template155, [
       (EN.Certificate.SharedKeys.v18971, maskMove507), (EN.Certificate.SharedKeys.v19945,
       maskMove1165)]⟩,
     ⟨(blockIndex 20), (blockIndex 201), mark20, mark201, template155, [
       (EN.Certificate.SharedKeys.v18970, maskMove507), (EN.Certificate.SharedKeys.v19944,
       maskMove1167)]⟩,
     ⟨(blockIndex 20), (blockIndex 203), mark20, mark203, template156, [
       (EN.Certificate.SharedKeys.v19436, maskMove510), (EN.Certificate.SharedKeys.v19973,
       maskMove1173)]⟩,
     ⟨(blockIndex 20), (blockIndex 204), mark20, mark204, template156, [
       (EN.Certificate.SharedKeys.v19447, maskMove510), (EN.Certificate.SharedKeys.v19976,
       maskMove1173)]⟩,
     ⟨(blockIndex 20), (blockIndex 206), mark20, mark206, template156, [
       (EN.Certificate.SharedKeys.v19444, maskMove510), (EN.Certificate.SharedKeys.v19957,
       maskMove1173)]⟩,
     ⟨(blockIndex 20), (blockIndex 207), mark20, mark207, template156, [
       (EN.Certificate.SharedKeys.v19442, maskMove510), (EN.Certificate.SharedKeys.v19977,
       maskMove1173)]⟩,
     ⟨(blockIndex 20), (blockIndex 208), mark20, mark208, template156, [
       (EN.Certificate.SharedKeys.v19446, maskMove510), (EN.Certificate.SharedKeys.v19963,
       maskMove1173)]⟩,
     ⟨(blockIndex 20), (blockIndex 209), mark20, mark209, template156, [
       (EN.Certificate.SharedKeys.v19445, maskMove510), (EN.Certificate.SharedKeys.v19970,
       maskMove1173)]⟩] (by checked_rfl)

end Representatives2560

namespace Representatives2592


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 211), mark20, mark211, template157, [
      (EN.Certificate.SharedKeys.v18994, maskMove515), (EN.Certificate.SharedKeys.v19972,
      maskMove1186)]⟩,
     ⟨(blockIndex 20), (blockIndex 212), mark20, mark212, template157, [
       (EN.Certificate.SharedKeys.v19003, maskMove515), (EN.Certificate.SharedKeys.v19976,
       maskMove1186)]⟩,
     ⟨(blockIndex 20), (blockIndex 214), mark20, mark214, template157, [
       (EN.Certificate.SharedKeys.v18999, maskMove515), (EN.Certificate.SharedKeys.v19974,
       maskMove1186)]⟩,
     ⟨(blockIndex 20), (blockIndex 215), mark20, mark215, template157, [
       (EN.Certificate.SharedKeys.v18988, maskMove515), (EN.Certificate.SharedKeys.v19956,
       maskMove1186)]⟩,
     ⟨(blockIndex 20), (blockIndex 216), mark20, mark216, template157, [
       (EN.Certificate.SharedKeys.v19002, maskMove515), (EN.Certificate.SharedKeys.v19968,
       maskMove1186)]⟩,
     ⟨(blockIndex 20), (blockIndex 217), mark20, mark217, template157, [
       (EN.Certificate.SharedKeys.v19001, maskMove515), (EN.Certificate.SharedKeys.v19962,
       maskMove1186)]⟩,
     ⟨(blockIndex 20), (blockIndex 219), mark20, mark219, template158, [
       (EN.Certificate.SharedKeys.v19475, maskMove519), (EN.Certificate.SharedKeys.v19994,
       maskMove1193)]⟩,
     ⟨(blockIndex 20), (blockIndex 220), mark20, mark220, template158, [
       (EN.Certificate.SharedKeys.v19486, maskMove519), (EN.Certificate.SharedKeys.v19997,
       maskMove1191)]⟩,
     ⟨(blockIndex 20), (blockIndex 222), mark20, mark222, template158, [
       (EN.Certificate.SharedKeys.v19483, maskMove519), (EN.Certificate.SharedKeys.v19985,
       maskMove1191)]⟩,
     ⟨(blockIndex 20), (blockIndex 223), mark20, mark223, template158, [
       (EN.Certificate.SharedKeys.v19481, maskMove519), (EN.Certificate.SharedKeys.v19995,
       maskMove1193)]⟩,
     ⟨(blockIndex 20), (blockIndex 224), mark20, mark224, template158, [
       (EN.Certificate.SharedKeys.v19468, maskMove519), (EN.Certificate.SharedKeys.v19984,
       maskMove1193)]⟩,
     ⟨(blockIndex 20), (blockIndex 225), mark20, mark225, template158, [
       (EN.Certificate.SharedKeys.v19485, maskMove519), (EN.Certificate.SharedKeys.v19991,
       maskMove1191)]⟩,
     ⟨(blockIndex 20), (blockIndex 226), mark20, mark226, template158, [
       (EN.Certificate.SharedKeys.v19484, maskMove519), (EN.Certificate.SharedKeys.v19990,
       maskMove1193)]⟩,
     ⟨(blockIndex 21), (blockIndex 21), mark21, mark21, template134, [
       (EN.Certificate.SharedKeys.v15960, maskMove96), (EN.Certificate.SharedKeys.v16409,
       maskMove762)]⟩,
     ⟨(blockIndex 21), (blockIndex 22), mark21, mark22, template136, [
       (EN.Certificate.SharedKeys.v16024, maskMove100), (EN.Certificate.SharedKeys.v16441,
       maskMove764)]⟩,
     ⟨(blockIndex 21), (blockIndex 23), mark21, mark23, template136, [
       (EN.Certificate.SharedKeys.v16031, maskMove98), (EN.Certificate.SharedKeys.v16453,
       maskMove764)]⟩,
     ⟨(blockIndex 21), (blockIndex 25), mark21, mark25, template136, [
       (EN.Certificate.SharedKeys.v16028, maskMove98), (EN.Certificate.SharedKeys.v16447,
       maskMove764)]⟩,
     ⟨(blockIndex 21), (blockIndex 26), mark21, mark26, template136, [
       (EN.Certificate.SharedKeys.v16030, maskMove99), (EN.Certificate.SharedKeys.v16461,
       maskMove764)]⟩,
     ⟨(blockIndex 21), (blockIndex 27), mark21, mark27, template136, [
       (EN.Certificate.SharedKeys.v16026, maskMove100), (EN.Certificate.SharedKeys.v16457,
       maskMove764)]⟩,
     ⟨(blockIndex 21), (blockIndex 28), mark21, mark28, template137, [
       (EN.Certificate.SharedKeys.v03877, maskMove15)]⟩,
     ⟨(blockIndex 21), (blockIndex 29), mark21, mark29, template138, [
       (EN.Certificate.SharedKeys.v16217, maskMove111), (EN.Certificate.SharedKeys.v17655,
       maskMove771)]⟩,
     ⟨(blockIndex 21), (blockIndex 30), mark21, mark30, template137, [
       (EN.Certificate.SharedKeys.v03894, maskMove14)]⟩,
     ⟨(blockIndex 21), (blockIndex 31), mark21, mark31, template138, [
       (EN.Certificate.SharedKeys.v16222, maskMove111), (EN.Certificate.SharedKeys.v17659,
       maskMove771)]⟩,
     ⟨(blockIndex 21), (blockIndex 34), mark21, mark34, template137, [
       (EN.Certificate.SharedKeys.v03889, maskMove15)]⟩,
     ⟨(blockIndex 21), (blockIndex 35), mark21, mark35, template138, [
       (EN.Certificate.SharedKeys.v16225, maskMove111), (EN.Certificate.SharedKeys.v17662,
       maskMove770)]⟩,
     ⟨(blockIndex 21), (blockIndex 36), mark21, mark36, template138, [
       (EN.Certificate.SharedKeys.v16228, maskMove111), (EN.Certificate.SharedKeys.v17664,
       maskMove771)]⟩,
     ⟨(blockIndex 21), (blockIndex 37), mark21, mark37, template139, [
       (EN.Certificate.SharedKeys.v16264, maskMove113), (EN.Certificate.SharedKeys.v17670,
       maskMove775)]⟩,
     ⟨(blockIndex 21), (blockIndex 38), mark21, mark38, template139, [
       (EN.Certificate.SharedKeys.v16274, maskMove113), (EN.Certificate.SharedKeys.v17674,
       maskMove775)]⟩,
     ⟨(blockIndex 21), (blockIndex 40), mark21, mark40, template139, [
       (EN.Certificate.SharedKeys.v16269, maskMove113), (EN.Certificate.SharedKeys.v17671,
       maskMove777)]⟩,
     ⟨(blockIndex 21), (blockIndex 41), mark21, mark41, template139, [
       (EN.Certificate.SharedKeys.v16277, maskMove113), (EN.Certificate.SharedKeys.v17676,
       maskMove774)]⟩,
     ⟨(blockIndex 21), (blockIndex 42), mark21, mark42, template139, [
       (EN.Certificate.SharedKeys.v16280, maskMove113), (EN.Certificate.SharedKeys.v17678,
       maskMove775)]⟩,
     ⟨(blockIndex 21), (blockIndex 43), mark21, mark43, template140, [
       (EN.Certificate.SharedKeys.v16401, maskMove125), (EN.Certificate.SharedKeys.v17735,
       maskMove783)]⟩] (by checked_rfl)

end Representatives2592

end EN.Certificate.ReplayFlagActions.Block313
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives2624


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 44), mark21, mark44, template140, [
      (EN.Certificate.SharedKeys.v16406, maskMove125), (EN.Certificate.SharedKeys.v17740,
      maskMove783)]⟩,
     ⟨(blockIndex 21), (blockIndex 46), mark21, mark46, template140, [
       (EN.Certificate.SharedKeys.v16410, maskMove125), (EN.Certificate.SharedKeys.v17746,
       maskMove782)]⟩,
     ⟨(blockIndex 21), (blockIndex 47), mark21, mark47, template140, [
       (EN.Certificate.SharedKeys.v16410, maskMove126), (EN.Certificate.SharedKeys.v17743,
       maskMove783)]⟩,
     ⟨(blockIndex 21), (blockIndex 48), mark21, mark48, template140, [
       (EN.Certificate.SharedKeys.v16413, maskMove125), (EN.Certificate.SharedKeys.v17748,
       maskMove783)]⟩,
     ⟨(blockIndex 21), (blockIndex 49), mark21, mark49, template141, [
       (EN.Certificate.SharedKeys.v16442, maskMove129), (EN.Certificate.SharedKeys.v17755,
       maskMove786)]⟩,
     ⟨(blockIndex 21), (blockIndex 50), mark21, mark50, template141, [
       (EN.Certificate.SharedKeys.v16454, maskMove129), (EN.Certificate.SharedKeys.v17760,
       maskMove786)]⟩,
     ⟨(blockIndex 21), (blockIndex 52), mark21, mark52, template141, [
       (EN.Certificate.SharedKeys.v16448, maskMove129), (EN.Certificate.SharedKeys.v17756,
       maskMove788)]⟩,
     ⟨(blockIndex 21), (blockIndex 53), mark21, mark53, template141, [
       (EN.Certificate.SharedKeys.v16461, maskMove129), (EN.Certificate.SharedKeys.v17764,
       maskMove785)]⟩,
     ⟨(blockIndex 21), (blockIndex 54), mark21, mark54, template141, [
       (EN.Certificate.SharedKeys.v16458, maskMove129), (EN.Certificate.SharedKeys.v17762,
       maskMove786)]⟩,
     ⟨(blockIndex 21), (blockIndex 55), mark21, mark55, template141, [
       (EN.Certificate.SharedKeys.v16464, maskMove129), (EN.Certificate.SharedKeys.v17766,
       maskMove786)]⟩,
     ⟨(blockIndex 21), (blockIndex 56), mark21, mark56, template142, [
       (EN.Certificate.SharedKeys.v03879, maskMove15)]⟩,
     ⟨(blockIndex 21), (blockIndex 57), mark21, mark57, template143, [
       (EN.Certificate.SharedKeys.v16215, maskMove163), (EN.Certificate.SharedKeys.v17976,
       maskMove825)]⟩,
     ⟨(blockIndex 21), (blockIndex 58), mark21, mark58, template142, [
       (EN.Certificate.SharedKeys.v03895, maskMove10)]⟩,
     ⟨(blockIndex 21), (blockIndex 59), mark21, mark59, template143, [
       (EN.Certificate.SharedKeys.v16221, maskMove163), (EN.Certificate.SharedKeys.v17981,
       maskMove824)]⟩,
     ⟨(blockIndex 21), (blockIndex 60), mark21, mark60, template142, [
       (EN.Certificate.SharedKeys.v03894, maskMove11)]⟩,
     ⟨(blockIndex 21), (blockIndex 61), mark21, mark61, template143, [
       (EN.Certificate.SharedKeys.v16222, maskMove163), (EN.Certificate.SharedKeys.v17982,
       maskMove825)]⟩,
     ⟨(blockIndex 21), (blockIndex 62), mark21, mark62, template142, [
       (EN.Certificate.SharedKeys.v03890, maskMove13)]⟩,
     ⟨(blockIndex 21), (blockIndex 63), mark21, mark63, template143, [
       (EN.Certificate.SharedKeys.v16220, maskMove162), (EN.Certificate.SharedKeys.v17980,
       maskMove825)]⟩,
     ⟨(blockIndex 21), (blockIndex 64), mark21, mark64, template143, [
       (EN.Certificate.SharedKeys.v16223, maskMove163), (EN.Certificate.SharedKeys.v17983,
       maskMove825)]⟩,
     ⟨(blockIndex 21), (blockIndex 65), mark21, mark65, template144, [
       (EN.Certificate.SharedKeys.v16399, maskMove167), (EN.Certificate.SharedKeys.v18023,
       maskMove827)]⟩,
     ⟨(blockIndex 21), (blockIndex 66), mark21, mark66, template144, [
       (EN.Certificate.SharedKeys.v16405, maskMove167), (EN.Certificate.SharedKeys.v18036,
       maskMove827)]⟩,
     ⟨(blockIndex 21), (blockIndex 67), mark21, mark67, template144, [
       (EN.Certificate.SharedKeys.v16406, maskMove167), (EN.Certificate.SharedKeys.v18041,
       maskMove827)]⟩,
     ⟨(blockIndex 21), (blockIndex 68), mark21, mark68, template144, [
       (EN.Certificate.SharedKeys.v16405, maskMove168), (EN.Certificate.SharedKeys.v18030,
       maskMove827)]⟩,
     ⟨(blockIndex 21), (blockIndex 69), mark21, mark69, template144, [
       (EN.Certificate.SharedKeys.v16404, maskMove165), (EN.Certificate.SharedKeys.v18046,
       maskMove827)]⟩,
     ⟨(blockIndex 21), (blockIndex 70), mark21, mark70, template144, [
       (EN.Certificate.SharedKeys.v16407, maskMove167), (EN.Certificate.SharedKeys.v18048,
       maskMove827)]⟩,
     ⟨(blockIndex 21), (blockIndex 71), mark21, mark71, template145, [
       (EN.Certificate.SharedKeys.v16262, maskMove176), (EN.Certificate.SharedKeys.v18021,
       maskMove833)]⟩,
     ⟨(blockIndex 21), (blockIndex 72), mark21, mark72, template145, [
       (EN.Certificate.SharedKeys.v16273, maskMove176), (EN.Certificate.SharedKeys.v18036,
       maskMove833)]⟩,
     ⟨(blockIndex 21), (blockIndex 73), mark21, mark73, template145, [
       (EN.Certificate.SharedKeys.v16274, maskMove176), (EN.Certificate.SharedKeys.v18037,
       maskMove833)]⟩,
     ⟨(blockIndex 21), (blockIndex 74), mark21, mark74, template145, [
       (EN.Certificate.SharedKeys.v16272, maskMove175), (EN.Certificate.SharedKeys.v18035,
       maskMove833)]⟩,
     ⟨(blockIndex 21), (blockIndex 75), mark21, mark75, template145, [
       (EN.Certificate.SharedKeys.v16267, maskMove176), (EN.Certificate.SharedKeys.v18028,
       maskMove833)]⟩,
     ⟨(blockIndex 21), (blockIndex 76), mark21, mark76, template145, [
       (EN.Certificate.SharedKeys.v16275, maskMove176), (EN.Certificate.SharedKeys.v18038,
       maskMove833)]⟩,
     ⟨(blockIndex 21), (blockIndex 77), mark21, mark77, template146, [
       (EN.Certificate.SharedKeys.v16439, maskMove180), (EN.Certificate.SharedKeys.v18408,
       maskMove836)]⟩] (by checked_rfl)

end Representatives2624

namespace Representatives2656


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 78), mark21, mark78, template146, [
      (EN.Certificate.SharedKeys.v16453, maskMove180), (EN.Certificate.SharedKeys.v18421,
      maskMove835)]⟩,
     ⟨(blockIndex 21), (blockIndex 79), mark21, mark79, template146, [
       (EN.Certificate.SharedKeys.v16454, maskMove180), (EN.Certificate.SharedKeys.v18422,
       maskMove836)]⟩,
     ⟨(blockIndex 21), (blockIndex 80), mark21, mark80, template146, [
       (EN.Certificate.SharedKeys.v16452, maskMove180), (EN.Certificate.SharedKeys.v18415,
       maskMove835)]⟩,
     ⟨(blockIndex 21), (blockIndex 81), mark21, mark81, template146, [
       (EN.Certificate.SharedKeys.v16451, maskMove179), (EN.Certificate.SharedKeys.v18420,
       maskMove836)]⟩,
     ⟨(blockIndex 21), (blockIndex 82), mark21, mark82, template146, [
       (EN.Certificate.SharedKeys.v16445, maskMove180), (EN.Certificate.SharedKeys.v18412,
       maskMove836)]⟩,
     ⟨(blockIndex 21), (blockIndex 83), mark21, mark83, template146, [
       (EN.Certificate.SharedKeys.v16455, maskMove180), (EN.Certificate.SharedKeys.v18423,
       maskMove836)]⟩,
     ⟨(blockIndex 21), (blockIndex 84), mark21, mark84, template147, [
       (EN.Certificate.SharedKeys.v17977, maskMove221), (EN.Certificate.SharedKeys.v18967,
       maskMove865)]⟩,
     ⟨(blockIndex 21), (blockIndex 85), mark21, mark85, template147, [
       (EN.Certificate.SharedKeys.v17982, maskMove220), (EN.Certificate.SharedKeys.v18972,
       maskMove865)]⟩,
     ⟨(blockIndex 21), (blockIndex 86), mark21, mark86, template147, [
       (EN.Certificate.SharedKeys.v17986, maskMove220), (EN.Certificate.SharedKeys.v18976,
       maskMove865)]⟩,
     ⟨(blockIndex 21), (blockIndex 87), mark21, mark87, template147, [
       (EN.Certificate.SharedKeys.v17980, maskMove221), (EN.Certificate.SharedKeys.v18985,
       maskMove864)]⟩,
     ⟨(blockIndex 21), (blockIndex 88), mark21, mark88, template147, [
       (EN.Certificate.SharedKeys.v17988, maskMove221), (EN.Certificate.SharedKeys.v18981,
       maskMove864)]⟩,
     ⟨(blockIndex 21), (blockIndex 89), mark21, mark89, template147, [
       (EN.Certificate.SharedKeys.v17987, maskMove221), (EN.Certificate.SharedKeys.v18983,
       maskMove865)]⟩,
     ⟨(blockIndex 21), (blockIndex 90), mark21, mark90, template148, [
       (EN.Certificate.SharedKeys.v18024, maskMove223), (EN.Certificate.SharedKeys.v18998,
       maskMove868)]⟩,
     ⟨(blockIndex 21), (blockIndex 91), mark21, mark91, template148, [
       (EN.Certificate.SharedKeys.v18037, maskMove223), (EN.Certificate.SharedKeys.v19003,
       maskMove868)]⟩,
     ⟨(blockIndex 21), (blockIndex 92), mark21, mark92, template148, [
       (EN.Certificate.SharedKeys.v18042, maskMove223), (EN.Certificate.SharedKeys.v19007,
       maskMove868)]⟩,
     ⟨(blockIndex 21), (blockIndex 93), mark21, mark93, template148, [
       (EN.Certificate.SharedKeys.v18031, maskMove223), (EN.Certificate.SharedKeys.v18992,
       maskMove868)]⟩,
     ⟨(blockIndex 21), (blockIndex 94), mark21, mark94, template148, [
       (EN.Certificate.SharedKeys.v18046, maskMove223), (EN.Certificate.SharedKeys.v19016,
       maskMove867)]⟩,
     ⟨(blockIndex 21), (blockIndex 95), mark21, mark95, template148, [
       (EN.Certificate.SharedKeys.v18050, maskMove223), (EN.Certificate.SharedKeys.v19012,
       maskMove867)]⟩,
     ⟨(blockIndex 21), (blockIndex 96), mark21, mark96, template148, [
       (EN.Certificate.SharedKeys.v18051, maskMove223), (EN.Certificate.SharedKeys.v19014,
       maskMove868)]⟩,
     ⟨(blockIndex 21), (blockIndex 97), mark21, mark97, template149, [
       (EN.Certificate.SharedKeys.v18022, maskMove230), (EN.Certificate.SharedKeys.v19441,
       maskMove875)]⟩,
     ⟨(blockIndex 21), (blockIndex 98), mark21, mark98, template149, [
       (EN.Certificate.SharedKeys.v18041, maskMove230), (EN.Certificate.SharedKeys.v19447,
       maskMove875)]⟩,
     ⟨(blockIndex 21), (blockIndex 99), mark21, mark99, template149, [
       (EN.Certificate.SharedKeys.v18042, maskMove230), (EN.Certificate.SharedKeys.v19452,
       maskMove875)]⟩,
     ⟨(blockIndex 21), (blockIndex 100), mark21, mark100, template149, [
       (EN.Certificate.SharedKeys.v18035, maskMove230), (EN.Certificate.SharedKeys.v19465,
       maskMove874)]⟩,
     ⟨(blockIndex 21), (blockIndex 101), mark21, mark101, template149, [
       (EN.Certificate.SharedKeys.v18029, maskMove230), (EN.Certificate.SharedKeys.v19456,
       maskMove875)]⟩,
     ⟨(blockIndex 21), (blockIndex 102), mark21, mark102, template149, [
       (EN.Certificate.SharedKeys.v18044, maskMove230), (EN.Certificate.SharedKeys.v19461,
       maskMove874)]⟩,
     ⟨(blockIndex 21), (blockIndex 103), mark21, mark103, template149, [
       (EN.Certificate.SharedKeys.v18043, maskMove230), (EN.Certificate.SharedKeys.v19463,
       maskMove875)]⟩,
     ⟨(blockIndex 21), (blockIndex 104), mark21, mark104, template150, [
       (EN.Certificate.SharedKeys.v18409, maskMove233), (EN.Certificate.SharedKeys.v19480,
       maskMove878)]⟩,
     ⟨(blockIndex 21), (blockIndex 105), mark21, mark105, template150, [
       (EN.Certificate.SharedKeys.v18422, maskMove232), (EN.Certificate.SharedKeys.v19486,
       maskMove878)]⟩,
     ⟨(blockIndex 21), (blockIndex 106), mark21, mark106, template150, [
       (EN.Certificate.SharedKeys.v18426, maskMove232), (EN.Certificate.SharedKeys.v19491,
       maskMove878)]⟩,
     ⟨(blockIndex 21), (blockIndex 107), mark21, mark107, template150, [
       (EN.Certificate.SharedKeys.v18416, maskMove232), (EN.Certificate.SharedKeys.v19473,
       maskMove878)]⟩,
     ⟨(blockIndex 21), (blockIndex 108), mark21, mark108, template150, [
       (EN.Certificate.SharedKeys.v18420, maskMove233), (EN.Certificate.SharedKeys.v19504,
       maskMove877)]⟩,
     ⟨(blockIndex 21), (blockIndex 109), mark21, mark109, template150, [
       (EN.Certificate.SharedKeys.v18413, maskMove233), (EN.Certificate.SharedKeys.v19495,
       maskMove878)]⟩] (by checked_rfl)

end Representatives2656

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives2688


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 110), mark21, mark110, template150, [
      (EN.Certificate.SharedKeys.v18428, maskMove233), (EN.Certificate.SharedKeys.v19500,
      maskMove877)]⟩,
     ⟨(blockIndex 21), (blockIndex 111), mark21, mark111, template150, [
       (EN.Certificate.SharedKeys.v18427, maskMove233), (EN.Certificate.SharedKeys.v19502,
       maskMove878)]⟩,
     ⟨(blockIndex 21), (blockIndex 168), mark21, mark168, template151, [
       (EN.Certificate.SharedKeys.v17654, maskMove456), (EN.Certificate.SharedKeys.v18963,
       maskMove1095)]⟩,
     ⟨(blockIndex 21), (blockIndex 169), mark21, mark169, template151, [
       (EN.Certificate.SharedKeys.v17659, maskMove456), (EN.Certificate.SharedKeys.v18972,
       maskMove1095)]⟩,
     ⟨(blockIndex 21), (blockIndex 171), mark21, mark171, template151, [
       (EN.Certificate.SharedKeys.v17658, maskMove455), (EN.Certificate.SharedKeys.v18969,
       maskMove1095)]⟩,
     ⟨(blockIndex 21), (blockIndex 172), mark21, mark172, template151, [
       (EN.Certificate.SharedKeys.v17660, maskMove456), (EN.Certificate.SharedKeys.v18970,
       maskMove1095)]⟩,
     ⟨(blockIndex 21), (blockIndex 174), mark21, mark174, template152, [
       (EN.Certificate.SharedKeys.v17733, maskMove459), (EN.Certificate.SharedKeys.v19436,
       maskMove1098)]⟩,
     ⟨(blockIndex 21), (blockIndex 175), mark21, mark175, template152, [
       (EN.Certificate.SharedKeys.v17740, maskMove459), (EN.Certificate.SharedKeys.v19447,
       maskMove1098)]⟩,
     ⟨(blockIndex 21), (blockIndex 177), mark21, mark177, template152, [
       (EN.Certificate.SharedKeys.v17739, maskMove459), (EN.Certificate.SharedKeys.v19444,
       maskMove1098)]⟩,
     ⟨(blockIndex 21), (blockIndex 178), mark21, mark178, template152, [
       (EN.Certificate.SharedKeys.v17738, maskMove458), (EN.Certificate.SharedKeys.v19443,
       maskMove1098)]⟩,
     ⟨(blockIndex 21), (blockIndex 179), mark21, mark179, template152, [
       (EN.Certificate.SharedKeys.v17741, maskMove459), (EN.Certificate.SharedKeys.v19445,
       maskMove1098)]⟩,
     ⟨(blockIndex 21), (blockIndex 181), mark21, mark181, template153, [
       (EN.Certificate.SharedKeys.v17669, maskMove464), (EN.Certificate.SharedKeys.v18994,
       maskMove1111)]⟩,
     ⟨(blockIndex 21), (blockIndex 182), mark21, mark182, template153, [
       (EN.Certificate.SharedKeys.v17674, maskMove464), (EN.Certificate.SharedKeys.v19003,
       maskMove1111)]⟩,
     ⟨(blockIndex 21), (blockIndex 184), mark21, mark184, template153, [
       (EN.Certificate.SharedKeys.v17673, maskMove463), (EN.Certificate.SharedKeys.v19000,
       maskMove1111)]⟩,
     ⟨(blockIndex 21), (blockIndex 185), mark21, mark185, template153, [
       (EN.Certificate.SharedKeys.v17669, maskMove466), (EN.Certificate.SharedKeys.v18988,
       maskMove1111)]⟩,
     ⟨(blockIndex 21), (blockIndex 186), mark21, mark186, template153, [
       (EN.Certificate.SharedKeys.v17674, maskMove466), (EN.Certificate.SharedKeys.v19001,
       maskMove1111)]⟩,
     ⟨(blockIndex 21), (blockIndex 188), mark21, mark188, template154, [
       (EN.Certificate.SharedKeys.v17753, maskMove469), (EN.Certificate.SharedKeys.v19475,
       maskMove1115)]⟩,
     ⟨(blockIndex 21), (blockIndex 189), mark21, mark189, template154, [
       (EN.Certificate.SharedKeys.v17760, maskMove469), (EN.Certificate.SharedKeys.v19486,
       maskMove1115)]⟩,
     ⟨(blockIndex 21), (blockIndex 191), mark21, mark191, template154, [
       (EN.Certificate.SharedKeys.v17759, maskMove469), (EN.Certificate.SharedKeys.v19483,
       maskMove1115)]⟩,
     ⟨(blockIndex 21), (blockIndex 192), mark21, mark192, template154, [
       (EN.Certificate.SharedKeys.v17758, maskMove468), (EN.Certificate.SharedKeys.v19482,
       maskMove1115)]⟩,
     ⟨(blockIndex 21), (blockIndex 193), mark21, mark193, template154, [
       (EN.Certificate.SharedKeys.v17753, maskMove471), (EN.Certificate.SharedKeys.v19468,
       maskMove1115)]⟩,
     ⟨(blockIndex 21), (blockIndex 194), mark21, mark194, template154, [
       (EN.Certificate.SharedKeys.v17760, maskMove471), (EN.Certificate.SharedKeys.v19484,
       maskMove1115)]⟩,
     ⟨(blockIndex 21), (blockIndex 196), mark21, mark196, template155, [
       (EN.Certificate.SharedKeys.v18964, maskMove507), (EN.Certificate.SharedKeys.v19948,
       maskMove1170)]⟩,
     ⟨(blockIndex 21), (blockIndex 197), mark21, mark197, template155, [
       (EN.Certificate.SharedKeys.v18976, maskMove507), (EN.Certificate.SharedKeys.v19951,
       maskMove1166)]⟩,
     ⟨(blockIndex 21), (blockIndex 199), mark21, mark199, template155, [
       (EN.Certificate.SharedKeys.v18969, maskMove507), (EN.Certificate.SharedKeys.v19950,
       maskMove1167)]⟩,
     ⟨(blockIndex 21), (blockIndex 200), mark21, mark200, template155, [
       (EN.Certificate.SharedKeys.v18975, maskMove507), (EN.Certificate.SharedKeys.v19946,
       maskMove1165)]⟩,
     ⟨(blockIndex 21), (blockIndex 201), mark21, mark201, template155, [
       (EN.Certificate.SharedKeys.v18974, maskMove507), (EN.Certificate.SharedKeys.v19944,
       maskMove1169)]⟩,
     ⟨(blockIndex 21), (blockIndex 203), mark21, mark203, template156, [
       (EN.Certificate.SharedKeys.v19437, maskMove510), (EN.Certificate.SharedKeys.v19973,
       maskMove1175)]⟩,
     ⟨(blockIndex 21), (blockIndex 204), mark21, mark204, template156, [
       (EN.Certificate.SharedKeys.v19452, maskMove510), (EN.Certificate.SharedKeys.v19976,
       maskMove1175)]⟩,
     ⟨(blockIndex 21), (blockIndex 206), mark21, mark206, template156, [
       (EN.Certificate.SharedKeys.v19449, maskMove510), (EN.Certificate.SharedKeys.v19957,
       maskMove1175)]⟩,
     ⟨(blockIndex 21), (blockIndex 207), mark21, mark207, template156, [
       (EN.Certificate.SharedKeys.v19443, maskMove510), (EN.Certificate.SharedKeys.v19978,
       maskMove1173)]⟩,
     ⟨(blockIndex 21), (blockIndex 208), mark21, mark208, template156, [
       (EN.Certificate.SharedKeys.v19451, maskMove510), (EN.Certificate.SharedKeys.v19964,
       maskMove1173)]⟩] (by checked_rfl)

end Representatives2688

namespace Representatives2720


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 209), mark21, mark209, template156, [
      (EN.Certificate.SharedKeys.v19450, maskMove510), (EN.Certificate.SharedKeys.v19970,
      maskMove1175)]⟩,
     ⟨(blockIndex 21), (blockIndex 211), mark21, mark211, template157, [
       (EN.Certificate.SharedKeys.v18995, maskMove515), (EN.Certificate.SharedKeys.v19972,
       maskMove1188)]⟩,
     ⟨(blockIndex 21), (blockIndex 212), mark21, mark212, template157, [
       (EN.Certificate.SharedKeys.v19007, maskMove515), (EN.Certificate.SharedKeys.v19976,
       maskMove1188)]⟩,
     ⟨(blockIndex 21), (blockIndex 214), mark21, mark214, template157, [
       (EN.Certificate.SharedKeys.v19000, maskMove515), (EN.Certificate.SharedKeys.v19975,
       maskMove1186)]⟩,
     ⟨(blockIndex 21), (blockIndex 215), mark21, mark215, template157, [
       (EN.Certificate.SharedKeys.v18989, maskMove515), (EN.Certificate.SharedKeys.v19956,
       maskMove1188)]⟩,
     ⟨(blockIndex 21), (blockIndex 216), mark21, mark216, template157, [
       (EN.Certificate.SharedKeys.v19006, maskMove515), (EN.Certificate.SharedKeys.v19969,
       maskMove1186)]⟩,
     ⟨(blockIndex 21), (blockIndex 217), mark21, mark217, template157, [
       (EN.Certificate.SharedKeys.v19005, maskMove515), (EN.Certificate.SharedKeys.v19962,
       maskMove1188)]⟩,
     ⟨(blockIndex 21), (blockIndex 219), mark21, mark219, template158, [
       (EN.Certificate.SharedKeys.v19476, maskMove519), (EN.Certificate.SharedKeys.v19994,
       maskMove1196)]⟩,
     ⟨(blockIndex 21), (blockIndex 220), mark21, mark220, template158, [
       (EN.Certificate.SharedKeys.v19491, maskMove519), (EN.Certificate.SharedKeys.v19997,
       maskMove1192)]⟩,
     ⟨(blockIndex 21), (blockIndex 222), mark21, mark222, template158, [
       (EN.Certificate.SharedKeys.v19488, maskMove519), (EN.Certificate.SharedKeys.v19985,
       maskMove1192)]⟩,
     ⟨(blockIndex 21), (blockIndex 223), mark21, mark223, template158, [
       (EN.Certificate.SharedKeys.v19482, maskMove519), (EN.Certificate.SharedKeys.v19996,
       maskMove1193)]⟩,
     ⟨(blockIndex 21), (blockIndex 224), mark21, mark224, template158, [
       (EN.Certificate.SharedKeys.v19469, maskMove519), (EN.Certificate.SharedKeys.v19984,
       maskMove1196)]⟩,
     ⟨(blockIndex 21), (blockIndex 225), mark21, mark225, template158, [
       (EN.Certificate.SharedKeys.v19490, maskMove519), (EN.Certificate.SharedKeys.v19992,
       maskMove1191)]⟩,
     ⟨(blockIndex 21), (blockIndex 226), mark21, mark226, template158, [
       (EN.Certificate.SharedKeys.v19489, maskMove519), (EN.Certificate.SharedKeys.v19990,
       maskMove1195)]⟩,
     ⟨(blockIndex 22), (blockIndex 22), mark22, mark22, template177, [
       (EN.Certificate.SharedKeys.v16046, maskMove101), (EN.Certificate.SharedKeys.v16485,
       maskMove765)]⟩,
     ⟨(blockIndex 22), (blockIndex 23), mark22, mark23, template177, [
       (EN.Certificate.SharedKeys.v16048, maskMove101), (EN.Certificate.SharedKeys.v16487,
       maskMove765)]⟩,
     ⟨(blockIndex 22), (blockIndex 25), mark22, mark25, template177, [
       (EN.Certificate.SharedKeys.v16047, maskMove102), (EN.Certificate.SharedKeys.v16486,
       maskMove766)]⟩,
     ⟨(blockIndex 22), (blockIndex 26), mark22, mark26, template177, [
       (EN.Certificate.SharedKeys.v16050, maskMove101), (EN.Certificate.SharedKeys.v16489,
       maskMove765)]⟩,
     ⟨(blockIndex 22), (blockIndex 27), mark22, mark27, template177, [
       (EN.Certificate.SharedKeys.v16049, maskMove102), (EN.Certificate.SharedKeys.v16488,
       maskMove766)]⟩,
     ⟨(blockIndex 22), (blockIndex 28), mark22, mark28, template178, [
       (EN.Certificate.SharedKeys.v03969, maskMove16)]⟩,
     ⟨(blockIndex 22), (blockIndex 29), mark22, mark29, template179, [
       (EN.Certificate.SharedKeys.v16282, maskMove112), (EN.Certificate.SharedKeys.v17679,
       maskMove772)]⟩,
     ⟨(blockIndex 22), (blockIndex 30), mark22, mark30, template178, [
       (EN.Certificate.SharedKeys.v03982, maskMove16)]⟩,
     ⟨(blockIndex 22), (blockIndex 31), mark22, mark31, template179, [
       (EN.Certificate.SharedKeys.v16284, maskMove112), (EN.Certificate.SharedKeys.v17681,
       maskMove772)]⟩,
     ⟨(blockIndex 22), (blockIndex 34), mark22, mark34, template178, [
       (EN.Certificate.SharedKeys.v03994, maskMove16)]⟩,
     ⟨(blockIndex 22), (blockIndex 35), mark22, mark35, template179, [
       (EN.Certificate.SharedKeys.v16285, maskMove112), (EN.Certificate.SharedKeys.v17683,
       maskMove772)]⟩,
     ⟨(blockIndex 22), (blockIndex 36), mark22, mark36, template179, [
       (EN.Certificate.SharedKeys.v16286, maskMove112), (EN.Certificate.SharedKeys.v17685,
       maskMove772)]⟩,
     ⟨(blockIndex 22), (blockIndex 37), mark22, mark37, template180, [
       (EN.Certificate.SharedKeys.v16347, maskMove114), (EN.Certificate.SharedKeys.v17698,
       maskMove778)]⟩,
     ⟨(blockIndex 22), (blockIndex 38), mark22, mark38, template180, [
       (EN.Certificate.SharedKeys.v16350, maskMove114), (EN.Certificate.SharedKeys.v17701,
       maskMove778)]⟩,
     ⟨(blockIndex 22), (blockIndex 40), mark22, mark40, template180, [
       (EN.Certificate.SharedKeys.v16348, maskMove114), (EN.Certificate.SharedKeys.v17699,
       maskMove778)]⟩,
     ⟨(blockIndex 22), (blockIndex 41), mark22, mark41, template180, [
       (EN.Certificate.SharedKeys.v16351, maskMove114), (EN.Certificate.SharedKeys.v17703,
       maskMove778)]⟩,
     ⟨(blockIndex 22), (blockIndex 42), mark22, mark42, template180, [
       (EN.Certificate.SharedKeys.v16353, maskMove114), (EN.Certificate.SharedKeys.v17705,
       maskMove778)]⟩,
     ⟨(blockIndex 22), (blockIndex 43), mark22, mark43, template181, [
       (EN.Certificate.SharedKeys.v16527, maskMove127), (EN.Certificate.SharedKeys.v17786,
       maskMove784)]⟩] (by checked_rfl)

end Representatives2720

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives2752


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 44), mark22, mark44, template181, [
      (EN.Certificate.SharedKeys.v16529, maskMove127), (EN.Certificate.SharedKeys.v17788,
      maskMove784)]⟩,
     ⟨(blockIndex 22), (blockIndex 46), mark22, mark46, template181, [
       (EN.Certificate.SharedKeys.v16530, maskMove127), (EN.Certificate.SharedKeys.v17791,
       maskMove784)]⟩,
     ⟨(blockIndex 22), (blockIndex 47), mark22, mark47, template181, [
       (EN.Certificate.SharedKeys.v16530, maskMove128), (EN.Certificate.SharedKeys.v17789,
       maskMove784)]⟩,
     ⟨(blockIndex 22), (blockIndex 48), mark22, mark48, template181, [
       (EN.Certificate.SharedKeys.v16532, maskMove127), (EN.Certificate.SharedKeys.v17793,
       maskMove784)]⟩,
     ⟨(blockIndex 22), (blockIndex 49), mark22, mark49, template182, [
       (EN.Certificate.SharedKeys.v16579, maskMove130), (EN.Certificate.SharedKeys.v17823,
       maskMove789)]⟩,
     ⟨(blockIndex 22), (blockIndex 50), mark22, mark50, template182, [
       (EN.Certificate.SharedKeys.v16582, maskMove130), (EN.Certificate.SharedKeys.v17826,
       maskMove789)]⟩,
     ⟨(blockIndex 22), (blockIndex 52), mark22, mark52, template182, [
       (EN.Certificate.SharedKeys.v16580, maskMove130), (EN.Certificate.SharedKeys.v17824,
       maskMove789)]⟩,
     ⟨(blockIndex 22), (blockIndex 53), mark22, mark53, template182, [
       (EN.Certificate.SharedKeys.v16584, maskMove130), (EN.Certificate.SharedKeys.v17829,
       maskMove789)]⟩,
     ⟨(blockIndex 22), (blockIndex 54), mark22, mark54, template182, [
       (EN.Certificate.SharedKeys.v16583, maskMove130), (EN.Certificate.SharedKeys.v17827,
       maskMove789)]⟩,
     ⟨(blockIndex 22), (blockIndex 55), mark22, mark55, template182, [
       (EN.Certificate.SharedKeys.v16586, maskMove130), (EN.Certificate.SharedKeys.v17831,
       maskMove789)]⟩,
     ⟨(blockIndex 22), (blockIndex 56), mark22, mark56, template183, [
       (EN.Certificate.SharedKeys.v03968, maskMove17)]⟩,
     ⟨(blockIndex 22), (blockIndex 57), mark22, mark57, template184, [
       (EN.Certificate.SharedKeys.v16694, maskMove164), (EN.Certificate.SharedKeys.v18083,
       maskMove826)]⟩,
     ⟨(blockIndex 22), (blockIndex 58), mark22, mark58, template183, [
       (EN.Certificate.SharedKeys.v03981, maskMove16)]⟩,
     ⟨(blockIndex 22), (blockIndex 59), mark22, mark59, template184, [
       (EN.Certificate.SharedKeys.v16695, maskMove164), (EN.Certificate.SharedKeys.v18085,
       maskMove826)]⟩,
     ⟨(blockIndex 22), (blockIndex 60), mark22, mark60, template183, [
       (EN.Certificate.SharedKeys.v03980, maskMove17)]⟩,
     ⟨(blockIndex 22), (blockIndex 61), mark22, mark61, template184, [
       (EN.Certificate.SharedKeys.v16697, maskMove164), (EN.Certificate.SharedKeys.v18086,
       maskMove826)]⟩,
     ⟨(blockIndex 22), (blockIndex 62), mark22, mark62, template183, [
       (EN.Certificate.SharedKeys.v03993, maskMove17)]⟩,
     ⟨(blockIndex 22), (blockIndex 63), mark22, mark63, template184, [
       (EN.Certificate.SharedKeys.v16699, maskMove164), (EN.Certificate.SharedKeys.v18088,
       maskMove826)]⟩,
     ⟨(blockIndex 22), (blockIndex 64), mark22, mark64, template184, [
       (EN.Certificate.SharedKeys.v16700, maskMove164), (EN.Certificate.SharedKeys.v18090,
       maskMove826)]⟩,
     ⟨(blockIndex 22), (blockIndex 65), mark22, mark65, template185, [
       (EN.Certificate.SharedKeys.v16744, maskMove169), (EN.Certificate.SharedKeys.v18155,
       maskMove828)]⟩,
     ⟨(blockIndex 22), (blockIndex 66), mark22, mark66, template185, [
       (EN.Certificate.SharedKeys.v16745, maskMove169), (EN.Certificate.SharedKeys.v18158,
       maskMove828)]⟩,
     ⟨(blockIndex 22), (blockIndex 67), mark22, mark67, template185, [
       (EN.Certificate.SharedKeys.v16747, maskMove169), (EN.Certificate.SharedKeys.v18159,
       maskMove828)]⟩,
     ⟨(blockIndex 22), (blockIndex 68), mark22, mark68, template185, [
       (EN.Certificate.SharedKeys.v16745, maskMove170), (EN.Certificate.SharedKeys.v18156,
       maskMove828)]⟩,
     ⟨(blockIndex 22), (blockIndex 69), mark22, mark69, template185, [
       (EN.Certificate.SharedKeys.v16749, maskMove169), (EN.Certificate.SharedKeys.v18161,
       maskMove828)]⟩,
     ⟨(blockIndex 22), (blockIndex 70), mark22, mark70, template185, [
       (EN.Certificate.SharedKeys.v16750, maskMove169), (EN.Certificate.SharedKeys.v18163,
       maskMove828)]⟩,
     ⟨(blockIndex 22), (blockIndex 71), mark22, mark71, template186, [
       (EN.Certificate.SharedKeys.v16912, maskMove177), (EN.Certificate.SharedKeys.v18467,
       maskMove834)]⟩,
     ⟨(blockIndex 22), (blockIndex 72), mark22, mark72, template186, [
       (EN.Certificate.SharedKeys.v16913, maskMove177), (EN.Certificate.SharedKeys.v18469,
       maskMove834)]⟩,
     ⟨(blockIndex 22), (blockIndex 73), mark22, mark73, template186, [
       (EN.Certificate.SharedKeys.v16915, maskMove177), (EN.Certificate.SharedKeys.v18470,
       maskMove834)]⟩,
     ⟨(blockIndex 22), (blockIndex 74), mark22, mark74, template186, [
       (EN.Certificate.SharedKeys.v16915, maskMove178), (EN.Certificate.SharedKeys.v18473,
       maskMove834)]⟩,
     ⟨(blockIndex 22), (blockIndex 75), mark22, mark75, template186, [
       (EN.Certificate.SharedKeys.v16913, maskMove178), (EN.Certificate.SharedKeys.v18471,
       maskMove834)]⟩,
     ⟨(blockIndex 22), (blockIndex 76), mark22, mark76, template186, [
       (EN.Certificate.SharedKeys.v16916, maskMove177), (EN.Certificate.SharedKeys.v18475,
       maskMove834)]⟩,
     ⟨(blockIndex 22), (blockIndex 77), mark22, mark77, template187, [
       (EN.Certificate.SharedKeys.v16969, maskMove181), (EN.Certificate.SharedKeys.v18557,
       maskMove837)]⟩] (by checked_rfl)

end Representatives2752

namespace Representatives2784


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 78), mark22, mark78, template187, [
      (EN.Certificate.SharedKeys.v16971, maskMove181), (EN.Certificate.SharedKeys.v18560,
      maskMove837)]⟩,
     ⟨(blockIndex 22), (blockIndex 79), mark22, mark79, template187, [
       (EN.Certificate.SharedKeys.v16973, maskMove181), (EN.Certificate.SharedKeys.v18561,
       maskMove837)]⟩,
     ⟨(blockIndex 22), (blockIndex 80), mark22, mark80, template187, [
       (EN.Certificate.SharedKeys.v16970, maskMove181), (EN.Certificate.SharedKeys.v18558,
       maskMove837)]⟩,
     ⟨(blockIndex 22), (blockIndex 81), mark22, mark81, template187, [
       (EN.Certificate.SharedKeys.v16976, maskMove181), (EN.Certificate.SharedKeys.v18564,
       maskMove837)]⟩,
     ⟨(blockIndex 22), (blockIndex 82), mark22, mark82, template187, [
       (EN.Certificate.SharedKeys.v16974, maskMove181), (EN.Certificate.SharedKeys.v18562,
       maskMove837)]⟩,
     ⟨(blockIndex 22), (blockIndex 83), mark22, mark83, template187, [
       (EN.Certificate.SharedKeys.v16977, maskMove181), (EN.Certificate.SharedKeys.v18566,
       maskMove837)]⟩,
     ⟨(blockIndex 22), (blockIndex 84), mark22, mark84, template188, [
       (EN.Certificate.SharedKeys.v18216, maskMove222), (EN.Certificate.SharedKeys.v19098,
       maskMove866)]⟩,
     ⟨(blockIndex 22), (blockIndex 85), mark22, mark85, template188, [
       (EN.Certificate.SharedKeys.v18217, maskMove222), (EN.Certificate.SharedKeys.v19100,
       maskMove866)]⟩,
     ⟨(blockIndex 22), (blockIndex 86), mark22, mark86, template188, [
       (EN.Certificate.SharedKeys.v18219, maskMove222), (EN.Certificate.SharedKeys.v19101,
       maskMove866)]⟩,
     ⟨(blockIndex 22), (blockIndex 87), mark22, mark87, template188, [
       (EN.Certificate.SharedKeys.v18220, maskMove222), (EN.Certificate.SharedKeys.v19106,
       maskMove866)]⟩,
     ⟨(blockIndex 22), (blockIndex 88), mark22, mark88, template188, [
       (EN.Certificate.SharedKeys.v18222, maskMove222), (EN.Certificate.SharedKeys.v19103,
       maskMove866)]⟩,
     ⟨(blockIndex 22), (blockIndex 89), mark22, mark89, template188, [
       (EN.Certificate.SharedKeys.v18223, maskMove222), (EN.Certificate.SharedKeys.v19104,
       maskMove866)]⟩,
     ⟨(blockIndex 22), (blockIndex 90), mark22, mark90, template189, [
       (EN.Certificate.SharedKeys.v18252, maskMove224), (EN.Certificate.SharedKeys.v19153,
       maskMove869)]⟩,
     ⟨(blockIndex 22), (blockIndex 91), mark22, mark91, template189, [
       (EN.Certificate.SharedKeys.v18254, maskMove224), (EN.Certificate.SharedKeys.v19155,
       maskMove869)]⟩,
     ⟨(blockIndex 22), (blockIndex 92), mark22, mark92, template189, [
       (EN.Certificate.SharedKeys.v18256, maskMove224), (EN.Certificate.SharedKeys.v19156,
       maskMove869)]⟩,
     ⟨(blockIndex 22), (blockIndex 93), mark22, mark93, template189, [
       (EN.Certificate.SharedKeys.v18253, maskMove224), (EN.Certificate.SharedKeys.v19144,
       maskMove869)]⟩,
     ⟨(blockIndex 22), (blockIndex 94), mark22, mark94, template189, [
       (EN.Certificate.SharedKeys.v18257, maskMove224), (EN.Certificate.SharedKeys.v19161,
       maskMove869)]⟩,
     ⟨(blockIndex 22), (blockIndex 95), mark22, mark95, template189, [
       (EN.Certificate.SharedKeys.v18259, maskMove224), (EN.Certificate.SharedKeys.v19158,
       maskMove869)]⟩,
     ⟨(blockIndex 22), (blockIndex 96), mark22, mark96, template189, [
       (EN.Certificate.SharedKeys.v18260, maskMove224), (EN.Certificate.SharedKeys.v19159,
       maskMove869)]⟩,
     ⟨(blockIndex 22), (blockIndex 97), mark22, mark97, template190, [
       (EN.Certificate.SharedKeys.v18633, maskMove231), (EN.Certificate.SharedKeys.v19605,
       maskMove876)]⟩,
     ⟨(blockIndex 22), (blockIndex 98), mark22, mark98, template190, [
       (EN.Certificate.SharedKeys.v18634, maskMove231), (EN.Certificate.SharedKeys.v19607,
       maskMove876)]⟩,
     ⟨(blockIndex 22), (blockIndex 99), mark22, mark99, template190, [
       (EN.Certificate.SharedKeys.v18636, maskMove231), (EN.Certificate.SharedKeys.v19608,
       maskMove876)]⟩,
     ⟨(blockIndex 22), (blockIndex 100), mark22, mark100, template190, [
       (EN.Certificate.SharedKeys.v18638, maskMove231), (EN.Certificate.SharedKeys.v19614,
       maskMove876)]⟩,
     ⟨(blockIndex 22), (blockIndex 101), mark22, mark101, template190, [
       (EN.Certificate.SharedKeys.v18637, maskMove231), (EN.Certificate.SharedKeys.v19609,
       maskMove876)]⟩,
     ⟨(blockIndex 22), (blockIndex 102), mark22, mark102, template190, [
       (EN.Certificate.SharedKeys.v18640, maskMove231), (EN.Certificate.SharedKeys.v19611,
       maskMove876)]⟩,
     ⟨(blockIndex 22), (blockIndex 103), mark22, mark103, template190, [
       (EN.Certificate.SharedKeys.v18641, maskMove231), (EN.Certificate.SharedKeys.v19612,
       maskMove876)]⟩,
     ⟨(blockIndex 22), (blockIndex 104), mark22, mark104, template191, [
       (EN.Certificate.SharedKeys.v18678, maskMove234), (EN.Certificate.SharedKeys.v19671,
       maskMove879)]⟩,
     ⟨(blockIndex 22), (blockIndex 105), mark22, mark105, template191, [
       (EN.Certificate.SharedKeys.v18680, maskMove234), (EN.Certificate.SharedKeys.v19673,
       maskMove879)]⟩,
     ⟨(blockIndex 22), (blockIndex 106), mark22, mark106, template191, [
       (EN.Certificate.SharedKeys.v18682, maskMove234), (EN.Certificate.SharedKeys.v19674,
       maskMove879)]⟩,
     ⟨(blockIndex 22), (blockIndex 107), mark22, mark107, template191, [
       (EN.Certificate.SharedKeys.v18679, maskMove234), (EN.Certificate.SharedKeys.v19661,
       maskMove879)]⟩,
     ⟨(blockIndex 22), (blockIndex 108), mark22, mark108, template191, [
       (EN.Certificate.SharedKeys.v18684, maskMove234), (EN.Certificate.SharedKeys.v19680,
       maskMove879)]⟩,
     ⟨(blockIndex 22), (blockIndex 109), mark22, mark109, template191, [
       (EN.Certificate.SharedKeys.v18683, maskMove234), (EN.Certificate.SharedKeys.v19675,
       maskMove879)]⟩] (by checked_rfl)

end Representatives2784

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives2816


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 110), mark22, mark110, template191, [
      (EN.Certificate.SharedKeys.v18686, maskMove234), (EN.Certificate.SharedKeys.v19677,
      maskMove879)]⟩,
     ⟨(blockIndex 22), (blockIndex 111), mark22, mark111, template191, [
       (EN.Certificate.SharedKeys.v18687, maskMove234), (EN.Certificate.SharedKeys.v19678,
       maskMove879)]⟩,
     ⟨(blockIndex 22), (blockIndex 168), mark22, mark168, template192, [
       (EN.Certificate.SharedKeys.v18938, maskMove457), (EN.Certificate.SharedKeys.v20033,
       maskMove1097)]⟩,
     ⟨(blockIndex 22), (blockIndex 169), mark22, mark169, template192, [
       (EN.Certificate.SharedKeys.v18941, maskMove457), (EN.Certificate.SharedKeys.v20035,
       maskMove1097)]⟩,
     ⟨(blockIndex 22), (blockIndex 171), mark22, mark171, template192, [
       (EN.Certificate.SharedKeys.v18940, maskMove457), (EN.Certificate.SharedKeys.v20039,
       maskMove1097)]⟩,
     ⟨(blockIndex 22), (blockIndex 172), mark22, mark172, template192, [
       (EN.Certificate.SharedKeys.v18943, maskMove457), (EN.Certificate.SharedKeys.v20037,
       maskMove1097)]⟩,
     ⟨(blockIndex 22), (blockIndex 174), mark22, mark174, template193, [
       (EN.Certificate.SharedKeys.v19404, maskMove460), (EN.Certificate.SharedKeys.v20072,
       maskMove1100)]⟩,
     ⟨(blockIndex 22), (blockIndex 175), mark22, mark175, template193, [
       (EN.Certificate.SharedKeys.v19408, maskMove460), (EN.Certificate.SharedKeys.v20074,
       maskMove1100)]⟩,
     ⟨(blockIndex 22), (blockIndex 177), mark22, mark177, template193, [
       (EN.Certificate.SharedKeys.v19407, maskMove460), (EN.Certificate.SharedKeys.v20065,
       maskMove1100)]⟩,
     ⟨(blockIndex 22), (blockIndex 178), mark22, mark178, template193, [
       (EN.Certificate.SharedKeys.v19406, maskMove460), (EN.Certificate.SharedKeys.v20078,
       maskMove1100)]⟩,
     ⟨(blockIndex 22), (blockIndex 179), mark22, mark179, template193, [
       (EN.Certificate.SharedKeys.v19410, maskMove460), (EN.Certificate.SharedKeys.v20076,
       maskMove1100)]⟩,
     ⟨(blockIndex 22), (blockIndex 181), mark22, mark181, template194, [
       (EN.Certificate.SharedKeys.v18986, maskMove467), (EN.Certificate.SharedKeys.v20362,
       maskMove1113)]⟩,
     ⟨(blockIndex 22), (blockIndex 182), mark22, mark182, template194, [
       (EN.Certificate.SharedKeys.v18990, maskMove467), (EN.Certificate.SharedKeys.v20364,
       maskMove1113)]⟩,
     ⟨(blockIndex 22), (blockIndex 184), mark22, mark184, template194, [
       (EN.Certificate.SharedKeys.v18989, maskMove467), (EN.Certificate.SharedKeys.v20369,
       maskMove1113)]⟩,
     ⟨(blockIndex 22), (blockIndex 185), mark22, mark185, template194, [
       (EN.Certificate.SharedKeys.v18987, maskMove467), (EN.Certificate.SharedKeys.v20365,
       maskMove1113)]⟩,
     ⟨(blockIndex 22), (blockIndex 186), mark22, mark186, template194, [
       (EN.Certificate.SharedKeys.v18992, maskMove467), (EN.Certificate.SharedKeys.v20367,
       maskMove1113)]⟩,
     ⟨(blockIndex 22), (blockIndex 188), mark22, mark188, template195, [
       (EN.Certificate.SharedKeys.v19466, maskMove472), (EN.Certificate.SharedKeys.v20391,
       maskMove1117)]⟩,
     ⟨(blockIndex 22), (blockIndex 189), mark22, mark189, template195, [
       (EN.Certificate.SharedKeys.v19471, maskMove472), (EN.Certificate.SharedKeys.v20393,
       maskMove1117)]⟩,
     ⟨(blockIndex 22), (blockIndex 191), mark22, mark191, template195, [
       (EN.Certificate.SharedKeys.v19470, maskMove472), (EN.Certificate.SharedKeys.v20386,
       maskMove1117)]⟩,
     ⟨(blockIndex 22), (blockIndex 192), mark22, mark192, template195, [
       (EN.Certificate.SharedKeys.v19469, maskMove472), (EN.Certificate.SharedKeys.v20398,
       maskMove1117)]⟩,
     ⟨(blockIndex 22), (blockIndex 193), mark22, mark193, template195, [
       (EN.Certificate.SharedKeys.v19467, maskMove472), (EN.Certificate.SharedKeys.v20394,
       maskMove1117)]⟩,
     ⟨(blockIndex 22), (blockIndex 194), mark22, mark194, template195, [
       (EN.Certificate.SharedKeys.v19473, maskMove472), (EN.Certificate.SharedKeys.v20396,
       maskMove1117)]⟩,
     ⟨(blockIndex 22), (blockIndex 196), mark22, mark196, template196, [
       (EN.Certificate.SharedKeys.v20135, maskMove509), (EN.Certificate.SharedKeys.v20486,
       maskMove1171)]⟩,
     ⟨(blockIndex 22), (blockIndex 197), mark22, mark197, template196, [
       (EN.Certificate.SharedKeys.v20137, maskMove509), (EN.Certificate.SharedKeys.v20488,
       maskMove1171)]⟩,
     ⟨(blockIndex 22), (blockIndex 199), mark22, mark199, template196, [
       (EN.Certificate.SharedKeys.v20140, maskMove509), (EN.Certificate.SharedKeys.v20490,
       maskMove1171)]⟩,
     ⟨(blockIndex 22), (blockIndex 200), mark22, mark200, template196, [
       (EN.Certificate.SharedKeys.v20138, maskMove509), (EN.Certificate.SharedKeys.v20473,
       maskMove1171)]⟩,
     ⟨(blockIndex 22), (blockIndex 201), mark22, mark201, template196, [
       (EN.Certificate.SharedKeys.v20139, maskMove509), (EN.Certificate.SharedKeys.v20480,
       maskMove1171)]⟩,
     ⟨(blockIndex 22), (blockIndex 203), mark22, mark203, template197, [
       (EN.Certificate.SharedKeys.v20174, maskMove512), (EN.Certificate.SharedKeys.v20534,
       maskMove1176)]⟩,
     ⟨(blockIndex 22), (blockIndex 204), mark22, mark204, template197, [
       (EN.Certificate.SharedKeys.v20176, maskMove512), (EN.Certificate.SharedKeys.v20536,
       maskMove1176)]⟩,
     ⟨(blockIndex 22), (blockIndex 206), mark22, mark206, template197, [
       (EN.Certificate.SharedKeys.v20167, maskMove512), (EN.Certificate.SharedKeys.v20506,
       maskMove1176)]⟩,
     ⟨(blockIndex 22), (blockIndex 207), mark22, mark207, template197, [
       (EN.Certificate.SharedKeys.v20179, maskMove512), (EN.Certificate.SharedKeys.v20538,
       maskMove1176)]⟩,
     ⟨(blockIndex 22), (blockIndex 208), mark22, mark208, template197, [
       (EN.Certificate.SharedKeys.v20177, maskMove512), (EN.Certificate.SharedKeys.v20521,
       maskMove1176)]⟩] (by checked_rfl)

end Representatives2816

namespace Representatives2848


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 209), mark22, mark209, template197, [
      (EN.Certificate.SharedKeys.v20178, maskMove512), (EN.Certificate.SharedKeys.v20528,
      maskMove1176)]⟩,
     ⟨(blockIndex 22), (blockIndex 211), mark22, mark211, template198, [
       (EN.Certificate.SharedKeys.v20414, maskMove517), (EN.Certificate.SharedKeys.v20582,
       maskMove1189)]⟩,
     ⟨(blockIndex 22), (blockIndex 212), mark22, mark212, template198, [
       (EN.Certificate.SharedKeys.v20416, maskMove517), (EN.Certificate.SharedKeys.v20584,
       maskMove1189)]⟩,
     ⟨(blockIndex 22), (blockIndex 214), mark22, mark214, template198, [
       (EN.Certificate.SharedKeys.v20420, maskMove517), (EN.Certificate.SharedKeys.v20586,
       maskMove1189)]⟩,
     ⟨(blockIndex 22), (blockIndex 215), mark22, mark215, template198, [
       (EN.Certificate.SharedKeys.v20417, maskMove517), (EN.Certificate.SharedKeys.v20554,
       maskMove1189)]⟩,
     ⟨(blockIndex 22), (blockIndex 216), mark22, mark216, template198, [
       (EN.Certificate.SharedKeys.v20418, maskMove517), (EN.Certificate.SharedKeys.v20569,
       maskMove1189)]⟩,
     ⟨(blockIndex 22), (blockIndex 217), mark22, mark217, template198, [
       (EN.Certificate.SharedKeys.v20419, maskMove517), (EN.Certificate.SharedKeys.v20576,
       maskMove1189)]⟩,
     ⟨(blockIndex 22), (blockIndex 219), mark22, mark219, template199, [
       (EN.Certificate.SharedKeys.v20441, maskMove521), (EN.Certificate.SharedKeys.v20640,
       maskMove1197)]⟩,
     ⟨(blockIndex 22), (blockIndex 220), mark22, mark220, template199, [
       (EN.Certificate.SharedKeys.v20443, maskMove521), (EN.Certificate.SharedKeys.v20642,
       maskMove1197)]⟩,
     ⟨(blockIndex 22), (blockIndex 222), mark22, mark222, template199, [
       (EN.Certificate.SharedKeys.v20437, maskMove521), (EN.Certificate.SharedKeys.v20603,
       maskMove1197)]⟩,
     ⟨(blockIndex 22), (blockIndex 223), mark22, mark223, template199, [
       (EN.Certificate.SharedKeys.v20447, maskMove521), (EN.Certificate.SharedKeys.v20644,
       maskMove1197)]⟩,
     ⟨(blockIndex 22), (blockIndex 224), mark22, mark224, template199, [
       (EN.Certificate.SharedKeys.v20444, maskMove521), (EN.Certificate.SharedKeys.v20612,
       maskMove1197)]⟩,
     ⟨(blockIndex 22), (blockIndex 225), mark22, mark225, template199, [
       (EN.Certificate.SharedKeys.v20445, maskMove521), (EN.Certificate.SharedKeys.v20627,
       maskMove1197)]⟩,
     ⟨(blockIndex 22), (blockIndex 226), mark22, mark226, template199, [
       (EN.Certificate.SharedKeys.v20446, maskMove521), (EN.Certificate.SharedKeys.v20634,
       maskMove1197)]⟩,
     ⟨(blockIndex 23), (blockIndex 23), mark23, mark23, template177, [
       (EN.Certificate.SharedKeys.v16057, maskMove101), (EN.Certificate.SharedKeys.v16498,
       maskMove765)]⟩,
     ⟨(blockIndex 23), (blockIndex 24), mark23, mark24, template177, [
       (EN.Certificate.SharedKeys.v16058, maskMove101), (EN.Certificate.SharedKeys.v16499,
       maskMove765)]⟩,
     ⟨(blockIndex 23), (blockIndex 25), mark23, mark25, template177, [
       (EN.Certificate.SharedKeys.v16053, maskMove102), (EN.Certificate.SharedKeys.v16493,
       maskMove766)]⟩,
     ⟨(blockIndex 23), (blockIndex 26), mark23, mark26, template177, [
       (EN.Certificate.SharedKeys.v16060, maskMove101), (EN.Certificate.SharedKeys.v16501,
       maskMove765)]⟩,
     ⟨(blockIndex 23), (blockIndex 27), mark23, mark27, template177, [
       (EN.Certificate.SharedKeys.v16059, maskMove102), (EN.Certificate.SharedKeys.v16500,
       maskMove766)]⟩,
     ⟨(blockIndex 23), (blockIndex 28), mark23, mark28, template178, [
       (EN.Certificate.SharedKeys.v03982, maskMove16)]⟩,
     ⟨(blockIndex 23), (blockIndex 29), mark23, mark29, template179, [
       (EN.Certificate.SharedKeys.v16284, maskMove112), (EN.Certificate.SharedKeys.v17681,
       maskMove772)]⟩,
     ⟨(blockIndex 23), (blockIndex 30), mark23, mark30, template178, [
       (EN.Certificate.SharedKeys.v04026, maskMove16)]⟩,
     ⟨(blockIndex 23), (blockIndex 31), mark23, mark31, template179, [
       (EN.Certificate.SharedKeys.v16293, maskMove112), (EN.Certificate.SharedKeys.v17686,
       maskMove772)]⟩,
     ⟨(blockIndex 23), (blockIndex 32), mark23, mark32, template178, [
       (EN.Certificate.SharedKeys.v04032, maskMove16)]⟩,
     ⟨(blockIndex 23), (blockIndex 33), mark23, mark33, template179, [
       (EN.Certificate.SharedKeys.v16294, maskMove112), (EN.Certificate.SharedKeys.v17687,
       maskMove772)]⟩,
     ⟨(blockIndex 23), (blockIndex 34), mark23, mark34, template178, [
       (EN.Certificate.SharedKeys.v04046, maskMove16)]⟩,
     ⟨(blockIndex 23), (blockIndex 35), mark23, mark35, template179, [
       (EN.Certificate.SharedKeys.v16295, maskMove112), (EN.Certificate.SharedKeys.v17689,
       maskMove772)]⟩,
     ⟨(blockIndex 23), (blockIndex 36), mark23, mark36, template179, [
       (EN.Certificate.SharedKeys.v16296, maskMove112), (EN.Certificate.SharedKeys.v17690,
       maskMove772)]⟩,
     ⟨(blockIndex 23), (blockIndex 37), mark23, mark37, template180, [
       (EN.Certificate.SharedKeys.v16350, maskMove114), (EN.Certificate.SharedKeys.v17701,
       maskMove778)]⟩,
     ⟨(blockIndex 23), (blockIndex 38), mark23, mark38, template180, [
       (EN.Certificate.SharedKeys.v16365, maskMove114), (EN.Certificate.SharedKeys.v17710,
       maskMove778)]⟩,
     ⟨(blockIndex 23), (blockIndex 39), mark23, mark39, template180, [
       (EN.Certificate.SharedKeys.v16366, maskMove114), (EN.Certificate.SharedKeys.v17711,
       maskMove778)]⟩,
     ⟨(blockIndex 23), (blockIndex 40), mark23, mark40, template180, [
       (EN.Certificate.SharedKeys.v16356, maskMove114), (EN.Certificate.SharedKeys.v17701,
       maskMove779)]⟩] (by checked_rfl)

end Representatives2848

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives2880


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 41), mark23, mark41, template180, [
      (EN.Certificate.SharedKeys.v16367, maskMove114), (EN.Certificate.SharedKeys.v17713,
      maskMove778)]⟩,
     ⟨(blockIndex 23), (blockIndex 42), mark23, mark42, template180, [
       (EN.Certificate.SharedKeys.v16369, maskMove114), (EN.Certificate.SharedKeys.v17713,
       maskMove779)]⟩,
     ⟨(blockIndex 23), (blockIndex 43), mark23, mark43, template181, [
       (EN.Certificate.SharedKeys.v16529, maskMove127), (EN.Certificate.SharedKeys.v17788,
       maskMove784)]⟩,
     ⟨(blockIndex 23), (blockIndex 44), mark23, mark44, template181, [
       (EN.Certificate.SharedKeys.v16538, maskMove127), (EN.Certificate.SharedKeys.v17801,
       maskMove784)]⟩,
     ⟨(blockIndex 23), (blockIndex 45), mark23, mark45, template181, [
       (EN.Certificate.SharedKeys.v16539, maskMove127), (EN.Certificate.SharedKeys.v17802,
       maskMove784)]⟩,
     ⟨(blockIndex 23), (blockIndex 46), mark23, mark46, template181, [
       (EN.Certificate.SharedKeys.v16540, maskMove127), (EN.Certificate.SharedKeys.v17805,
       maskMove784)]⟩,
     ⟨(blockIndex 23), (blockIndex 47), mark23, mark47, template181, [
       (EN.Certificate.SharedKeys.v16540, maskMove128), (EN.Certificate.SharedKeys.v17803,
       maskMove784)]⟩,
     ⟨(blockIndex 23), (blockIndex 48), mark23, mark48, template181, [
       (EN.Certificate.SharedKeys.v16542, maskMove127), (EN.Certificate.SharedKeys.v17807,
       maskMove784)]⟩,
     ⟨(blockIndex 23), (blockIndex 49), mark23, mark49, template182, [
       (EN.Certificate.SharedKeys.v16582, maskMove130), (EN.Certificate.SharedKeys.v17826,
       maskMove789)]⟩,
     ⟨(blockIndex 23), (blockIndex 50), mark23, mark50, template182, [
       (EN.Certificate.SharedKeys.v16600, maskMove130), (EN.Certificate.SharedKeys.v17837,
       maskMove789)]⟩,
     ⟨(blockIndex 23), (blockIndex 51), mark23, mark51, template182, [
       (EN.Certificate.SharedKeys.v16601, maskMove130), (EN.Certificate.SharedKeys.v17838,
       maskMove789)]⟩,
     ⟨(blockIndex 23), (blockIndex 52), mark23, mark52, template182, [
       (EN.Certificate.SharedKeys.v16589, maskMove130), (EN.Certificate.SharedKeys.v17826,
       maskMove790)]⟩,
     ⟨(blockIndex 23), (blockIndex 53), mark23, mark53, template182, [
       (EN.Certificate.SharedKeys.v16603, maskMove130), (EN.Certificate.SharedKeys.v17841,
       maskMove789)]⟩,
     ⟨(blockIndex 23), (blockIndex 54), mark23, mark54, template182, [
       (EN.Certificate.SharedKeys.v16602, maskMove130), (EN.Certificate.SharedKeys.v17839,
       maskMove789)]⟩,
     ⟨(blockIndex 23), (blockIndex 55), mark23, mark55, template182, [
       (EN.Certificate.SharedKeys.v16605, maskMove130), (EN.Certificate.SharedKeys.v17841,
       maskMove790)]⟩,
     ⟨(blockIndex 23), (blockIndex 56), mark23, mark56, template183, [
       (EN.Certificate.SharedKeys.v03981, maskMove16)]⟩,
     ⟨(blockIndex 23), (blockIndex 57), mark23, mark57, template184, [
       (EN.Certificate.SharedKeys.v16695, maskMove164), (EN.Certificate.SharedKeys.v18085,
       maskMove826)]⟩,
     ⟨(blockIndex 23), (blockIndex 58), mark23, mark58, template183, [
       (EN.Certificate.SharedKeys.v04025, maskMove16)]⟩,
     ⟨(blockIndex 23), (blockIndex 59), mark23, mark59, template184, [
       (EN.Certificate.SharedKeys.v16701, maskMove164), (EN.Certificate.SharedKeys.v18098,
       maskMove826)]⟩,
     ⟨(blockIndex 23), (blockIndex 60), mark23, mark60, template183, [
       (EN.Certificate.SharedKeys.v04031, maskMove17)]⟩,
     ⟨(blockIndex 23), (blockIndex 61), mark23, mark61, template184, [
       (EN.Certificate.SharedKeys.v16703, maskMove164), (EN.Certificate.SharedKeys.v18099,
       maskMove826)]⟩,
     ⟨(blockIndex 23), (blockIndex 62), mark23, mark62, template183, [
       (EN.Certificate.SharedKeys.v04045, maskMove16)]⟩,
     ⟨(blockIndex 23), (blockIndex 63), mark23, mark63, template184, [
       (EN.Certificate.SharedKeys.v16705, maskMove164), (EN.Certificate.SharedKeys.v18101,
       maskMove826)]⟩,
     ⟨(blockIndex 23), (blockIndex 64), mark23, mark64, template184, [
       (EN.Certificate.SharedKeys.v16706, maskMove164), (EN.Certificate.SharedKeys.v18103,
       maskMove826)]⟩,
     ⟨(blockIndex 23), (blockIndex 65), mark23, mark65, template185, [
       (EN.Certificate.SharedKeys.v16745, maskMove169), (EN.Certificate.SharedKeys.v18158,
       maskMove828)]⟩,
     ⟨(blockIndex 23), (blockIndex 66), mark23, mark66, template185, [
       (EN.Certificate.SharedKeys.v16751, maskMove169), (EN.Certificate.SharedKeys.v18179,
       maskMove828)]⟩,
     ⟨(blockIndex 23), (blockIndex 67), mark23, mark67, template185, [
       (EN.Certificate.SharedKeys.v16754, maskMove169), (EN.Certificate.SharedKeys.v18180,
       maskMove828)]⟩,
     ⟨(blockIndex 23), (blockIndex 68), mark23, mark68, template185, [
       (EN.Certificate.SharedKeys.v16752, maskMove169), (EN.Certificate.SharedKeys.v18166,
       maskMove828)]⟩,
     ⟨(blockIndex 23), (blockIndex 69), mark23, mark69, template185, [
       (EN.Certificate.SharedKeys.v16756, maskMove169), (EN.Certificate.SharedKeys.v18182,
       maskMove828)]⟩,
     ⟨(blockIndex 23), (blockIndex 70), mark23, mark70, template185, [
       (EN.Certificate.SharedKeys.v16757, maskMove169), (EN.Certificate.SharedKeys.v18184,
       maskMove828)]⟩,
     ⟨(blockIndex 23), (blockIndex 71), mark23, mark71, template186, [
       (EN.Certificate.SharedKeys.v16913, maskMove177), (EN.Certificate.SharedKeys.v18469,
       maskMove834)]⟩,
     ⟨(blockIndex 23), (blockIndex 72), mark23, mark72, template186, [
       (EN.Certificate.SharedKeys.v16917, maskMove177), (EN.Certificate.SharedKeys.v18484,
       maskMove834)]⟩] (by checked_rfl)

end Representatives2880

namespace Representatives2912


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 73), mark23, mark73, template186, [
      (EN.Certificate.SharedKeys.v16919, maskMove177), (EN.Certificate.SharedKeys.v18485,
      maskMove834)]⟩,
     ⟨(blockIndex 23), (blockIndex 74), mark23, mark74, template186, [
       (EN.Certificate.SharedKeys.v16922, maskMove177), (EN.Certificate.SharedKeys.v18488,
       maskMove834)]⟩,
     ⟨(blockIndex 23), (blockIndex 75), mark23, mark75, template186, [
       (EN.Certificate.SharedKeys.v16920, maskMove177), (EN.Certificate.SharedKeys.v18486,
       maskMove834)]⟩,
     ⟨(blockIndex 23), (blockIndex 76), mark23, mark76, template186, [
       (EN.Certificate.SharedKeys.v16923, maskMove177), (EN.Certificate.SharedKeys.v18490,
       maskMove834)]⟩,
     ⟨(blockIndex 23), (blockIndex 77), mark23, mark77, template187, [
       (EN.Certificate.SharedKeys.v16971, maskMove181), (EN.Certificate.SharedKeys.v18560,
       maskMove837)]⟩,
     ⟨(blockIndex 23), (blockIndex 78), mark23, mark78, template187, [
       (EN.Certificate.SharedKeys.v16986, maskMove181), (EN.Certificate.SharedKeys.v18584,
       maskMove837)]⟩,
     ⟨(blockIndex 23), (blockIndex 79), mark23, mark79, template187, [
       (EN.Certificate.SharedKeys.v16988, maskMove181), (EN.Certificate.SharedKeys.v18585,
       maskMove837)]⟩,
     ⟨(blockIndex 23), (blockIndex 80), mark23, mark80, template187, [
       (EN.Certificate.SharedKeys.v16979, maskMove181), (EN.Certificate.SharedKeys.v18569,
       maskMove837)]⟩,
     ⟨(blockIndex 23), (blockIndex 81), mark23, mark81, template187, [
       (EN.Certificate.SharedKeys.v16991, maskMove181), (EN.Certificate.SharedKeys.v18588,
       maskMove837)]⟩,
     ⟨(blockIndex 23), (blockIndex 82), mark23, mark82, template187, [
       (EN.Certificate.SharedKeys.v16989, maskMove181), (EN.Certificate.SharedKeys.v18586,
       maskMove837)]⟩,
     ⟨(blockIndex 23), (blockIndex 83), mark23, mark83, template187, [
       (EN.Certificate.SharedKeys.v16992, maskMove181), (EN.Certificate.SharedKeys.v18590,
       maskMove837)]⟩,
     ⟨(blockIndex 23), (blockIndex 84), mark23, mark84, template188, [
       (EN.Certificate.SharedKeys.v18217, maskMove222), (EN.Certificate.SharedKeys.v19100,
       maskMove866)]⟩,
     ⟨(blockIndex 23), (blockIndex 85), mark23, mark85, template188, [
       (EN.Certificate.SharedKeys.v18224, maskMove222), (EN.Certificate.SharedKeys.v19115,
       maskMove866)]⟩,
     ⟨(blockIndex 23), (blockIndex 86), mark23, mark86, template188, [
       (EN.Certificate.SharedKeys.v18226, maskMove222), (EN.Certificate.SharedKeys.v19116,
       maskMove866)]⟩,
     ⟨(blockIndex 23), (blockIndex 87), mark23, mark87, template188, [
       (EN.Certificate.SharedKeys.v18227, maskMove222), (EN.Certificate.SharedKeys.v19121,
       maskMove866)]⟩,
     ⟨(blockIndex 23), (blockIndex 88), mark23, mark88, template188, [
       (EN.Certificate.SharedKeys.v18229, maskMove222), (EN.Certificate.SharedKeys.v19118,
       maskMove866)]⟩,
     ⟨(blockIndex 23), (blockIndex 89), mark23, mark89, template188, [
       (EN.Certificate.SharedKeys.v18230, maskMove222), (EN.Certificate.SharedKeys.v19119,
       maskMove866)]⟩,
     ⟨(blockIndex 23), (blockIndex 90), mark23, mark90, template189, [
       (EN.Certificate.SharedKeys.v18254, maskMove224), (EN.Certificate.SharedKeys.v19155,
       maskMove869)]⟩,
     ⟨(blockIndex 23), (blockIndex 91), mark23, mark91, template189, [
       (EN.Certificate.SharedKeys.v18261, maskMove224), (EN.Certificate.SharedKeys.v19170,
       maskMove869)]⟩,
     ⟨(blockIndex 23), (blockIndex 92), mark23, mark92, template189, [
       (EN.Certificate.SharedKeys.v18263, maskMove224), (EN.Certificate.SharedKeys.v19171,
       maskMove869)]⟩,
     ⟨(blockIndex 23), (blockIndex 93), mark23, mark93, template189, [
       (EN.Certificate.SharedKeys.v18255, maskMove225), (EN.Certificate.SharedKeys.v19146,
       maskMove869)]⟩,
     ⟨(blockIndex 23), (blockIndex 94), mark23, mark94, template189, [
       (EN.Certificate.SharedKeys.v18264, maskMove224), (EN.Certificate.SharedKeys.v19176,
       maskMove869)]⟩,
     ⟨(blockIndex 23), (blockIndex 95), mark23, mark95, template189, [
       (EN.Certificate.SharedKeys.v18266, maskMove224), (EN.Certificate.SharedKeys.v19173,
       maskMove869)]⟩,
     ⟨(blockIndex 23), (blockIndex 96), mark23, mark96, template189, [
       (EN.Certificate.SharedKeys.v18267, maskMove224), (EN.Certificate.SharedKeys.v19174,
       maskMove869)]⟩,
     ⟨(blockIndex 23), (blockIndex 97), mark23, mark97, template190, [
       (EN.Certificate.SharedKeys.v18634, maskMove231), (EN.Certificate.SharedKeys.v19607,
       maskMove876)]⟩,
     ⟨(blockIndex 23), (blockIndex 98), mark23, mark98, template190, [
       (EN.Certificate.SharedKeys.v18642, maskMove231), (EN.Certificate.SharedKeys.v19624,
       maskMove876)]⟩,
     ⟨(blockIndex 23), (blockIndex 99), mark23, mark99, template190, [
       (EN.Certificate.SharedKeys.v18644, maskMove231), (EN.Certificate.SharedKeys.v19625,
       maskMove876)]⟩,
     ⟨(blockIndex 23), (blockIndex 100), mark23, mark100, template190, [
       (EN.Certificate.SharedKeys.v18646, maskMove231), (EN.Certificate.SharedKeys.v19631,
       maskMove876)]⟩,
     ⟨(blockIndex 23), (blockIndex 101), mark23, mark101, template190, [
       (EN.Certificate.SharedKeys.v18645, maskMove231), (EN.Certificate.SharedKeys.v19626,
       maskMove876)]⟩,
     ⟨(blockIndex 23), (blockIndex 102), mark23, mark102, template190, [
       (EN.Certificate.SharedKeys.v18648, maskMove231), (EN.Certificate.SharedKeys.v19628,
       maskMove876)]⟩,
     ⟨(blockIndex 23), (blockIndex 103), mark23, mark103, template190, [
       (EN.Certificate.SharedKeys.v18649, maskMove231), (EN.Certificate.SharedKeys.v19629,
       maskMove876)]⟩,
     ⟨(blockIndex 23), (blockIndex 104), mark23, mark104, template191, [
       (EN.Certificate.SharedKeys.v18680, maskMove234), (EN.Certificate.SharedKeys.v19673,
       maskMove879)]⟩] (by checked_rfl)

end Representatives2912

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives2944


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 105), mark23, mark105, template191, [
      (EN.Certificate.SharedKeys.v18688, maskMove234), (EN.Certificate.SharedKeys.v19690,
      maskMove879)]⟩,
     ⟨(blockIndex 23), (blockIndex 106), mark23, mark106, template191, [
       (EN.Certificate.SharedKeys.v18690, maskMove234), (EN.Certificate.SharedKeys.v19691,
       maskMove879)]⟩,
     ⟨(blockIndex 23), (blockIndex 107), mark23, mark107, template191, [
       (EN.Certificate.SharedKeys.v18681, maskMove235), (EN.Certificate.SharedKeys.v19663,
       maskMove879)]⟩,
     ⟨(blockIndex 23), (blockIndex 108), mark23, mark108, template191, [
       (EN.Certificate.SharedKeys.v18692, maskMove234), (EN.Certificate.SharedKeys.v19697,
       maskMove879)]⟩,
     ⟨(blockIndex 23), (blockIndex 109), mark23, mark109, template191, [
       (EN.Certificate.SharedKeys.v18691, maskMove234), (EN.Certificate.SharedKeys.v19692,
       maskMove879)]⟩,
     ⟨(blockIndex 23), (blockIndex 110), mark23, mark110, template191, [
       (EN.Certificate.SharedKeys.v18694, maskMove234), (EN.Certificate.SharedKeys.v19694,
       maskMove879)]⟩,
     ⟨(blockIndex 23), (blockIndex 111), mark23, mark111, template191, [
       (EN.Certificate.SharedKeys.v18695, maskMove234), (EN.Certificate.SharedKeys.v19695,
       maskMove879)]⟩,
     ⟨(blockIndex 23), (blockIndex 112), mark23, mark112, template200, [
       (EN.Certificate.SharedKeys.v03980, maskMove16)]⟩,
     ⟨(blockIndex 23), (blockIndex 113), mark23, mark113, template201, [
       (EN.Certificate.SharedKeys.v16697, maskMove317), (EN.Certificate.SharedKeys.v18086,
       maskMove969)]⟩,
     ⟨(blockIndex 23), (blockIndex 114), mark23, mark114, template200, [
       (EN.Certificate.SharedKeys.v04024, maskMove16)]⟩,
     ⟨(blockIndex 23), (blockIndex 115), mark23, mark115, template201, [
       (EN.Certificate.SharedKeys.v16712, maskMove317), (EN.Certificate.SharedKeys.v18104,
       maskMove969)]⟩,
     ⟨(blockIndex 23), (blockIndex 116), mark23, mark116, template200, [
       (EN.Certificate.SharedKeys.v04031, maskMove16)]⟩,
     ⟨(blockIndex 23), (blockIndex 117), mark23, mark117, template201, [
       (EN.Certificate.SharedKeys.v16703, maskMove317), (EN.Certificate.SharedKeys.v18099,
       maskMove969)]⟩,
     ⟨(blockIndex 23), (blockIndex 118), mark23, mark118, template200, [
       (EN.Certificate.SharedKeys.v04044, maskMove16)]⟩,
     ⟨(blockIndex 23), (blockIndex 119), mark23, mark119, template201, [
       (EN.Certificate.SharedKeys.v16714, maskMove317), (EN.Certificate.SharedKeys.v18106,
       maskMove969)]⟩,
     ⟨(blockIndex 23), (blockIndex 120), mark23, mark120, template201, [
       (EN.Certificate.SharedKeys.v16715, maskMove317), (EN.Certificate.SharedKeys.v18108,
       maskMove969)]⟩,
     ⟨(blockIndex 23), (blockIndex 121), mark23, mark121, template202, [
       (EN.Certificate.SharedKeys.v16747, maskMove320), (EN.Certificate.SharedKeys.v18159,
       maskMove971)]⟩,
     ⟨(blockIndex 23), (blockIndex 122), mark23, mark122, template202, [
       (EN.Certificate.SharedKeys.v16763, maskMove320), (EN.Certificate.SharedKeys.v18185,
       maskMove971)]⟩,
     ⟨(blockIndex 23), (blockIndex 123), mark23, mark123, template202, [
       (EN.Certificate.SharedKeys.v16754, maskMove320), (EN.Certificate.SharedKeys.v18180,
       maskMove971)]⟩,
     ⟨(blockIndex 23), (blockIndex 124), mark23, mark124, template202, [
       (EN.Certificate.SharedKeys.v16754, maskMove321), (EN.Certificate.SharedKeys.v18167,
       maskMove971)]⟩,
     ⟨(blockIndex 23), (blockIndex 125), mark23, mark125, template202, [
       (EN.Certificate.SharedKeys.v16765, maskMove320), (EN.Certificate.SharedKeys.v18187,
       maskMove971)]⟩,
     ⟨(blockIndex 23), (blockIndex 126), mark23, mark126, template202, [
       (EN.Certificate.SharedKeys.v16766, maskMove320), (EN.Certificate.SharedKeys.v18189,
       maskMove971)]⟩,
     ⟨(blockIndex 23), (blockIndex 127), mark23, mark127, template203, [
       (EN.Certificate.SharedKeys.v16915, maskMove325), (EN.Certificate.SharedKeys.v18470,
       maskMove975)]⟩,
     ⟨(blockIndex 23), (blockIndex 128), mark23, mark128, template203, [
       (EN.Certificate.SharedKeys.v16929, maskMove325), (EN.Certificate.SharedKeys.v18491,
       maskMove975)]⟩,
     ⟨(blockIndex 23), (blockIndex 129), mark23, mark129, template203, [
       (EN.Certificate.SharedKeys.v16919, maskMove325), (EN.Certificate.SharedKeys.v18485,
       maskMove975)]⟩,
     ⟨(blockIndex 23), (blockIndex 130), mark23, mark130, template203, [
       (EN.Certificate.SharedKeys.v16930, maskMove325), (EN.Certificate.SharedKeys.v18494,
       maskMove975)]⟩,
     ⟨(blockIndex 23), (blockIndex 131), mark23, mark131, template203, [
       (EN.Certificate.SharedKeys.v16922, maskMove326), (EN.Certificate.SharedKeys.v18492,
       maskMove975)]⟩,
     ⟨(blockIndex 23), (blockIndex 132), mark23, mark132, template203, [
       (EN.Certificate.SharedKeys.v16931, maskMove325), (EN.Certificate.SharedKeys.v18496,
       maskMove975)]⟩,
     ⟨(blockIndex 23), (blockIndex 133), mark23, mark133, template204, [
       (EN.Certificate.SharedKeys.v16973, maskMove328), (EN.Certificate.SharedKeys.v18561,
       maskMove978)]⟩,
     ⟨(blockIndex 23), (blockIndex 134), mark23, mark134, template204, [
       (EN.Certificate.SharedKeys.v16999, maskMove328), (EN.Certificate.SharedKeys.v18591,
       maskMove978)]⟩,
     ⟨(blockIndex 23), (blockIndex 135), mark23, mark135, template204, [
       (EN.Certificate.SharedKeys.v16988, maskMove328), (EN.Certificate.SharedKeys.v18585,
       maskMove978)]⟩,
     ⟨(blockIndex 23), (blockIndex 136), mark23, mark136, template204, [
       (EN.Certificate.SharedKeys.v16981, maskMove328), (EN.Certificate.SharedKeys.v18570,
       maskMove978)]⟩] (by checked_rfl)

end Representatives2944

namespace Representatives2976


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 137), mark23, mark137, template204, [
      (EN.Certificate.SharedKeys.v17002, maskMove328), (EN.Certificate.SharedKeys.v18594,
      maskMove978)]⟩,
     ⟨(blockIndex 23), (blockIndex 138), mark23, mark138, template204, [
       (EN.Certificate.SharedKeys.v17000, maskMove328), (EN.Certificate.SharedKeys.v18592,
       maskMove978)]⟩,
     ⟨(blockIndex 23), (blockIndex 139), mark23, mark139, template204, [
       (EN.Certificate.SharedKeys.v17003, maskMove328), (EN.Certificate.SharedKeys.v18596,
       maskMove978)]⟩,
     ⟨(blockIndex 23), (blockIndex 140), mark23, mark140, template205, [
       (EN.Certificate.SharedKeys.v18219, maskMove355), (EN.Certificate.SharedKeys.v19101,
       maskMove1000)]⟩,
     ⟨(blockIndex 23), (blockIndex 141), mark23, mark141, template205, [
       (EN.Certificate.SharedKeys.v18237, maskMove355), (EN.Certificate.SharedKeys.v19122,
       maskMove1000)]⟩,
     ⟨(blockIndex 23), (blockIndex 142), mark23, mark142, template205, [
       (EN.Certificate.SharedKeys.v18226, maskMove355), (EN.Certificate.SharedKeys.v19116,
       maskMove1000)]⟩,
     ⟨(blockIndex 23), (blockIndex 143), mark23, mark143, template205, [
       (EN.Certificate.SharedKeys.v18238, maskMove355), (EN.Certificate.SharedKeys.v19127,
       maskMove1000)]⟩,
     ⟨(blockIndex 23), (blockIndex 144), mark23, mark144, template205, [
       (EN.Certificate.SharedKeys.v18240, maskMove355), (EN.Certificate.SharedKeys.v19124,
       maskMove1000)]⟩,
     ⟨(blockIndex 23), (blockIndex 145), mark23, mark145, template205, [
       (EN.Certificate.SharedKeys.v18241, maskMove355), (EN.Certificate.SharedKeys.v19125,
       maskMove1000)]⟩,
     ⟨(blockIndex 23), (blockIndex 146), mark23, mark146, template206, [
       (EN.Certificate.SharedKeys.v18256, maskMove357), (EN.Certificate.SharedKeys.v19156,
       maskMove1002)]⟩,
     ⟨(blockIndex 23), (blockIndex 147), mark23, mark147, template206, [
       (EN.Certificate.SharedKeys.v18268, maskMove357), (EN.Certificate.SharedKeys.v19177,
       maskMove1002)]⟩,
     ⟨(blockIndex 23), (blockIndex 148), mark23, mark148, template206, [
       (EN.Certificate.SharedKeys.v18263, maskMove357), (EN.Certificate.SharedKeys.v19171,
       maskMove1002)]⟩,
     ⟨(blockIndex 23), (blockIndex 149), mark23, mark149, template206, [
       (EN.Certificate.SharedKeys.v18256, maskMove358), (EN.Certificate.SharedKeys.v19147,
       maskMove1002)]⟩,
     ⟨(blockIndex 23), (blockIndex 150), mark23, mark150, template206, [
       (EN.Certificate.SharedKeys.v18269, maskMove357), (EN.Certificate.SharedKeys.v19182,
       maskMove1002)]⟩,
     ⟨(blockIndex 23), (blockIndex 151), mark23, mark151, template206, [
       (EN.Certificate.SharedKeys.v18269, maskMove358), (EN.Certificate.SharedKeys.v19179,
       maskMove1002)]⟩,
     ⟨(blockIndex 23), (blockIndex 152), mark23, mark152, template206, [
       (EN.Certificate.SharedKeys.v18270, maskMove358), (EN.Certificate.SharedKeys.v19180,
       maskMove1002)]⟩,
     ⟨(blockIndex 23), (blockIndex 153), mark23, mark153, template207, [
       (EN.Certificate.SharedKeys.v18636, maskMove362), (EN.Certificate.SharedKeys.v19608,
       maskMove1006)]⟩,
     ⟨(blockIndex 23), (blockIndex 154), mark23, mark154, template207, [
       (EN.Certificate.SharedKeys.v18657, maskMove362), (EN.Certificate.SharedKeys.v19632,
       maskMove1006)]⟩,
     ⟨(blockIndex 23), (blockIndex 155), mark23, mark155, template207, [
       (EN.Certificate.SharedKeys.v18644, maskMove362), (EN.Certificate.SharedKeys.v19625,
       maskMove1006)]⟩,
     ⟨(blockIndex 23), (blockIndex 156), mark23, mark156, template207, [
       (EN.Certificate.SharedKeys.v18659, maskMove362), (EN.Certificate.SharedKeys.v19638,
       maskMove1006)]⟩,
     ⟨(blockIndex 23), (blockIndex 157), mark23, mark157, template207, [
       (EN.Certificate.SharedKeys.v18658, maskMove362), (EN.Certificate.SharedKeys.v19633,
       maskMove1006)]⟩,
     ⟨(blockIndex 23), (blockIndex 158), mark23, mark158, template207, [
       (EN.Certificate.SharedKeys.v18661, maskMove362), (EN.Certificate.SharedKeys.v19635,
       maskMove1006)]⟩,
     ⟨(blockIndex 23), (blockIndex 159), mark23, mark159, template207, [
       (EN.Certificate.SharedKeys.v18662, maskMove362), (EN.Certificate.SharedKeys.v19636,
       maskMove1006)]⟩,
     ⟨(blockIndex 23), (blockIndex 160), mark23, mark160, template208, [
       (EN.Certificate.SharedKeys.v18682, maskMove365), (EN.Certificate.SharedKeys.v19674,
       maskMove1008)]⟩,
     ⟨(blockIndex 23), (blockIndex 161), mark23, mark161, template208, [
       (EN.Certificate.SharedKeys.v18696, maskMove365), (EN.Certificate.SharedKeys.v19698,
       maskMove1008)]⟩,
     ⟨(blockIndex 23), (blockIndex 162), mark23, mark162, template208, [
       (EN.Certificate.SharedKeys.v18690, maskMove365), (EN.Certificate.SharedKeys.v19691,
       maskMove1008)]⟩,
     ⟨(blockIndex 23), (blockIndex 163), mark23, mark163, template208, [
       (EN.Certificate.SharedKeys.v18682, maskMove366), (EN.Certificate.SharedKeys.v19664,
       maskMove1008)]⟩,
     ⟨(blockIndex 23), (blockIndex 164), mark23, mark164, template208, [
       (EN.Certificate.SharedKeys.v18698, maskMove365), (EN.Certificate.SharedKeys.v19704,
       maskMove1008)]⟩,
     ⟨(blockIndex 23), (blockIndex 165), mark23, mark165, template208, [
       (EN.Certificate.SharedKeys.v18697, maskMove365), (EN.Certificate.SharedKeys.v19699,
       maskMove1008)]⟩,
     ⟨(blockIndex 23), (blockIndex 166), mark23, mark166, template208, [
       (EN.Certificate.SharedKeys.v18698, maskMove366), (EN.Certificate.SharedKeys.v19701,
       maskMove1008)]⟩,
     ⟨(blockIndex 23), (blockIndex 167), mark23, mark167, template208, [
       (EN.Certificate.SharedKeys.v18699, maskMove366), (EN.Certificate.SharedKeys.v19702,
       maskMove1008)]⟩,
     ⟨(blockIndex 23), (blockIndex 168), mark23, mark168, template192, [
       (EN.Certificate.SharedKeys.v18941, maskMove457), (EN.Certificate.SharedKeys.v20035,
       maskMove1097)]⟩] (by checked_rfl)

end Representatives2976

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives3008


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 169), mark23, mark169, template192, [
      (EN.Certificate.SharedKeys.v18953, maskMove457), (EN.Certificate.SharedKeys.v20046,
      maskMove1097)]⟩,
     ⟨(blockIndex 23), (blockIndex 170), mark23, mark170, template192, [
       (EN.Certificate.SharedKeys.v18954, maskMove457), (EN.Certificate.SharedKeys.v20047,
       maskMove1097)]⟩,
     ⟨(blockIndex 23), (blockIndex 171), mark23, mark171, template192, [
       (EN.Certificate.SharedKeys.v18950, maskMove457), (EN.Certificate.SharedKeys.v20052,
       maskMove1097)]⟩,
     ⟨(blockIndex 23), (blockIndex 172), mark23, mark172, template192, [
       (EN.Certificate.SharedKeys.v18956, maskMove457), (EN.Certificate.SharedKeys.v20049,
       maskMove1097)]⟩,
     ⟨(blockIndex 23), (blockIndex 173), mark23, mark173, template192, [
       (EN.Certificate.SharedKeys.v18957, maskMove457), (EN.Certificate.SharedKeys.v20050,
       maskMove1097)]⟩,
     ⟨(blockIndex 23), (blockIndex 174), mark23, mark174, template193, [
       (EN.Certificate.SharedKeys.v19408, maskMove460), (EN.Certificate.SharedKeys.v20074,
       maskMove1100)]⟩,
     ⟨(blockIndex 23), (blockIndex 175), mark23, mark175, template193, [
       (EN.Certificate.SharedKeys.v19426, maskMove460), (EN.Certificate.SharedKeys.v20085,
       maskMove1100)]⟩,
     ⟨(blockIndex 23), (blockIndex 176), mark23, mark176, template193, [
       (EN.Certificate.SharedKeys.v19427, maskMove460), (EN.Certificate.SharedKeys.v20086,
       maskMove1100)]⟩,
     ⟨(blockIndex 23), (blockIndex 177), mark23, mark177, template193, [
       (EN.Certificate.SharedKeys.v19423, maskMove460), (EN.Certificate.SharedKeys.v20067,
       maskMove1100)]⟩,
     ⟨(blockIndex 23), (blockIndex 178), mark23, mark178, template193, [
       (EN.Certificate.SharedKeys.v19419, maskMove460), (EN.Certificate.SharedKeys.v20091,
       maskMove1100)]⟩,
     ⟨(blockIndex 23), (blockIndex 179), mark23, mark179, template193, [
       (EN.Certificate.SharedKeys.v19429, maskMove460), (EN.Certificate.SharedKeys.v20088,
       maskMove1100)]⟩,
     ⟨(blockIndex 23), (blockIndex 180), mark23, mark180, template193, [
       (EN.Certificate.SharedKeys.v19430, maskMove460), (EN.Certificate.SharedKeys.v20089,
       maskMove1100)]⟩,
     ⟨(blockIndex 23), (blockIndex 181), mark23, mark181, template194, [
       (EN.Certificate.SharedKeys.v18990, maskMove467), (EN.Certificate.SharedKeys.v20364,
       maskMove1113)]⟩,
     ⟨(blockIndex 23), (blockIndex 182), mark23, mark182, template194, [
       (EN.Certificate.SharedKeys.v19008, maskMove467), (EN.Certificate.SharedKeys.v20376,
       maskMove1113)]⟩,
     ⟨(blockIndex 23), (blockIndex 183), mark23, mark183, template194, [
       (EN.Certificate.SharedKeys.v19009, maskMove467), (EN.Certificate.SharedKeys.v20377,
       maskMove1113)]⟩,
     ⟨(blockIndex 23), (blockIndex 184), mark23, mark184, template194, [
       (EN.Certificate.SharedKeys.v19005, maskMove467), (EN.Certificate.SharedKeys.v20381,
       maskMove1113)]⟩,
     ⟨(blockIndex 23), (blockIndex 185), mark23, mark185, template194, [
       (EN.Certificate.SharedKeys.v18996, maskMove467), (EN.Certificate.SharedKeys.v20367,
       maskMove1114)]⟩,
     ⟨(blockIndex 23), (blockIndex 186), mark23, mark186, template194, [
       (EN.Certificate.SharedKeys.v19011, maskMove467), (EN.Certificate.SharedKeys.v20378,
       maskMove1113)]⟩,
     ⟨(blockIndex 23), (blockIndex 187), mark23, mark187, template194, [
       (EN.Certificate.SharedKeys.v19012, maskMove467), (EN.Certificate.SharedKeys.v20379,
       maskMove1113)]⟩,
     ⟨(blockIndex 23), (blockIndex 188), mark23, mark188, template195, [
       (EN.Certificate.SharedKeys.v19471, maskMove472), (EN.Certificate.SharedKeys.v20393,
       maskMove1117)]⟩,
     ⟨(blockIndex 23), (blockIndex 189), mark23, mark189, template195, [
       (EN.Certificate.SharedKeys.v19496, maskMove472), (EN.Certificate.SharedKeys.v20405,
       maskMove1117)]⟩,
     ⟨(blockIndex 23), (blockIndex 190), mark23, mark190, template195, [
       (EN.Certificate.SharedKeys.v19497, maskMove472), (EN.Certificate.SharedKeys.v20406,
       maskMove1117)]⟩,
     ⟨(blockIndex 23), (blockIndex 191), mark23, mark191, template195, [
       (EN.Certificate.SharedKeys.v19493, maskMove472), (EN.Certificate.SharedKeys.v20388,
       maskMove1117)]⟩,
     ⟨(blockIndex 23), (blockIndex 192), mark23, mark192, template195, [
       (EN.Certificate.SharedKeys.v19489, maskMove472), (EN.Certificate.SharedKeys.v20410,
       maskMove1117)]⟩,
     ⟨(blockIndex 23), (blockIndex 193), mark23, mark193, template195, [
       (EN.Certificate.SharedKeys.v19478, maskMove472), (EN.Certificate.SharedKeys.v20396,
       maskMove1118)]⟩,
     ⟨(blockIndex 23), (blockIndex 194), mark23, mark194, template195, [
       (EN.Certificate.SharedKeys.v19499, maskMove472), (EN.Certificate.SharedKeys.v20407,
       maskMove1117)]⟩,
     ⟨(blockIndex 23), (blockIndex 195), mark23, mark195, template195, [
       (EN.Certificate.SharedKeys.v19500, maskMove472), (EN.Certificate.SharedKeys.v20408,
       maskMove1117)]⟩,
     ⟨(blockIndex 23), (blockIndex 196), mark23, mark196, template196, [
       (EN.Certificate.SharedKeys.v20137, maskMove509), (EN.Certificate.SharedKeys.v20488,
       maskMove1171)]⟩,
     ⟨(blockIndex 23), (blockIndex 197), mark23, mark197, template196, [
       (EN.Certificate.SharedKeys.v20148, maskMove509), (EN.Certificate.SharedKeys.v20495,
       maskMove1171)]⟩,
     ⟨(blockIndex 23), (blockIndex 198), mark23, mark198, template196, [
       (EN.Certificate.SharedKeys.v20149, maskMove509), (EN.Certificate.SharedKeys.v20496,
       maskMove1171)]⟩,
     ⟨(blockIndex 23), (blockIndex 199), mark23, mark199, template196, [
       (EN.Certificate.SharedKeys.v20153, maskMove509), (EN.Certificate.SharedKeys.v20498,
       maskMove1171)]⟩,
     ⟨(blockIndex 23), (blockIndex 200), mark23, mark200, template196, [
       (EN.Certificate.SharedKeys.v20150, maskMove509), (EN.Certificate.SharedKeys.v20475,
       maskMove1171)]⟩] (by checked_rfl)

end Representatives3008

namespace Representatives3040


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 201), mark23, mark201, template196, [
      (EN.Certificate.SharedKeys.v20151, maskMove509), (EN.Certificate.SharedKeys.v20482,
      maskMove1171)]⟩,
     ⟨(blockIndex 23), (blockIndex 202), mark23, mark202, template196, [
       (EN.Certificate.SharedKeys.v20152, maskMove509), (EN.Certificate.SharedKeys.v20483,
       maskMove1172)]⟩,
     ⟨(blockIndex 23), (blockIndex 203), mark23, mark203, template197, [
       (EN.Certificate.SharedKeys.v20176, maskMove512), (EN.Certificate.SharedKeys.v20536,
       maskMove1176)]⟩,
     ⟨(blockIndex 23), (blockIndex 204), mark23, mark204, template197, [
       (EN.Certificate.SharedKeys.v20187, maskMove512), (EN.Certificate.SharedKeys.v20543,
       maskMove1176)]⟩,
     ⟨(blockIndex 23), (blockIndex 205), mark23, mark205, template197, [
       (EN.Certificate.SharedKeys.v20188, maskMove512), (EN.Certificate.SharedKeys.v20544,
       maskMove1176)]⟩,
     ⟨(blockIndex 23), (blockIndex 206), mark23, mark206, template197, [
       (EN.Certificate.SharedKeys.v20169, maskMove512), (EN.Certificate.SharedKeys.v20508,
       maskMove1176)]⟩,
     ⟨(blockIndex 23), (blockIndex 207), mark23, mark207, template197, [
       (EN.Certificate.SharedKeys.v20192, maskMove512), (EN.Certificate.SharedKeys.v20546,
       maskMove1176)]⟩,
     ⟨(blockIndex 23), (blockIndex 208), mark23, mark208, template197, [
       (EN.Certificate.SharedKeys.v20189, maskMove512), (EN.Certificate.SharedKeys.v20523,
       maskMove1176)]⟩,
     ⟨(blockIndex 23), (blockIndex 209), mark23, mark209, template197, [
       (EN.Certificate.SharedKeys.v20190, maskMove512), (EN.Certificate.SharedKeys.v20530,
       maskMove1176)]⟩,
     ⟨(blockIndex 23), (blockIndex 210), mark23, mark210, template197, [
       (EN.Certificate.SharedKeys.v20191, maskMove512), (EN.Certificate.SharedKeys.v20531,
       maskMove1177)]⟩,
     ⟨(blockIndex 23), (blockIndex 211), mark23, mark211, template198, [
       (EN.Certificate.SharedKeys.v20416, maskMove517), (EN.Certificate.SharedKeys.v20584,
       maskMove1189)]⟩,
     ⟨(blockIndex 23), (blockIndex 212), mark23, mark212, template198, [
       (EN.Certificate.SharedKeys.v20428, maskMove517), (EN.Certificate.SharedKeys.v20591,
       maskMove1189)]⟩,
     ⟨(blockIndex 23), (blockIndex 213), mark23, mark213, template198, [
       (EN.Certificate.SharedKeys.v20429, maskMove517), (EN.Certificate.SharedKeys.v20592,
       maskMove1189)]⟩,
     ⟨(blockIndex 23), (blockIndex 214), mark23, mark214, template198, [
       (EN.Certificate.SharedKeys.v20432, maskMove517), (EN.Certificate.SharedKeys.v20594,
       maskMove1189)]⟩,
     ⟨(blockIndex 23), (blockIndex 215), mark23, mark215, template198, [
       (EN.Certificate.SharedKeys.v20419, maskMove518), (EN.Certificate.SharedKeys.v20556,
       maskMove1189)]⟩,
     ⟨(blockIndex 23), (blockIndex 216), mark23, mark216, template198, [
       (EN.Certificate.SharedKeys.v20425, maskMove518), (EN.Certificate.SharedKeys.v20571,
       maskMove1189)]⟩,
     ⟨(blockIndex 23), (blockIndex 217), mark23, mark217, template198, [
       (EN.Certificate.SharedKeys.v20430, maskMove517), (EN.Certificate.SharedKeys.v20578,
       maskMove1189)]⟩,
     ⟨(blockIndex 23), (blockIndex 218), mark23, mark218, template198, [
       (EN.Certificate.SharedKeys.v20431, maskMove517), (EN.Certificate.SharedKeys.v20579,
       maskMove1190)]⟩,
     ⟨(blockIndex 23), (blockIndex 219), mark23, mark219, template199, [
       (EN.Certificate.SharedKeys.v20443, maskMove521), (EN.Certificate.SharedKeys.v20642,
       maskMove1197)]⟩,
     ⟨(blockIndex 23), (blockIndex 220), mark23, mark220, template199, [
       (EN.Certificate.SharedKeys.v20455, maskMove521), (EN.Certificate.SharedKeys.v20649,
       maskMove1197)]⟩,
     ⟨(blockIndex 23), (blockIndex 221), mark23, mark221, template199, [
       (EN.Certificate.SharedKeys.v20456, maskMove521), (EN.Certificate.SharedKeys.v20650,
       maskMove1197)]⟩,
     ⟨(blockIndex 23), (blockIndex 222), mark23, mark222, template199, [
       (EN.Certificate.SharedKeys.v20439, maskMove521), (EN.Certificate.SharedKeys.v20605,
       maskMove1197)]⟩,
     ⟨(blockIndex 23), (blockIndex 223), mark23, mark223, template199, [
       (EN.Certificate.SharedKeys.v20459, maskMove521), (EN.Certificate.SharedKeys.v20652,
       maskMove1197)]⟩,
     ⟨(blockIndex 23), (blockIndex 224), mark23, mark224, template199, [
       (EN.Certificate.SharedKeys.v20446, maskMove522), (EN.Certificate.SharedKeys.v20614,
       maskMove1197)]⟩,
     ⟨(blockIndex 23), (blockIndex 225), mark23, mark225, template199, [
       (EN.Certificate.SharedKeys.v20452, maskMove522), (EN.Certificate.SharedKeys.v20629,
       maskMove1197)]⟩,
     ⟨(blockIndex 23), (blockIndex 226), mark23, mark226, template199, [
       (EN.Certificate.SharedKeys.v20457, maskMove521), (EN.Certificate.SharedKeys.v20636,
       maskMove1197)]⟩,
     ⟨(blockIndex 23), (blockIndex 227), mark23, mark227, template199, [
       (EN.Certificate.SharedKeys.v20458, maskMove521), (EN.Certificate.SharedKeys.v20637,
       maskMove1198)]⟩,
     ⟨(blockIndex 25), (blockIndex 25), mark25, mark25, template177, [
       (EN.Certificate.SharedKeys.v16052, maskMove101), (EN.Certificate.SharedKeys.v16492,
       maskMove765)]⟩,
     ⟨(blockIndex 25), (blockIndex 26), mark25, mark26, template177, [
       (EN.Certificate.SharedKeys.v16056, maskMove101), (EN.Certificate.SharedKeys.v16496,
       maskMove765)]⟩,
     ⟨(blockIndex 25), (blockIndex 27), mark25, mark27, template177, [
       (EN.Certificate.SharedKeys.v16055, maskMove101), (EN.Certificate.SharedKeys.v16495,
       maskMove765)]⟩,
     ⟨(blockIndex 25), (blockIndex 28), mark25, mark28, template178, [
       (EN.Certificate.SharedKeys.v03975, maskMove16)]⟩,
     ⟨(blockIndex 25), (blockIndex 29), mark25, mark29, template179, [
       (EN.Certificate.SharedKeys.v16283, maskMove112), (EN.Certificate.SharedKeys.v17680,
       maskMove772)]⟩] (by checked_rfl)

end Representatives3040

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives3072


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 30), mark25, mark30, template178, [
      (EN.Certificate.SharedKeys.v04007, maskMove16)]⟩,
     ⟨(blockIndex 25), (blockIndex 31), mark25, mark31, template179, [
       (EN.Certificate.SharedKeys.v16289, maskMove112), (EN.Certificate.SharedKeys.v17681,
       maskMove773)]⟩,
     ⟨(blockIndex 25), (blockIndex 34), mark25, mark34, template178, [
       (EN.Certificate.SharedKeys.v04019, maskMove16)]⟩,
     ⟨(blockIndex 25), (blockIndex 35), mark25, mark35, template179, [
       (EN.Certificate.SharedKeys.v16290, maskMove112), (EN.Certificate.SharedKeys.v17684,
       maskMove773)]⟩,
     ⟨(blockIndex 25), (blockIndex 36), mark25, mark36, template179, [
       (EN.Certificate.SharedKeys.v16291, maskMove112), (EN.Certificate.SharedKeys.v17685,
       maskMove773)]⟩,
     ⟨(blockIndex 25), (blockIndex 37), mark25, mark37, template180, [
       (EN.Certificate.SharedKeys.v16349, maskMove114), (EN.Certificate.SharedKeys.v17700,
       maskMove778)]⟩,
     ⟨(blockIndex 25), (blockIndex 38), mark25, mark38, template180, [
       (EN.Certificate.SharedKeys.v16361, maskMove114), (EN.Certificate.SharedKeys.v17707,
       maskMove778)]⟩,
     ⟨(blockIndex 25), (blockIndex 40), mark25, mark40, template180, [
       (EN.Certificate.SharedKeys.v16355, maskMove114), (EN.Certificate.SharedKeys.v17700,
       maskMove779)]⟩,
     ⟨(blockIndex 25), (blockIndex 41), mark25, mark41, template180, [
       (EN.Certificate.SharedKeys.v16362, maskMove114), (EN.Certificate.SharedKeys.v17709,
       maskMove778)]⟩,
     ⟨(blockIndex 25), (blockIndex 42), mark25, mark42, template180, [
       (EN.Certificate.SharedKeys.v16364, maskMove114), (EN.Certificate.SharedKeys.v17709,
       maskMove779)]⟩,
     ⟨(blockIndex 25), (blockIndex 43), mark25, mark43, template181, [
       (EN.Certificate.SharedKeys.v16528, maskMove127), (EN.Certificate.SharedKeys.v17787,
       maskMove784)]⟩,
     ⟨(blockIndex 25), (blockIndex 44), mark25, mark44, template181, [
       (EN.Certificate.SharedKeys.v16534, maskMove127), (EN.Certificate.SharedKeys.v17795,
       maskMove784)]⟩,
     ⟨(blockIndex 25), (blockIndex 46), mark25, mark46, template181, [
       (EN.Certificate.SharedKeys.v16535, maskMove127), (EN.Certificate.SharedKeys.v17798,
       maskMove784)]⟩,
     ⟨(blockIndex 25), (blockIndex 47), mark25, mark47, template181, [
       (EN.Certificate.SharedKeys.v16535, maskMove128), (EN.Certificate.SharedKeys.v17796,
       maskMove784)]⟩,
     ⟨(blockIndex 25), (blockIndex 48), mark25, mark48, template181, [
       (EN.Certificate.SharedKeys.v16537, maskMove127), (EN.Certificate.SharedKeys.v17800,
       maskMove784)]⟩,
     ⟨(blockIndex 25), (blockIndex 49), mark25, mark49, template182, [
       (EN.Certificate.SharedKeys.v16581, maskMove130), (EN.Certificate.SharedKeys.v17825,
       maskMove789)]⟩,
     ⟨(blockIndex 25), (blockIndex 50), mark25, mark50, template182, [
       (EN.Certificate.SharedKeys.v16595, maskMove130), (EN.Certificate.SharedKeys.v17833,
       maskMove789)]⟩,
     ⟨(blockIndex 25), (blockIndex 52), mark25, mark52, template182, [
       (EN.Certificate.SharedKeys.v16588, maskMove130), (EN.Certificate.SharedKeys.v17825,
       maskMove790)]⟩,
     ⟨(blockIndex 25), (blockIndex 53), mark25, mark53, template182, [
       (EN.Certificate.SharedKeys.v16597, maskMove130), (EN.Certificate.SharedKeys.v17836,
       maskMove789)]⟩,
     ⟨(blockIndex 25), (blockIndex 54), mark25, mark54, template182, [
       (EN.Certificate.SharedKeys.v16596, maskMove130), (EN.Certificate.SharedKeys.v17834,
       maskMove789)]⟩,
     ⟨(blockIndex 25), (blockIndex 55), mark25, mark55, template182, [
       (EN.Certificate.SharedKeys.v16599, maskMove130), (EN.Certificate.SharedKeys.v17836,
       maskMove790)]⟩,
     ⟨(blockIndex 25), (blockIndex 56), mark25, mark56, template183, [
       (EN.Certificate.SharedKeys.v03974, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 57), mark25, mark57, template184, [
       (EN.Certificate.SharedKeys.v16696, maskMove164), (EN.Certificate.SharedKeys.v18084,
       maskMove826)]⟩,
     ⟨(blockIndex 25), (blockIndex 58), mark25, mark58, template183, [
       (EN.Certificate.SharedKeys.v04006, maskMove16)]⟩,
     ⟨(blockIndex 25), (blockIndex 59), mark25, mark59, template184, [
       (EN.Certificate.SharedKeys.v16702, maskMove164), (EN.Certificate.SharedKeys.v18092,
       maskMove826)]⟩,
     ⟨(blockIndex 25), (blockIndex 60), mark25, mark60, template183, [
       (EN.Certificate.SharedKeys.v04005, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 61), mark25, mark61, template184, [
       (EN.Certificate.SharedKeys.v16708, maskMove164), (EN.Certificate.SharedKeys.v18093,
       maskMove826)]⟩,
     ⟨(blockIndex 25), (blockIndex 62), mark25, mark62, template183, [
       (EN.Certificate.SharedKeys.v04018, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 63), mark25, mark63, template184, [
       (EN.Certificate.SharedKeys.v16710, maskMove164), (EN.Certificate.SharedKeys.v18095,
       maskMove826)]⟩,
     ⟨(blockIndex 25), (blockIndex 64), mark25, mark64, template184, [
       (EN.Certificate.SharedKeys.v16711, maskMove164), (EN.Certificate.SharedKeys.v18097,
       maskMove826)]⟩,
     ⟨(blockIndex 25), (blockIndex 65), mark25, mark65, template185, [
       (EN.Certificate.SharedKeys.v16746, maskMove169), (EN.Certificate.SharedKeys.v18157,
       maskMove828)]⟩,
     ⟨(blockIndex 25), (blockIndex 66), mark25, mark66, template185, [
       (EN.Certificate.SharedKeys.v16753, maskMove169), (EN.Certificate.SharedKeys.v18173,
       maskMove828)]⟩] (by checked_rfl)

end Representatives3072

namespace Representatives3104


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 67), mark25, mark67, template185, [
      (EN.Certificate.SharedKeys.v16759, maskMove169), (EN.Certificate.SharedKeys.v18174,
      maskMove828)]⟩,
     ⟨(blockIndex 25), (blockIndex 68), mark25, mark68, template185, [
       (EN.Certificate.SharedKeys.v16753, maskMove170), (EN.Certificate.SharedKeys.v18165,
       maskMove828)]⟩,
     ⟨(blockIndex 25), (blockIndex 69), mark25, mark69, template185, [
       (EN.Certificate.SharedKeys.v16761, maskMove169), (EN.Certificate.SharedKeys.v18176,
       maskMove828)]⟩,
     ⟨(blockIndex 25), (blockIndex 70), mark25, mark70, template185, [
       (EN.Certificate.SharedKeys.v16762, maskMove169), (EN.Certificate.SharedKeys.v18178,
       maskMove828)]⟩,
     ⟨(blockIndex 25), (blockIndex 71), mark25, mark71, template186, [
       (EN.Certificate.SharedKeys.v16914, maskMove177), (EN.Certificate.SharedKeys.v18468,
       maskMove834)]⟩,
     ⟨(blockIndex 25), (blockIndex 72), mark25, mark72, template186, [
       (EN.Certificate.SharedKeys.v16918, maskMove177), (EN.Certificate.SharedKeys.v18477,
       maskMove834)]⟩,
     ⟨(blockIndex 25), (blockIndex 73), mark25, mark73, template186, [
       (EN.Certificate.SharedKeys.v16925, maskMove177), (EN.Certificate.SharedKeys.v18478,
       maskMove834)]⟩,
     ⟨(blockIndex 25), (blockIndex 74), mark25, mark74, template186, [
       (EN.Certificate.SharedKeys.v16927, maskMove177), (EN.Certificate.SharedKeys.v18481,
       maskMove834)]⟩,
     ⟨(blockIndex 25), (blockIndex 75), mark25, mark75, template186, [
       (EN.Certificate.SharedKeys.v16921, maskMove178), (EN.Certificate.SharedKeys.v18479,
       maskMove834)]⟩,
     ⟨(blockIndex 25), (blockIndex 76), mark25, mark76, template186, [
       (EN.Certificate.SharedKeys.v16928, maskMove177), (EN.Certificate.SharedKeys.v18483,
       maskMove834)]⟩,
     ⟨(blockIndex 25), (blockIndex 77), mark25, mark77, template187, [
       (EN.Certificate.SharedKeys.v16972, maskMove181), (EN.Certificate.SharedKeys.v18559,
       maskMove837)]⟩,
     ⟨(blockIndex 25), (blockIndex 78), mark25, mark78, template187, [
       (EN.Certificate.SharedKeys.v16987, maskMove181), (EN.Certificate.SharedKeys.v18577,
       maskMove837)]⟩,
     ⟨(blockIndex 25), (blockIndex 79), mark25, mark79, template187, [
       (EN.Certificate.SharedKeys.v16994, maskMove181), (EN.Certificate.SharedKeys.v18578,
       maskMove837)]⟩,
     ⟨(blockIndex 25), (blockIndex 80), mark25, mark80, template187, [
       (EN.Certificate.SharedKeys.v16980, maskMove181), (EN.Certificate.SharedKeys.v18568,
       maskMove837)]⟩,
     ⟨(blockIndex 25), (blockIndex 81), mark25, mark81, template187, [
       (EN.Certificate.SharedKeys.v16997, maskMove181), (EN.Certificate.SharedKeys.v18581,
       maskMove837)]⟩,
     ⟨(blockIndex 25), (blockIndex 82), mark25, mark82, template187, [
       (EN.Certificate.SharedKeys.v16995, maskMove181), (EN.Certificate.SharedKeys.v18579,
       maskMove837)]⟩,
     ⟨(blockIndex 25), (blockIndex 83), mark25, mark83, template187, [
       (EN.Certificate.SharedKeys.v16998, maskMove181), (EN.Certificate.SharedKeys.v18583,
       maskMove837)]⟩,
     ⟨(blockIndex 25), (blockIndex 84), mark25, mark84, template188, [
       (EN.Certificate.SharedKeys.v18218, maskMove222), (EN.Certificate.SharedKeys.v19099,
       maskMove866)]⟩,
     ⟨(blockIndex 25), (blockIndex 85), mark25, mark85, template188, [
       (EN.Certificate.SharedKeys.v18225, maskMove222), (EN.Certificate.SharedKeys.v19108,
       maskMove866)]⟩,
     ⟨(blockIndex 25), (blockIndex 86), mark25, mark86, template188, [
       (EN.Certificate.SharedKeys.v18232, maskMove222), (EN.Certificate.SharedKeys.v19109,
       maskMove866)]⟩,
     ⟨(blockIndex 25), (blockIndex 87), mark25, mark87, template188, [
       (EN.Certificate.SharedKeys.v18233, maskMove222), (EN.Certificate.SharedKeys.v19114,
       maskMove866)]⟩,
     ⟨(blockIndex 25), (blockIndex 88), mark25, mark88, template188, [
       (EN.Certificate.SharedKeys.v18235, maskMove222), (EN.Certificate.SharedKeys.v19111,
       maskMove866)]⟩,
     ⟨(blockIndex 25), (blockIndex 89), mark25, mark89, template188, [
       (EN.Certificate.SharedKeys.v18236, maskMove222), (EN.Certificate.SharedKeys.v19112,
       maskMove866)]⟩,
     ⟨(blockIndex 25), (blockIndex 90), mark25, mark90, template189, [
       (EN.Certificate.SharedKeys.v18255, maskMove224), (EN.Certificate.SharedKeys.v19154,
       maskMove869)]⟩,
     ⟨(blockIndex 25), (blockIndex 91), mark25, mark91, template189, [
       (EN.Certificate.SharedKeys.v18262, maskMove224), (EN.Certificate.SharedKeys.v19163,
       maskMove869)]⟩,
     ⟨(blockIndex 25), (blockIndex 92), mark25, mark92, template189, [
       (EN.Certificate.SharedKeys.v18263, maskMove225), (EN.Certificate.SharedKeys.v19164,
       maskMove869)]⟩,
     ⟨(blockIndex 25), (blockIndex 93), mark25, mark93, template189, [
       (EN.Certificate.SharedKeys.v18254, maskMove225), (EN.Certificate.SharedKeys.v19145,
       maskMove869)]⟩,
     ⟨(blockIndex 25), (blockIndex 94), mark25, mark94, template189, [
       (EN.Certificate.SharedKeys.v18266, maskMove225), (EN.Certificate.SharedKeys.v19169,
       maskMove869)]⟩,
     ⟨(blockIndex 25), (blockIndex 95), mark25, mark95, template189, [
       (EN.Certificate.SharedKeys.v18264, maskMove225), (EN.Certificate.SharedKeys.v19166,
       maskMove869)]⟩,
     ⟨(blockIndex 25), (blockIndex 96), mark25, mark96, template189, [
       (EN.Certificate.SharedKeys.v18265, maskMove225), (EN.Certificate.SharedKeys.v19167,
       maskMove869)]⟩,
     ⟨(blockIndex 25), (blockIndex 97), mark25, mark97, template190, [
       (EN.Certificate.SharedKeys.v18635, maskMove231), (EN.Certificate.SharedKeys.v19606,
       maskMove876)]⟩,
     ⟨(blockIndex 25), (blockIndex 98), mark25, mark98, template190, [
       (EN.Certificate.SharedKeys.v18643, maskMove231), (EN.Certificate.SharedKeys.v19616,
       maskMove876)]⟩] (by checked_rfl)

end Representatives3104

end EN.Certificate.ReplayFlagActions.Block313
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives3136


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 99), mark25, mark99, template190, [
      (EN.Certificate.SharedKeys.v18651, maskMove231), (EN.Certificate.SharedKeys.v19617,
      maskMove876)]⟩,
     ⟨(blockIndex 25), (blockIndex 100), mark25, mark100, template190, [
       (EN.Certificate.SharedKeys.v18653, maskMove231), (EN.Certificate.SharedKeys.v19623,
       maskMove876)]⟩,
     ⟨(blockIndex 25), (blockIndex 101), mark25, mark101, template190, [
       (EN.Certificate.SharedKeys.v18652, maskMove231), (EN.Certificate.SharedKeys.v19618,
       maskMove876)]⟩,
     ⟨(blockIndex 25), (blockIndex 102), mark25, mark102, template190, [
       (EN.Certificate.SharedKeys.v18655, maskMove231), (EN.Certificate.SharedKeys.v19620,
       maskMove876)]⟩,
     ⟨(blockIndex 25), (blockIndex 103), mark25, mark103, template190, [
       (EN.Certificate.SharedKeys.v18656, maskMove231), (EN.Certificate.SharedKeys.v19621,
       maskMove876)]⟩,
     ⟨(blockIndex 25), (blockIndex 104), mark25, mark104, template191, [
       (EN.Certificate.SharedKeys.v18681, maskMove234), (EN.Certificate.SharedKeys.v19672,
       maskMove879)]⟩,
     ⟨(blockIndex 25), (blockIndex 105), mark25, mark105, template191, [
       (EN.Certificate.SharedKeys.v18689, maskMove234), (EN.Certificate.SharedKeys.v19682,
       maskMove879)]⟩,
     ⟨(blockIndex 25), (blockIndex 106), mark25, mark106, template191, [
       (EN.Certificate.SharedKeys.v18690, maskMove235), (EN.Certificate.SharedKeys.v19683,
       maskMove879)]⟩,
     ⟨(blockIndex 25), (blockIndex 107), mark25, mark107, template191, [
       (EN.Certificate.SharedKeys.v18680, maskMove235), (EN.Certificate.SharedKeys.v19662,
       maskMove879)]⟩,
     ⟨(blockIndex 25), (blockIndex 108), mark25, mark108, template191, [
       (EN.Certificate.SharedKeys.v18694, maskMove235), (EN.Certificate.SharedKeys.v19689,
       maskMove879)]⟩,
     ⟨(blockIndex 25), (blockIndex 109), mark25, mark109, template191, [
       (EN.Certificate.SharedKeys.v18691, maskMove235), (EN.Certificate.SharedKeys.v19684,
       maskMove879)]⟩,
     ⟨(blockIndex 25), (blockIndex 110), mark25, mark110, template191, [
       (EN.Certificate.SharedKeys.v18692, maskMove235), (EN.Certificate.SharedKeys.v19686,
       maskMove879)]⟩,
     ⟨(blockIndex 25), (blockIndex 111), mark25, mark111, template191, [
       (EN.Certificate.SharedKeys.v18693, maskMove235), (EN.Certificate.SharedKeys.v19687,
       maskMove879)]⟩,
     ⟨(blockIndex 25), (blockIndex 168), mark25, mark168, template192, [
       (EN.Certificate.SharedKeys.v18942, maskMove457), (EN.Certificate.SharedKeys.v20034,
       maskMove1097)]⟩,
     ⟨(blockIndex 25), (blockIndex 169), mark25, mark169, template192, [
       (EN.Certificate.SharedKeys.v18955, maskMove457), (EN.Certificate.SharedKeys.v20041,
       maskMove1097)]⟩,
     ⟨(blockIndex 25), (blockIndex 171), mark25, mark171, template192, [
       (EN.Certificate.SharedKeys.v18951, maskMove457), (EN.Certificate.SharedKeys.v20045,
       maskMove1097)]⟩,
     ⟨(blockIndex 25), (blockIndex 172), mark25, mark172, template192, [
       (EN.Certificate.SharedKeys.v18959, maskMove457), (EN.Certificate.SharedKeys.v20043,
       maskMove1097)]⟩,
     ⟨(blockIndex 25), (blockIndex 174), mark25, mark174, template193, [
       (EN.Certificate.SharedKeys.v19409, maskMove460), (EN.Certificate.SharedKeys.v20073,
       maskMove1100)]⟩,
     ⟨(blockIndex 25), (blockIndex 175), mark25, mark175, template193, [
       (EN.Certificate.SharedKeys.v19428, maskMove460), (EN.Certificate.SharedKeys.v20080,
       maskMove1100)]⟩,
     ⟨(blockIndex 25), (blockIndex 177), mark25, mark177, template193, [
       (EN.Certificate.SharedKeys.v19424, maskMove460), (EN.Certificate.SharedKeys.v20066,
       maskMove1100)]⟩,
     ⟨(blockIndex 25), (blockIndex 178), mark25, mark178, template193, [
       (EN.Certificate.SharedKeys.v19420, maskMove460), (EN.Certificate.SharedKeys.v20084,
       maskMove1100)]⟩,
     ⟨(blockIndex 25), (blockIndex 179), mark25, mark179, template193, [
       (EN.Certificate.SharedKeys.v19432, maskMove460), (EN.Certificate.SharedKeys.v20082,
       maskMove1100)]⟩,
     ⟨(blockIndex 25), (blockIndex 181), mark25, mark181, template194, [
       (EN.Certificate.SharedKeys.v18991, maskMove467), (EN.Certificate.SharedKeys.v20363,
       maskMove1113)]⟩,
     ⟨(blockIndex 25), (blockIndex 182), mark25, mark182, template194, [
       (EN.Certificate.SharedKeys.v19010, maskMove467), (EN.Certificate.SharedKeys.v20371,
       maskMove1113)]⟩,
     ⟨(blockIndex 25), (blockIndex 184), mark25, mark184, template194, [
       (EN.Certificate.SharedKeys.v19006, maskMove467), (EN.Certificate.SharedKeys.v20375,
       maskMove1113)]⟩,
     ⟨(blockIndex 25), (blockIndex 185), mark25, mark185, template194, [
       (EN.Certificate.SharedKeys.v18997, maskMove467), (EN.Certificate.SharedKeys.v20366,
       maskMove1114)]⟩,
     ⟨(blockIndex 25), (blockIndex 186), mark25, mark186, template194, [
       (EN.Certificate.SharedKeys.v19014, maskMove467), (EN.Certificate.SharedKeys.v20373,
       maskMove1113)]⟩,
     ⟨(blockIndex 25), (blockIndex 188), mark25, mark188, template195, [
       (EN.Certificate.SharedKeys.v19472, maskMove472), (EN.Certificate.SharedKeys.v20392,
       maskMove1117)]⟩,
     ⟨(blockIndex 25), (blockIndex 189), mark25, mark189, template195, [
       (EN.Certificate.SharedKeys.v19498, maskMove472), (EN.Certificate.SharedKeys.v20400,
       maskMove1117)]⟩,
     ⟨(blockIndex 25), (blockIndex 191), mark25, mark191, template195, [
       (EN.Certificate.SharedKeys.v19494, maskMove472), (EN.Certificate.SharedKeys.v20387,
       maskMove1117)]⟩,
     ⟨(blockIndex 25), (blockIndex 192), mark25, mark192, template195, [
       (EN.Certificate.SharedKeys.v19490, maskMove472), (EN.Certificate.SharedKeys.v20404,
       maskMove1117)]⟩,
     ⟨(blockIndex 25), (blockIndex 193), mark25, mark193, template195, [
       (EN.Certificate.SharedKeys.v19479, maskMove472), (EN.Certificate.SharedKeys.v20395,
       maskMove1118)]⟩] (by checked_rfl)

end Representatives3136

namespace Representatives3168


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 194), mark25, mark194, template195, [
      (EN.Certificate.SharedKeys.v19502, maskMove472), (EN.Certificate.SharedKeys.v20402,
      maskMove1117)]⟩,
     ⟨(blockIndex 25), (blockIndex 196), mark25, mark196, template196, [
       (EN.Certificate.SharedKeys.v20136, maskMove509), (EN.Certificate.SharedKeys.v20487,
       maskMove1171)]⟩,
     ⟨(blockIndex 25), (blockIndex 197), mark25, mark197, template196, [
       (EN.Certificate.SharedKeys.v20143, maskMove509), (EN.Certificate.SharedKeys.v20492,
       maskMove1171)]⟩,
     ⟨(blockIndex 25), (blockIndex 199), mark25, mark199, template196, [
       (EN.Certificate.SharedKeys.v20146, maskMove509), (EN.Certificate.SharedKeys.v20494,
       maskMove1171)]⟩,
     ⟨(blockIndex 25), (blockIndex 200), mark25, mark200, template196, [
       (EN.Certificate.SharedKeys.v20144, maskMove509), (EN.Certificate.SharedKeys.v20474,
       maskMove1171)]⟩,
     ⟨(blockIndex 25), (blockIndex 201), mark25, mark201, template196, [
       (EN.Certificate.SharedKeys.v20145, maskMove509), (EN.Certificate.SharedKeys.v20481,
       maskMove1171)]⟩,
     ⟨(blockIndex 25), (blockIndex 203), mark25, mark203, template197, [
       (EN.Certificate.SharedKeys.v20175, maskMove512), (EN.Certificate.SharedKeys.v20535,
       maskMove1176)]⟩,
     ⟨(blockIndex 25), (blockIndex 204), mark25, mark204, template197, [
       (EN.Certificate.SharedKeys.v20182, maskMove512), (EN.Certificate.SharedKeys.v20540,
       maskMove1176)]⟩,
     ⟨(blockIndex 25), (blockIndex 206), mark25, mark206, template197, [
       (EN.Certificate.SharedKeys.v20168, maskMove512), (EN.Certificate.SharedKeys.v20507,
       maskMove1176)]⟩,
     ⟨(blockIndex 25), (blockIndex 207), mark25, mark207, template197, [
       (EN.Certificate.SharedKeys.v20185, maskMove512), (EN.Certificate.SharedKeys.v20542,
       maskMove1176)]⟩,
     ⟨(blockIndex 25), (blockIndex 208), mark25, mark208, template197, [
       (EN.Certificate.SharedKeys.v20183, maskMove512), (EN.Certificate.SharedKeys.v20522,
       maskMove1176)]⟩,
     ⟨(blockIndex 25), (blockIndex 209), mark25, mark209, template197, [
       (EN.Certificate.SharedKeys.v20184, maskMove512), (EN.Certificate.SharedKeys.v20529,
       maskMove1176)]⟩,
     ⟨(blockIndex 25), (blockIndex 211), mark25, mark211, template198, [
       (EN.Certificate.SharedKeys.v20415, maskMove517), (EN.Certificate.SharedKeys.v20583,
       maskMove1189)]⟩,
     ⟨(blockIndex 25), (blockIndex 212), mark25, mark212, template198, [
       (EN.Certificate.SharedKeys.v20423, maskMove517), (EN.Certificate.SharedKeys.v20588,
       maskMove1189)]⟩,
     ⟨(blockIndex 25), (blockIndex 214), mark25, mark214, template198, [
       (EN.Certificate.SharedKeys.v20426, maskMove517), (EN.Certificate.SharedKeys.v20590,
       maskMove1189)]⟩,
     ⟨(blockIndex 25), (blockIndex 215), mark25, mark215, template198, [
       (EN.Certificate.SharedKeys.v20418, maskMove518), (EN.Certificate.SharedKeys.v20555,
       maskMove1189)]⟩,
     ⟨(blockIndex 25), (blockIndex 216), mark25, mark216, template198, [
       (EN.Certificate.SharedKeys.v20424, maskMove517), (EN.Certificate.SharedKeys.v20570,
       maskMove1189)]⟩,
     ⟨(blockIndex 25), (blockIndex 217), mark25, mark217, template198, [
       (EN.Certificate.SharedKeys.v20425, maskMove517), (EN.Certificate.SharedKeys.v20577,
       maskMove1189)]⟩,
     ⟨(blockIndex 25), (blockIndex 219), mark25, mark219, template199, [
       (EN.Certificate.SharedKeys.v20442, maskMove521), (EN.Certificate.SharedKeys.v20641,
       maskMove1197)]⟩,
     ⟨(blockIndex 25), (blockIndex 220), mark25, mark220, template199, [
       (EN.Certificate.SharedKeys.v20450, maskMove521), (EN.Certificate.SharedKeys.v20646,
       maskMove1197)]⟩,
     ⟨(blockIndex 25), (blockIndex 222), mark25, mark222, template199, [
       (EN.Certificate.SharedKeys.v20438, maskMove521), (EN.Certificate.SharedKeys.v20604,
       maskMove1197)]⟩,
     ⟨(blockIndex 25), (blockIndex 223), mark25, mark223, template199, [
       (EN.Certificate.SharedKeys.v20453, maskMove521), (EN.Certificate.SharedKeys.v20648,
       maskMove1197)]⟩,
     ⟨(blockIndex 25), (blockIndex 224), mark25, mark224, template199, [
       (EN.Certificate.SharedKeys.v20445, maskMove522), (EN.Certificate.SharedKeys.v20613,
       maskMove1197)]⟩,
     ⟨(blockIndex 25), (blockIndex 225), mark25, mark225, template199, [
       (EN.Certificate.SharedKeys.v20451, maskMove521), (EN.Certificate.SharedKeys.v20628,
       maskMove1197)]⟩,
     ⟨(blockIndex 25), (blockIndex 226), mark25, mark226, template199, [
       (EN.Certificate.SharedKeys.v20452, maskMove521), (EN.Certificate.SharedKeys.v20635,
       maskMove1197)]⟩,
     ⟨(blockIndex 26), (blockIndex 26), mark26, mark26, template177, [
       (EN.Certificate.SharedKeys.v16064, maskMove101), (EN.Certificate.SharedKeys.v16507,
       maskMove765)]⟩,
     ⟨(blockIndex 26), (blockIndex 27), mark26, mark27, template177, [
       (EN.Certificate.SharedKeys.v16063, maskMove102), (EN.Certificate.SharedKeys.v16505,
       maskMove766)]⟩,
     ⟨(blockIndex 26), (blockIndex 28), mark26, mark28, template178, [
       (EN.Certificate.SharedKeys.v03994, maskMove16)]⟩,
     ⟨(blockIndex 26), (blockIndex 29), mark26, mark29, template179, [
       (EN.Certificate.SharedKeys.v16285, maskMove112), (EN.Certificate.SharedKeys.v17683,
       maskMove772)]⟩,
     ⟨(blockIndex 26), (blockIndex 30), mark26, mark30, template178, [
       (EN.Certificate.SharedKeys.v04046, maskMove16)]⟩,
     ⟨(blockIndex 26), (blockIndex 31), mark26, mark31, template179, [
       (EN.Certificate.SharedKeys.v16295, maskMove112), (EN.Certificate.SharedKeys.v17689,
       maskMove772)]⟩,
     ⟨(blockIndex 26), (blockIndex 34), mark26, mark34, template178, [
       (EN.Certificate.SharedKeys.v04064, maskMove16)]⟩] (by checked_rfl)

end Representatives3168

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives3200


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 35), mark26, mark35, template179, [
      (EN.Certificate.SharedKeys.v16298, maskMove112), (EN.Certificate.SharedKeys.v17694,
      maskMove772)]⟩,
     ⟨(blockIndex 26), (blockIndex 36), mark26, mark36, template179, [
       (EN.Certificate.SharedKeys.v16299, maskMove112), (EN.Certificate.SharedKeys.v17696,
       maskMove772)]⟩,
     ⟨(blockIndex 26), (blockIndex 37), mark26, mark37, template180, [
       (EN.Certificate.SharedKeys.v16351, maskMove114), (EN.Certificate.SharedKeys.v17703,
       maskMove778)]⟩,
     ⟨(blockIndex 26), (blockIndex 38), mark26, mark38, template180, [
       (EN.Certificate.SharedKeys.v16367, maskMove114), (EN.Certificate.SharedKeys.v17713,
       maskMove778)]⟩,
     ⟨(blockIndex 26), (blockIndex 40), mark26, mark40, template180, [
       (EN.Certificate.SharedKeys.v16357, maskMove114), (EN.Certificate.SharedKeys.v17705,
       maskMove779)]⟩,
     ⟨(blockIndex 26), (blockIndex 41), mark26, mark41, template180, [
       (EN.Certificate.SharedKeys.v16370, maskMove114), (EN.Certificate.SharedKeys.v17718,
       maskMove778)]⟩,
     ⟨(blockIndex 26), (blockIndex 42), mark26, mark42, template180, [
       (EN.Certificate.SharedKeys.v16372, maskMove114), (EN.Certificate.SharedKeys.v17719,
       maskMove778)]⟩,
     ⟨(blockIndex 26), (blockIndex 43), mark26, mark43, template181, [
       (EN.Certificate.SharedKeys.v16530, maskMove127), (EN.Certificate.SharedKeys.v17791,
       maskMove784)]⟩,
     ⟨(blockIndex 26), (blockIndex 44), mark26, mark44, template181, [
       (EN.Certificate.SharedKeys.v16540, maskMove127), (EN.Certificate.SharedKeys.v17805,
       maskMove784)]⟩,
     ⟨(blockIndex 26), (blockIndex 46), mark26, mark46, template181, [
       (EN.Certificate.SharedKeys.v16543, maskMove127), (EN.Certificate.SharedKeys.v17817,
       maskMove784)]⟩,
     ⟨(blockIndex 26), (blockIndex 47), mark26, mark47, template181, [
       (EN.Certificate.SharedKeys.v16544, maskMove127), (EN.Certificate.SharedKeys.v17810,
       maskMove784)]⟩,
     ⟨(blockIndex 26), (blockIndex 48), mark26, mark48, template181, [
       (EN.Certificate.SharedKeys.v16546, maskMove127), (EN.Certificate.SharedKeys.v17819,
       maskMove784)]⟩,
     ⟨(blockIndex 26), (blockIndex 49), mark26, mark49, template182, [
       (EN.Certificate.SharedKeys.v16584, maskMove130), (EN.Certificate.SharedKeys.v17829,
       maskMove789)]⟩,
     ⟨(blockIndex 26), (blockIndex 50), mark26, mark50, template182, [
       (EN.Certificate.SharedKeys.v16603, maskMove130), (EN.Certificate.SharedKeys.v17841,
       maskMove789)]⟩,
     ⟨(blockIndex 26), (blockIndex 52), mark26, mark52, template182, [
       (EN.Certificate.SharedKeys.v16591, maskMove130), (EN.Certificate.SharedKeys.v17831,
       maskMove790)]⟩,
     ⟨(blockIndex 26), (blockIndex 53), mark26, mark53, template182, [
       (EN.Certificate.SharedKeys.v16610, maskMove130), (EN.Certificate.SharedKeys.v17849,
       maskMove789)]⟩,
     ⟨(blockIndex 26), (blockIndex 54), mark26, mark54, template182, [
       (EN.Certificate.SharedKeys.v16607, maskMove130), (EN.Certificate.SharedKeys.v17844,
       maskMove789)]⟩,
     ⟨(blockIndex 26), (blockIndex 55), mark26, mark55, template182, [
       (EN.Certificate.SharedKeys.v16612, maskMove130), (EN.Certificate.SharedKeys.v17850,
       maskMove789)]⟩,
     ⟨(blockIndex 26), (blockIndex 56), mark26, mark56, template183, [
       (EN.Certificate.SharedKeys.v03993, maskMove17)]⟩,
     ⟨(blockIndex 26), (blockIndex 57), mark26, mark57, template184, [
       (EN.Certificate.SharedKeys.v16699, maskMove164), (EN.Certificate.SharedKeys.v18088,
       maskMove826)]⟩,
     ⟨(blockIndex 26), (blockIndex 58), mark26, mark58, template183, [
       (EN.Certificate.SharedKeys.v04045, maskMove16)]⟩,
     ⟨(blockIndex 26), (blockIndex 59), mark26, mark59, template184, [
       (EN.Certificate.SharedKeys.v16705, maskMove164), (EN.Certificate.SharedKeys.v18101,
       maskMove826)]⟩,
     ⟨(blockIndex 26), (blockIndex 60), mark26, mark60, template183, [
       (EN.Certificate.SharedKeys.v04044, maskMove17)]⟩,
     ⟨(blockIndex 26), (blockIndex 61), mark26, mark61, template184, [
       (EN.Certificate.SharedKeys.v16714, maskMove164), (EN.Certificate.SharedKeys.v18106,
       maskMove826)]⟩,
     ⟨(blockIndex 26), (blockIndex 62), mark26, mark62, template183, [
       (EN.Certificate.SharedKeys.v04063, maskMove17)]⟩,
     ⟨(blockIndex 26), (blockIndex 63), mark26, mark63, template184, [
       (EN.Certificate.SharedKeys.v16719, maskMove164), (EN.Certificate.SharedKeys.v18113,
       maskMove826)]⟩,
     ⟨(blockIndex 26), (blockIndex 64), mark26, mark64, template184, [
       (EN.Certificate.SharedKeys.v16720, maskMove164), (EN.Certificate.SharedKeys.v18115,
       maskMove826)]⟩,
     ⟨(blockIndex 26), (blockIndex 65), mark26, mark65, template185, [
       (EN.Certificate.SharedKeys.v16749, maskMove169), (EN.Certificate.SharedKeys.v18161,
       maskMove828)]⟩,
     ⟨(blockIndex 26), (blockIndex 66), mark26, mark66, template185, [
       (EN.Certificate.SharedKeys.v16756, maskMove169), (EN.Certificate.SharedKeys.v18182,
       maskMove828)]⟩,
     ⟨(blockIndex 26), (blockIndex 67), mark26, mark67, template185, [
       (EN.Certificate.SharedKeys.v16765, maskMove169), (EN.Certificate.SharedKeys.v18187,
       maskMove828)]⟩,
     ⟨(blockIndex 26), (blockIndex 68), mark26, mark68, template185, [
       (EN.Certificate.SharedKeys.v16756, maskMove170), (EN.Certificate.SharedKeys.v18169,
       maskMove828)]⟩,
     ⟨(blockIndex 26), (blockIndex 69), mark26, mark69, template185, [
       (EN.Certificate.SharedKeys.v16770, maskMove169), (EN.Certificate.SharedKeys.v18194,
       maskMove828)]⟩] (by checked_rfl)

end Representatives3200

namespace Representatives3232


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 70), mark26, mark70, template185, [
      (EN.Certificate.SharedKeys.v16771, maskMove169), (EN.Certificate.SharedKeys.v18196,
      maskMove828)]⟩,
     ⟨(blockIndex 26), (blockIndex 71), mark26, mark71, template186, [
       (EN.Certificate.SharedKeys.v16915, maskMove178), (EN.Certificate.SharedKeys.v18473,
       maskMove834)]⟩,
     ⟨(blockIndex 26), (blockIndex 72), mark26, mark72, template186, [
       (EN.Certificate.SharedKeys.v16922, maskMove177), (EN.Certificate.SharedKeys.v18488,
       maskMove834)]⟩,
     ⟨(blockIndex 26), (blockIndex 73), mark26, mark73, template186, [
       (EN.Certificate.SharedKeys.v16930, maskMove177), (EN.Certificate.SharedKeys.v18494,
       maskMove834)]⟩,
     ⟨(blockIndex 26), (blockIndex 74), mark26, mark74, template186, [
       (EN.Certificate.SharedKeys.v16929, maskMove178), (EN.Certificate.SharedKeys.v18506,
       maskMove834)]⟩,
     ⟨(blockIndex 26), (blockIndex 75), mark26, mark75, template186, [
       (EN.Certificate.SharedKeys.v16919, maskMove178), (EN.Certificate.SharedKeys.v18499,
       maskMove834)]⟩,
     ⟨(blockIndex 26), (blockIndex 76), mark26, mark76, template186, [
       (EN.Certificate.SharedKeys.v16931, maskMove178), (EN.Certificate.SharedKeys.v18508,
       maskMove834)]⟩,
     ⟨(blockIndex 26), (blockIndex 77), mark26, mark77, template187, [
       (EN.Certificate.SharedKeys.v16976, maskMove181), (EN.Certificate.SharedKeys.v18564,
       maskMove837)]⟩,
     ⟨(blockIndex 26), (blockIndex 78), mark26, mark78, template187, [
       (EN.Certificate.SharedKeys.v16991, maskMove181), (EN.Certificate.SharedKeys.v18588,
       maskMove837)]⟩,
     ⟨(blockIndex 26), (blockIndex 79), mark26, mark79, template187, [
       (EN.Certificate.SharedKeys.v17002, maskMove181), (EN.Certificate.SharedKeys.v18594,
       maskMove837)]⟩,
     ⟨(blockIndex 26), (blockIndex 80), mark26, mark80, template187, [
       (EN.Certificate.SharedKeys.v16984, maskMove181), (EN.Certificate.SharedKeys.v18573,
       maskMove837)]⟩,
     ⟨(blockIndex 26), (blockIndex 81), mark26, mark81, template187, [
       (EN.Certificate.SharedKeys.v17011, maskMove181), (EN.Certificate.SharedKeys.v18606,
       maskMove837)]⟩,
     ⟨(blockIndex 26), (blockIndex 82), mark26, mark82, template187, [
       (EN.Certificate.SharedKeys.v17006, maskMove181), (EN.Certificate.SharedKeys.v18599,
       maskMove837)]⟩,
     ⟨(blockIndex 26), (blockIndex 83), mark26, mark83, template187, [
       (EN.Certificate.SharedKeys.v17012, maskMove181), (EN.Certificate.SharedKeys.v18608,
       maskMove837)]⟩,
     ⟨(blockIndex 26), (blockIndex 84), mark26, mark84, template188, [
       (EN.Certificate.SharedKeys.v18220, maskMove222), (EN.Certificate.SharedKeys.v19106,
       maskMove866)]⟩,
     ⟨(blockIndex 26), (blockIndex 85), mark26, mark85, template188, [
       (EN.Certificate.SharedKeys.v18227, maskMove222), (EN.Certificate.SharedKeys.v19121,
       maskMove866)]⟩,
     ⟨(blockIndex 26), (blockIndex 86), mark26, mark86, template188, [
       (EN.Certificate.SharedKeys.v18238, maskMove222), (EN.Certificate.SharedKeys.v19127,
       maskMove866)]⟩,
     ⟨(blockIndex 26), (blockIndex 87), mark26, mark87, template188, [
       (EN.Certificate.SharedKeys.v18242, maskMove222), (EN.Certificate.SharedKeys.v19142,
       maskMove866)]⟩,
     ⟨(blockIndex 26), (blockIndex 88), mark26, mark88, template188, [
       (EN.Certificate.SharedKeys.v18244, maskMove222), (EN.Certificate.SharedKeys.v19136,
       maskMove866)]⟩,
     ⟨(blockIndex 26), (blockIndex 89), mark26, mark89, template188, [
       (EN.Certificate.SharedKeys.v18245, maskMove222), (EN.Certificate.SharedKeys.v19139,
       maskMove866)]⟩,
     ⟨(blockIndex 26), (blockIndex 90), mark26, mark90, template189, [
       (EN.Certificate.SharedKeys.v18257, maskMove224), (EN.Certificate.SharedKeys.v19161,
       maskMove869)]⟩,
     ⟨(blockIndex 26), (blockIndex 91), mark26, mark91, template189, [
       (EN.Certificate.SharedKeys.v18264, maskMove224), (EN.Certificate.SharedKeys.v19176,
       maskMove869)]⟩,
     ⟨(blockIndex 26), (blockIndex 92), mark26, mark92, template189, [
       (EN.Certificate.SharedKeys.v18269, maskMove224), (EN.Certificate.SharedKeys.v19182,
       maskMove869)]⟩,
     ⟨(blockIndex 26), (blockIndex 93), mark26, mark93, template189, [
       (EN.Certificate.SharedKeys.v18259, maskMove225), (EN.Certificate.SharedKeys.v19152,
       maskMove869)]⟩,
     ⟨(blockIndex 26), (blockIndex 94), mark26, mark94, template189, [
       (EN.Certificate.SharedKeys.v18271, maskMove224), (EN.Certificate.SharedKeys.v19197,
       maskMove869)]⟩,
     ⟨(blockIndex 26), (blockIndex 95), mark26, mark95, template189, [
       (EN.Certificate.SharedKeys.v18273, maskMove224), (EN.Certificate.SharedKeys.v19191,
       maskMove869)]⟩,
     ⟨(blockIndex 26), (blockIndex 96), mark26, mark96, template189, [
       (EN.Certificate.SharedKeys.v18274, maskMove224), (EN.Certificate.SharedKeys.v19194,
       maskMove869)]⟩,
     ⟨(blockIndex 26), (blockIndex 97), mark26, mark97, template190, [
       (EN.Certificate.SharedKeys.v18638, maskMove231), (EN.Certificate.SharedKeys.v19614,
       maskMove876)]⟩,
     ⟨(blockIndex 26), (blockIndex 98), mark26, mark98, template190, [
       (EN.Certificate.SharedKeys.v18646, maskMove231), (EN.Certificate.SharedKeys.v19631,
       maskMove876)]⟩,
     ⟨(blockIndex 26), (blockIndex 99), mark26, mark99, template190, [
       (EN.Certificate.SharedKeys.v18659, maskMove231), (EN.Certificate.SharedKeys.v19638,
       maskMove876)]⟩,
     ⟨(blockIndex 26), (blockIndex 100), mark26, mark100, template190, [
       (EN.Certificate.SharedKeys.v18668, maskMove231), (EN.Certificate.SharedKeys.v19659,
       maskMove876)]⟩,
     ⟨(blockIndex 26), (blockIndex 101), mark26, mark101, template190, [
       (EN.Certificate.SharedKeys.v18664, maskMove231), (EN.Certificate.SharedKeys.v19644,
       maskMove876)]⟩] (by checked_rfl)

end Representatives3232

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives3264


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 102), mark26, mark102, template190, [
      (EN.Certificate.SharedKeys.v18670, maskMove231), (EN.Certificate.SharedKeys.v19653,
      maskMove876)]⟩,
     ⟨(blockIndex 26), (blockIndex 103), mark26, mark103, template190, [
       (EN.Certificate.SharedKeys.v18671, maskMove231), (EN.Certificate.SharedKeys.v19656,
       maskMove876)]⟩,
     ⟨(blockIndex 26), (blockIndex 104), mark26, mark104, template191, [
       (EN.Certificate.SharedKeys.v18684, maskMove234), (EN.Certificate.SharedKeys.v19680,
       maskMove879)]⟩,
     ⟨(blockIndex 26), (blockIndex 105), mark26, mark105, template191, [
       (EN.Certificate.SharedKeys.v18692, maskMove234), (EN.Certificate.SharedKeys.v19697,
       maskMove879)]⟩,
     ⟨(blockIndex 26), (blockIndex 106), mark26, mark106, template191, [
       (EN.Certificate.SharedKeys.v18698, maskMove234), (EN.Certificate.SharedKeys.v19704,
       maskMove879)]⟩,
     ⟨(blockIndex 26), (blockIndex 107), mark26, mark107, template191, [
       (EN.Certificate.SharedKeys.v18686, maskMove235), (EN.Certificate.SharedKeys.v19670,
       maskMove879)]⟩,
     ⟨(blockIndex 26), (blockIndex 108), mark26, mark108, template191, [
       (EN.Certificate.SharedKeys.v18703, maskMove234), (EN.Certificate.SharedKeys.v19725,
       maskMove879)]⟩,
     ⟨(blockIndex 26), (blockIndex 109), mark26, mark109, template191, [
       (EN.Certificate.SharedKeys.v18701, maskMove234), (EN.Certificate.SharedKeys.v19710,
       maskMove879)]⟩,
     ⟨(blockIndex 26), (blockIndex 110), mark26, mark110, template191, [
       (EN.Certificate.SharedKeys.v18705, maskMove234), (EN.Certificate.SharedKeys.v19719,
       maskMove879)]⟩,
     ⟨(blockIndex 26), (blockIndex 111), mark26, mark111, template191, [
       (EN.Certificate.SharedKeys.v18706, maskMove234), (EN.Certificate.SharedKeys.v19722,
       maskMove879)]⟩,
     ⟨(blockIndex 26), (blockIndex 168), mark26, mark168, template192, [
       (EN.Certificate.SharedKeys.v18940, maskMove457), (EN.Certificate.SharedKeys.v20039,
       maskMove1097)]⟩,
     ⟨(blockIndex 26), (blockIndex 169), mark26, mark169, template192, [
       (EN.Certificate.SharedKeys.v18950, maskMove457), (EN.Certificate.SharedKeys.v20052,
       maskMove1097)]⟩,
     ⟨(blockIndex 26), (blockIndex 171), mark26, mark171, template192, [
       (EN.Certificate.SharedKeys.v18949, maskMove457), (EN.Certificate.SharedKeys.v20063,
       maskMove1097)]⟩,
     ⟨(blockIndex 26), (blockIndex 172), mark26, mark172, template192, [
       (EN.Certificate.SharedKeys.v18952, maskMove457), (EN.Certificate.SharedKeys.v20060,
       maskMove1097)]⟩,
     ⟨(blockIndex 26), (blockIndex 174), mark26, mark174, template193, [
       (EN.Certificate.SharedKeys.v19406, maskMove460), (EN.Certificate.SharedKeys.v20078,
       maskMove1100)]⟩,
     ⟨(blockIndex 26), (blockIndex 175), mark26, mark175, template193, [
       (EN.Certificate.SharedKeys.v19419, maskMove460), (EN.Certificate.SharedKeys.v20091,
       maskMove1100)]⟩,
     ⟨(blockIndex 26), (blockIndex 177), mark26, mark177, template193, [
       (EN.Certificate.SharedKeys.v19418, maskMove460), (EN.Certificate.SharedKeys.v20071,
       maskMove1100)]⟩,
     ⟨(blockIndex 26), (blockIndex 178), mark26, mark178, template193, [
       (EN.Certificate.SharedKeys.v19417, maskMove460), (EN.Certificate.SharedKeys.v20102,
       maskMove1100)]⟩,
     ⟨(blockIndex 26), (blockIndex 179), mark26, mark179, template193, [
       (EN.Certificate.SharedKeys.v19421, maskMove460), (EN.Certificate.SharedKeys.v20099,
       maskMove1100)]⟩,
     ⟨(blockIndex 26), (blockIndex 181), mark26, mark181, template194, [
       (EN.Certificate.SharedKeys.v18989, maskMove467), (EN.Certificate.SharedKeys.v20369,
       maskMove1113)]⟩,
     ⟨(blockIndex 26), (blockIndex 182), mark26, mark182, template194, [
       (EN.Certificate.SharedKeys.v19005, maskMove467), (EN.Certificate.SharedKeys.v20381,
       maskMove1113)]⟩,
     ⟨(blockIndex 26), (blockIndex 184), mark26, mark184, template194, [
       (EN.Certificate.SharedKeys.v19004, maskMove467), (EN.Certificate.SharedKeys.v20384,
       maskMove1113)]⟩,
     ⟨(blockIndex 26), (blockIndex 185), mark26, mark185, template194, [
       (EN.Certificate.SharedKeys.v18995, maskMove467), (EN.Certificate.SharedKeys.v20369,
       maskMove1114)]⟩,
     ⟨(blockIndex 26), (blockIndex 186), mark26, mark186, template194, [
       (EN.Certificate.SharedKeys.v19007, maskMove467), (EN.Certificate.SharedKeys.v20381,
       maskMove1114)]⟩,
     ⟨(blockIndex 26), (blockIndex 188), mark26, mark188, template195, [
       (EN.Certificate.SharedKeys.v19469, maskMove472), (EN.Certificate.SharedKeys.v20398,
       maskMove1117)]⟩,
     ⟨(blockIndex 26), (blockIndex 189), mark26, mark189, template195, [
       (EN.Certificate.SharedKeys.v19489, maskMove472), (EN.Certificate.SharedKeys.v20410,
       maskMove1117)]⟩,
     ⟨(blockIndex 26), (blockIndex 191), mark26, mark191, template195, [
       (EN.Certificate.SharedKeys.v19488, maskMove472), (EN.Certificate.SharedKeys.v20390,
       maskMove1117)]⟩,
     ⟨(blockIndex 26), (blockIndex 192), mark26, mark192, template195, [
       (EN.Certificate.SharedKeys.v19487, maskMove472), (EN.Certificate.SharedKeys.v20413,
       maskMove1117)]⟩,
     ⟨(blockIndex 26), (blockIndex 193), mark26, mark193, template195, [
       (EN.Certificate.SharedKeys.v19476, maskMove472), (EN.Certificate.SharedKeys.v20398,
       maskMove1118)]⟩,
     ⟨(blockIndex 26), (blockIndex 194), mark26, mark194, template195, [
       (EN.Certificate.SharedKeys.v19491, maskMove472), (EN.Certificate.SharedKeys.v20410,
       maskMove1118)]⟩,
     ⟨(blockIndex 26), (blockIndex 196), mark26, mark196, template196, [
       (EN.Certificate.SharedKeys.v20140, maskMove509), (EN.Certificate.SharedKeys.v20490,
       maskMove1171)]⟩,
     ⟨(blockIndex 26), (blockIndex 197), mark26, mark197, template196, [
       (EN.Certificate.SharedKeys.v20153, maskMove509), (EN.Certificate.SharedKeys.v20498,
       maskMove1171)]⟩] (by checked_rfl)

end Representatives3264

namespace Representatives3296


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 199), mark26, mark199, template196, [
      (EN.Certificate.SharedKeys.v20163, maskMove509), (EN.Certificate.SharedKeys.v20501,
      maskMove1171)]⟩,
     ⟨(blockIndex 26), (blockIndex 200), mark26, mark200, template196, [
       (EN.Certificate.SharedKeys.v20157, maskMove509), (EN.Certificate.SharedKeys.v20477,
       maskMove1171)]⟩,
     ⟨(blockIndex 26), (blockIndex 201), mark26, mark201, template196, [
       (EN.Certificate.SharedKeys.v20161, maskMove509), (EN.Certificate.SharedKeys.v20485,
       maskMove1171)]⟩,
     ⟨(blockIndex 26), (blockIndex 203), mark26, mark203, template197, [
       (EN.Certificate.SharedKeys.v20179, maskMove512), (EN.Certificate.SharedKeys.v20538,
       maskMove1176)]⟩,
     ⟨(blockIndex 26), (blockIndex 204), mark26, mark204, template197, [
       (EN.Certificate.SharedKeys.v20192, maskMove512), (EN.Certificate.SharedKeys.v20546,
       maskMove1176)]⟩,
     ⟨(blockIndex 26), (blockIndex 206), mark26, mark206, template197, [
       (EN.Certificate.SharedKeys.v20172, maskMove512), (EN.Certificate.SharedKeys.v20510,
       maskMove1176)]⟩,
     ⟨(blockIndex 26), (blockIndex 207), mark26, mark207, template197, [
       (EN.Certificate.SharedKeys.v20202, maskMove512), (EN.Certificate.SharedKeys.v20549,
       maskMove1176)]⟩,
     ⟨(blockIndex 26), (blockIndex 208), mark26, mark208, template197, [
       (EN.Certificate.SharedKeys.v20196, maskMove512), (EN.Certificate.SharedKeys.v20525,
       maskMove1176)]⟩,
     ⟨(blockIndex 26), (blockIndex 209), mark26, mark209, template197, [
       (EN.Certificate.SharedKeys.v20200, maskMove512), (EN.Certificate.SharedKeys.v20533,
       maskMove1176)]⟩,
     ⟨(blockIndex 26), (blockIndex 211), mark26, mark211, template198, [
       (EN.Certificate.SharedKeys.v20420, maskMove517), (EN.Certificate.SharedKeys.v20586,
       maskMove1189)]⟩,
     ⟨(blockIndex 26), (blockIndex 212), mark26, mark212, template198, [
       (EN.Certificate.SharedKeys.v20432, maskMove517), (EN.Certificate.SharedKeys.v20594,
       maskMove1189)]⟩,
     ⟨(blockIndex 26), (blockIndex 214), mark26, mark214, template198, [
       (EN.Certificate.SharedKeys.v20434, maskMove517), (EN.Certificate.SharedKeys.v20597,
       maskMove1189)]⟩,
     ⟨(blockIndex 26), (blockIndex 215), mark26, mark215, template198, [
       (EN.Certificate.SharedKeys.v20421, maskMove518), (EN.Certificate.SharedKeys.v20558,
       maskMove1189)]⟩,
     ⟨(blockIndex 26), (blockIndex 216), mark26, mark216, template198, [
       (EN.Certificate.SharedKeys.v20427, maskMove518), (EN.Certificate.SharedKeys.v20573,
       maskMove1189)]⟩,
     ⟨(blockIndex 26), (blockIndex 217), mark26, mark217, template198, [
       (EN.Certificate.SharedKeys.v20433, maskMove518), (EN.Certificate.SharedKeys.v20581,
       maskMove1189)]⟩,
     ⟨(blockIndex 26), (blockIndex 219), mark26, mark219, template199, [
       (EN.Certificate.SharedKeys.v20447, maskMove521), (EN.Certificate.SharedKeys.v20644,
       maskMove1197)]⟩,
     ⟨(blockIndex 26), (blockIndex 220), mark26, mark220, template199, [
       (EN.Certificate.SharedKeys.v20459, maskMove521), (EN.Certificate.SharedKeys.v20652,
       maskMove1197)]⟩,
     ⟨(blockIndex 26), (blockIndex 222), mark26, mark222, template199, [
       (EN.Certificate.SharedKeys.v20440, maskMove521), (EN.Certificate.SharedKeys.v20607,
       maskMove1197)]⟩,
     ⟨(blockIndex 26), (blockIndex 223), mark26, mark223, template199, [
       (EN.Certificate.SharedKeys.v20461, maskMove521), (EN.Certificate.SharedKeys.v20655,
       maskMove1197)]⟩,
     ⟨(blockIndex 26), (blockIndex 224), mark26, mark224, template199, [
       (EN.Certificate.SharedKeys.v20448, maskMove522), (EN.Certificate.SharedKeys.v20616,
       maskMove1197)]⟩,
     ⟨(blockIndex 26), (blockIndex 225), mark26, mark225, template199, [
       (EN.Certificate.SharedKeys.v20454, maskMove522), (EN.Certificate.SharedKeys.v20631,
       maskMove1197)]⟩,
     ⟨(blockIndex 26), (blockIndex 226), mark26, mark226, template199, [
       (EN.Certificate.SharedKeys.v20460, maskMove522), (EN.Certificate.SharedKeys.v20639,
       maskMove1197)]⟩,
     ⟨(blockIndex 27), (blockIndex 27), mark27, mark27, template177, [
       (EN.Certificate.SharedKeys.v16062, maskMove101), (EN.Certificate.SharedKeys.v16504,
       maskMove765)]⟩,
     ⟨(blockIndex 27), (blockIndex 28), mark27, mark28, template178, [
       (EN.Certificate.SharedKeys.v03988, maskMove16)]⟩,
     ⟨(blockIndex 27), (blockIndex 29), mark27, mark29, template179, [
       (EN.Certificate.SharedKeys.v16287, maskMove112), (EN.Certificate.SharedKeys.v17682,
       maskMove772)]⟩,
     ⟨(blockIndex 27), (blockIndex 30), mark27, mark30, template178, [
       (EN.Certificate.SharedKeys.v04039, maskMove16)]⟩,
     ⟨(blockIndex 27), (blockIndex 31), mark27, mark31, template179, [
       (EN.Certificate.SharedKeys.v16297, maskMove112), (EN.Certificate.SharedKeys.v17688,
       maskMove772)]⟩,
     ⟨(blockIndex 27), (blockIndex 34), mark27, mark34, template178, [
       (EN.Certificate.SharedKeys.v04058, maskMove16)]⟩,
     ⟨(blockIndex 27), (blockIndex 35), mark27, mark35, template179, [
       (EN.Certificate.SharedKeys.v16300, maskMove112), (EN.Certificate.SharedKeys.v17692,
       maskMove772)]⟩,
     ⟨(blockIndex 27), (blockIndex 36), mark27, mark36, template179, [
       (EN.Certificate.SharedKeys.v16302, maskMove112), (EN.Certificate.SharedKeys.v17693,
       maskMove772)]⟩,
     ⟨(blockIndex 27), (blockIndex 37), mark27, mark37, template180, [
       (EN.Certificate.SharedKeys.v16352, maskMove114), (EN.Certificate.SharedKeys.v17702,
       maskMove778)]⟩,
     ⟨(blockIndex 27), (blockIndex 38), mark27, mark38, template180, [
       (EN.Certificate.SharedKeys.v16368, maskMove114), (EN.Certificate.SharedKeys.v17712,
       maskMove778)]⟩] (by checked_rfl)

end Representatives3296

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives3328


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 40), mark27, mark40, template180, [
      (EN.Certificate.SharedKeys.v16358, maskMove114), (EN.Certificate.SharedKeys.v17704,
      maskMove779)]⟩,
     ⟨(blockIndex 27), (blockIndex 41), mark27, mark41, template180, [
       (EN.Certificate.SharedKeys.v16371, maskMove114), (EN.Certificate.SharedKeys.v17715,
       maskMove778)]⟩,
     ⟨(blockIndex 27), (blockIndex 42), mark27, mark42, template180, [
       (EN.Certificate.SharedKeys.v16374, maskMove114), (EN.Certificate.SharedKeys.v17717,
       maskMove778)]⟩,
     ⟨(blockIndex 27), (blockIndex 43), mark27, mark43, template181, [
       (EN.Certificate.SharedKeys.v16531, maskMove127), (EN.Certificate.SharedKeys.v17790,
       maskMove784)]⟩,
     ⟨(blockIndex 27), (blockIndex 44), mark27, mark44, template181, [
       (EN.Certificate.SharedKeys.v16541, maskMove127), (EN.Certificate.SharedKeys.v17804,
       maskMove784)]⟩,
     ⟨(blockIndex 27), (blockIndex 46), mark27, mark46, template181, [
       (EN.Certificate.SharedKeys.v16545, maskMove127), (EN.Certificate.SharedKeys.v17814,
       maskMove784)]⟩,
     ⟨(blockIndex 27), (blockIndex 47), mark27, mark47, template181, [
       (EN.Certificate.SharedKeys.v16545, maskMove128), (EN.Certificate.SharedKeys.v17809,
       maskMove784)]⟩,
     ⟨(blockIndex 27), (blockIndex 48), mark27, mark48, template181, [
       (EN.Certificate.SharedKeys.v16548, maskMove127), (EN.Certificate.SharedKeys.v17816,
       maskMove784)]⟩,
     ⟨(blockIndex 27), (blockIndex 49), mark27, mark49, template182, [
       (EN.Certificate.SharedKeys.v16585, maskMove130), (EN.Certificate.SharedKeys.v17828,
       maskMove789)]⟩,
     ⟨(blockIndex 27), (blockIndex 50), mark27, mark50, template182, [
       (EN.Certificate.SharedKeys.v16604, maskMove130), (EN.Certificate.SharedKeys.v17840,
       maskMove789)]⟩,
     ⟨(blockIndex 27), (blockIndex 52), mark27, mark52, template182, [
       (EN.Certificate.SharedKeys.v16592, maskMove130), (EN.Certificate.SharedKeys.v17830,
       maskMove790)]⟩,
     ⟨(blockIndex 27), (blockIndex 53), mark27, mark53, template182, [
       (EN.Certificate.SharedKeys.v16611, maskMove130), (EN.Certificate.SharedKeys.v17846,
       maskMove789)]⟩,
     ⟨(blockIndex 27), (blockIndex 54), mark27, mark54, template182, [
       (EN.Certificate.SharedKeys.v16608, maskMove130), (EN.Certificate.SharedKeys.v17843,
       maskMove789)]⟩,
     ⟨(blockIndex 27), (blockIndex 55), mark27, mark55, template182, [
       (EN.Certificate.SharedKeys.v16614, maskMove130), (EN.Certificate.SharedKeys.v17848,
       maskMove789)]⟩,
     ⟨(blockIndex 27), (blockIndex 56), mark27, mark56, template183, [
       (EN.Certificate.SharedKeys.v03987, maskMove17)]⟩,
     ⟨(blockIndex 27), (blockIndex 57), mark27, mark57, template184, [
       (EN.Certificate.SharedKeys.v16698, maskMove164), (EN.Certificate.SharedKeys.v18087,
       maskMove826)]⟩,
     ⟨(blockIndex 27), (blockIndex 58), mark27, mark58, template183, [
       (EN.Certificate.SharedKeys.v04038, maskMove16)]⟩,
     ⟨(blockIndex 27), (blockIndex 59), mark27, mark59, template184, [
       (EN.Certificate.SharedKeys.v16704, maskMove164), (EN.Certificate.SharedKeys.v18100,
       maskMove826)]⟩,
     ⟨(blockIndex 27), (blockIndex 60), mark27, mark60, template183, [
       (EN.Certificate.SharedKeys.v04037, maskMove17)]⟩,
     ⟨(blockIndex 27), (blockIndex 61), mark27, mark61, template184, [
       (EN.Certificate.SharedKeys.v16713, maskMove164), (EN.Certificate.SharedKeys.v18105,
       maskMove826)]⟩,
     ⟨(blockIndex 27), (blockIndex 62), mark27, mark62, template183, [
       (EN.Certificate.SharedKeys.v04057, maskMove17)]⟩,
     ⟨(blockIndex 27), (blockIndex 63), mark27, mark63, template184, [
       (EN.Certificate.SharedKeys.v16717, maskMove164), (EN.Certificate.SharedKeys.v18110,
       maskMove826)]⟩,
     ⟨(blockIndex 27), (blockIndex 64), mark27, mark64, template184, [
       (EN.Certificate.SharedKeys.v16718, maskMove164), (EN.Certificate.SharedKeys.v18112,
       maskMove826)]⟩,
     ⟨(blockIndex 27), (blockIndex 65), mark27, mark65, template185, [
       (EN.Certificate.SharedKeys.v16748, maskMove169), (EN.Certificate.SharedKeys.v18160,
       maskMove828)]⟩,
     ⟨(blockIndex 27), (blockIndex 66), mark27, mark66, template185, [
       (EN.Certificate.SharedKeys.v16755, maskMove169), (EN.Certificate.SharedKeys.v18181,
       maskMove828)]⟩,
     ⟨(blockIndex 27), (blockIndex 67), mark27, mark67, template185, [
       (EN.Certificate.SharedKeys.v16764, maskMove169), (EN.Certificate.SharedKeys.v18186,
       maskMove828)]⟩,
     ⟨(blockIndex 27), (blockIndex 68), mark27, mark68, template185, [
       (EN.Certificate.SharedKeys.v16755, maskMove170), (EN.Certificate.SharedKeys.v18168,
       maskMove828)]⟩,
     ⟨(blockIndex 27), (blockIndex 69), mark27, mark69, template185, [
       (EN.Certificate.SharedKeys.v16768, maskMove169), (EN.Certificate.SharedKeys.v18191,
       maskMove828)]⟩,
     ⟨(blockIndex 27), (blockIndex 70), mark27, mark70, template185, [
       (EN.Certificate.SharedKeys.v16769, maskMove169), (EN.Certificate.SharedKeys.v18193,
       maskMove828)]⟩,
     ⟨(blockIndex 27), (blockIndex 71), mark27, mark71, template186, [
       (EN.Certificate.SharedKeys.v16914, maskMove178), (EN.Certificate.SharedKeys.v18472,
       maskMove834)]⟩,
     ⟨(blockIndex 27), (blockIndex 72), mark27, mark72, template186, [
       (EN.Certificate.SharedKeys.v16921, maskMove177), (EN.Certificate.SharedKeys.v18487,
       maskMove834)]⟩,
     ⟨(blockIndex 27), (blockIndex 73), mark27, mark73, template186, [
       (EN.Certificate.SharedKeys.v16927, maskMove178), (EN.Certificate.SharedKeys.v18493,
       maskMove834)]⟩] (by checked_rfl)

end Representatives3328

namespace Representatives3360


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 74), mark27, mark74, template186, [
      (EN.Certificate.SharedKeys.v16925, maskMove178), (EN.Certificate.SharedKeys.v18503,
      maskMove834)]⟩,
     ⟨(blockIndex 27), (blockIndex 75), mark27, mark75, template186, [
       (EN.Certificate.SharedKeys.v16918, maskMove178), (EN.Certificate.SharedKeys.v18498,
       maskMove834)]⟩,
     ⟨(blockIndex 27), (blockIndex 76), mark27, mark76, template186, [
       (EN.Certificate.SharedKeys.v16928, maskMove178), (EN.Certificate.SharedKeys.v18505,
       maskMove834)]⟩,
     ⟨(blockIndex 27), (blockIndex 77), mark27, mark77, template187, [
       (EN.Certificate.SharedKeys.v16975, maskMove181), (EN.Certificate.SharedKeys.v18563,
       maskMove837)]⟩,
     ⟨(blockIndex 27), (blockIndex 78), mark27, mark78, template187, [
       (EN.Certificate.SharedKeys.v16990, maskMove181), (EN.Certificate.SharedKeys.v18587,
       maskMove837)]⟩,
     ⟨(blockIndex 27), (blockIndex 79), mark27, mark79, template187, [
       (EN.Certificate.SharedKeys.v17001, maskMove181), (EN.Certificate.SharedKeys.v18593,
       maskMove837)]⟩,
     ⟨(blockIndex 27), (blockIndex 80), mark27, mark80, template187, [
       (EN.Certificate.SharedKeys.v16983, maskMove181), (EN.Certificate.SharedKeys.v18572,
       maskMove837)]⟩,
     ⟨(blockIndex 27), (blockIndex 81), mark27, mark81, template187, [
       (EN.Certificate.SharedKeys.v17009, maskMove181), (EN.Certificate.SharedKeys.v18603,
       maskMove837)]⟩,
     ⟨(blockIndex 27), (blockIndex 82), mark27, mark82, template187, [
       (EN.Certificate.SharedKeys.v17005, maskMove181), (EN.Certificate.SharedKeys.v18598,
       maskMove837)]⟩,
     ⟨(blockIndex 27), (blockIndex 83), mark27, mark83, template187, [
       (EN.Certificate.SharedKeys.v17010, maskMove181), (EN.Certificate.SharedKeys.v18605,
       maskMove837)]⟩,
     ⟨(blockIndex 27), (blockIndex 84), mark27, mark84, template188, [
       (EN.Certificate.SharedKeys.v18221, maskMove222), (EN.Certificate.SharedKeys.v19105,
       maskMove866)]⟩,
     ⟨(blockIndex 27), (blockIndex 85), mark27, mark85, template188, [
       (EN.Certificate.SharedKeys.v18228, maskMove222), (EN.Certificate.SharedKeys.v19120,
       maskMove866)]⟩,
     ⟨(blockIndex 27), (blockIndex 86), mark27, mark86, template188, [
       (EN.Certificate.SharedKeys.v18239, maskMove222), (EN.Certificate.SharedKeys.v19126,
       maskMove866)]⟩,
     ⟨(blockIndex 27), (blockIndex 87), mark27, mark87, template188, [
       (EN.Certificate.SharedKeys.v18243, maskMove222), (EN.Certificate.SharedKeys.v19141,
       maskMove866)]⟩,
     ⟨(blockIndex 27), (blockIndex 88), mark27, mark88, template188, [
       (EN.Certificate.SharedKeys.v18247, maskMove222), (EN.Certificate.SharedKeys.v19135,
       maskMove866)]⟩,
     ⟨(blockIndex 27), (blockIndex 89), mark27, mark89, template188, [
       (EN.Certificate.SharedKeys.v18248, maskMove222), (EN.Certificate.SharedKeys.v19138,
       maskMove866)]⟩,
     ⟨(blockIndex 27), (blockIndex 90), mark27, mark90, template189, [
       (EN.Certificate.SharedKeys.v18258, maskMove224), (EN.Certificate.SharedKeys.v19160,
       maskMove869)]⟩,
     ⟨(blockIndex 27), (blockIndex 91), mark27, mark91, template189, [
       (EN.Certificate.SharedKeys.v18265, maskMove224), (EN.Certificate.SharedKeys.v19175,
       maskMove869)]⟩,
     ⟨(blockIndex 27), (blockIndex 92), mark27, mark92, template189, [
       (EN.Certificate.SharedKeys.v18270, maskMove224), (EN.Certificate.SharedKeys.v19181,
       maskMove869)]⟩,
     ⟨(blockIndex 27), (blockIndex 93), mark27, mark93, template189, [
       (EN.Certificate.SharedKeys.v18260, maskMove225), (EN.Certificate.SharedKeys.v19151,
       maskMove869)]⟩,
     ⟨(blockIndex 27), (blockIndex 94), mark27, mark94, template189, [
       (EN.Certificate.SharedKeys.v18272, maskMove224), (EN.Certificate.SharedKeys.v19196,
       maskMove869)]⟩,
     ⟨(blockIndex 27), (blockIndex 95), mark27, mark95, template189, [
       (EN.Certificate.SharedKeys.v18274, maskMove225), (EN.Certificate.SharedKeys.v19190,
       maskMove869)]⟩,
     ⟨(blockIndex 27), (blockIndex 96), mark27, mark96, template189, [
       (EN.Certificate.SharedKeys.v18276, maskMove224), (EN.Certificate.SharedKeys.v19193,
       maskMove869)]⟩,
     ⟨(blockIndex 27), (blockIndex 97), mark27, mark97, template190, [
       (EN.Certificate.SharedKeys.v18639, maskMove231), (EN.Certificate.SharedKeys.v19613,
       maskMove876)]⟩,
     ⟨(blockIndex 27), (blockIndex 98), mark27, mark98, template190, [
       (EN.Certificate.SharedKeys.v18647, maskMove231), (EN.Certificate.SharedKeys.v19630,
       maskMove876)]⟩,
     ⟨(blockIndex 27), (blockIndex 99), mark27, mark99, template190, [
       (EN.Certificate.SharedKeys.v18660, maskMove231), (EN.Certificate.SharedKeys.v19637,
       maskMove876)]⟩,
     ⟨(blockIndex 27), (blockIndex 100), mark27, mark100, template190, [
       (EN.Certificate.SharedKeys.v18669, maskMove231), (EN.Certificate.SharedKeys.v19658,
       maskMove876)]⟩,
     ⟨(blockIndex 27), (blockIndex 101), mark27, mark101, template190, [
       (EN.Certificate.SharedKeys.v18665, maskMove231), (EN.Certificate.SharedKeys.v19643,
       maskMove876)]⟩,
     ⟨(blockIndex 27), (blockIndex 102), mark27, mark102, template190, [
       (EN.Certificate.SharedKeys.v18673, maskMove231), (EN.Certificate.SharedKeys.v19652,
       maskMove876)]⟩,
     ⟨(blockIndex 27), (blockIndex 103), mark27, mark103, template190, [
       (EN.Certificate.SharedKeys.v18674, maskMove231), (EN.Certificate.SharedKeys.v19655,
       maskMove876)]⟩,
     ⟨(blockIndex 27), (blockIndex 104), mark27, mark104, template191, [
       (EN.Certificate.SharedKeys.v18685, maskMove234), (EN.Certificate.SharedKeys.v19679,
       maskMove879)]⟩,
     ⟨(blockIndex 27), (blockIndex 105), mark27, mark105, template191, [
       (EN.Certificate.SharedKeys.v18693, maskMove234), (EN.Certificate.SharedKeys.v19696,
       maskMove879)]⟩] (by checked_rfl)

end Representatives3360

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives3392


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 106), mark27, mark106, template191, [
      (EN.Certificate.SharedKeys.v18699, maskMove234), (EN.Certificate.SharedKeys.v19703,
      maskMove879)]⟩,
     ⟨(blockIndex 27), (blockIndex 107), mark27, mark107, template191, [
       (EN.Certificate.SharedKeys.v18687, maskMove235), (EN.Certificate.SharedKeys.v19669,
       maskMove879)]⟩,
     ⟨(blockIndex 27), (blockIndex 108), mark27, mark108, template191, [
       (EN.Certificate.SharedKeys.v18704, maskMove234), (EN.Certificate.SharedKeys.v19724,
       maskMove879)]⟩,
     ⟨(blockIndex 27), (blockIndex 109), mark27, mark109, template191, [
       (EN.Certificate.SharedKeys.v18702, maskMove234), (EN.Certificate.SharedKeys.v19709,
       maskMove879)]⟩,
     ⟨(blockIndex 27), (blockIndex 110), mark27, mark110, template191, [
       (EN.Certificate.SharedKeys.v18706, maskMove235), (EN.Certificate.SharedKeys.v19718,
       maskMove879)]⟩,
     ⟨(blockIndex 27), (blockIndex 111), mark27, mark111, template191, [
       (EN.Certificate.SharedKeys.v18708, maskMove234), (EN.Certificate.SharedKeys.v19721,
       maskMove879)]⟩,
     ⟨(blockIndex 27), (blockIndex 168), mark27, mark168, template192, [
       (EN.Certificate.SharedKeys.v18939, maskMove457), (EN.Certificate.SharedKeys.v20038,
       maskMove1097)]⟩,
     ⟨(blockIndex 27), (blockIndex 169), mark27, mark169, template192, [
       (EN.Certificate.SharedKeys.v18946, maskMove457), (EN.Certificate.SharedKeys.v20051,
       maskMove1097)]⟩,
     ⟨(blockIndex 27), (blockIndex 171), mark27, mark171, template192, [
       (EN.Certificate.SharedKeys.v18945, maskMove457), (EN.Certificate.SharedKeys.v20062,
       maskMove1097)]⟩,
     ⟨(blockIndex 27), (blockIndex 172), mark27, mark172, template192, [
       (EN.Certificate.SharedKeys.v18948, maskMove457), (EN.Certificate.SharedKeys.v20059,
       maskMove1097)]⟩,
     ⟨(blockIndex 27), (blockIndex 174), mark27, mark174, template193, [
       (EN.Certificate.SharedKeys.v19405, maskMove460), (EN.Certificate.SharedKeys.v20077,
       maskMove1100)]⟩,
     ⟨(blockIndex 27), (blockIndex 175), mark27, mark175, template193, [
       (EN.Certificate.SharedKeys.v19414, maskMove460), (EN.Certificate.SharedKeys.v20090,
       maskMove1100)]⟩,
     ⟨(blockIndex 27), (blockIndex 177), mark27, mark177, template193, [
       (EN.Certificate.SharedKeys.v19413, maskMove460), (EN.Certificate.SharedKeys.v20070,
       maskMove1100)]⟩,
     ⟨(blockIndex 27), (blockIndex 178), mark27, mark178, template193, [
       (EN.Certificate.SharedKeys.v19412, maskMove460), (EN.Certificate.SharedKeys.v20101,
       maskMove1100)]⟩,
     ⟨(blockIndex 27), (blockIndex 179), mark27, mark179, template193, [
       (EN.Certificate.SharedKeys.v19416, maskMove460), (EN.Certificate.SharedKeys.v20098,
       maskMove1100)]⟩,
     ⟨(blockIndex 27), (blockIndex 181), mark27, mark181, template194, [
       (EN.Certificate.SharedKeys.v18988, maskMove467), (EN.Certificate.SharedKeys.v20368,
       maskMove1113)]⟩,
     ⟨(blockIndex 27), (blockIndex 182), mark27, mark182, template194, [
       (EN.Certificate.SharedKeys.v19001, maskMove467), (EN.Certificate.SharedKeys.v20380,
       maskMove1113)]⟩,
     ⟨(blockIndex 27), (blockIndex 184), mark27, mark184, template194, [
       (EN.Certificate.SharedKeys.v19000, maskMove467), (EN.Certificate.SharedKeys.v20383,
       maskMove1113)]⟩,
     ⟨(blockIndex 27), (blockIndex 185), mark27, mark185, template194, [
       (EN.Certificate.SharedKeys.v18994, maskMove467), (EN.Certificate.SharedKeys.v20368,
       maskMove1114)]⟩,
     ⟨(blockIndex 27), (blockIndex 186), mark27, mark186, template194, [
       (EN.Certificate.SharedKeys.v19003, maskMove467), (EN.Certificate.SharedKeys.v20380,
       maskMove1114)]⟩,
     ⟨(blockIndex 27), (blockIndex 188), mark27, mark188, template195, [
       (EN.Certificate.SharedKeys.v19468, maskMove472), (EN.Certificate.SharedKeys.v20397,
       maskMove1117)]⟩,
     ⟨(blockIndex 27), (blockIndex 189), mark27, mark189, template195, [
       (EN.Certificate.SharedKeys.v19484, maskMove472), (EN.Certificate.SharedKeys.v20409,
       maskMove1117)]⟩,
     ⟨(blockIndex 27), (blockIndex 191), mark27, mark191, template195, [
       (EN.Certificate.SharedKeys.v19483, maskMove472), (EN.Certificate.SharedKeys.v20389,
       maskMove1117)]⟩,
     ⟨(blockIndex 27), (blockIndex 192), mark27, mark192, template195, [
       (EN.Certificate.SharedKeys.v19482, maskMove472), (EN.Certificate.SharedKeys.v20412,
       maskMove1117)]⟩,
     ⟨(blockIndex 27), (blockIndex 193), mark27, mark193, template195, [
       (EN.Certificate.SharedKeys.v19475, maskMove472), (EN.Certificate.SharedKeys.v20397,
       maskMove1118)]⟩,
     ⟨(blockIndex 27), (blockIndex 194), mark27, mark194, template195, [
       (EN.Certificate.SharedKeys.v19486, maskMove472), (EN.Certificate.SharedKeys.v20409,
       maskMove1118)]⟩,
     ⟨(blockIndex 27), (blockIndex 196), mark27, mark196, template196, [
       (EN.Certificate.SharedKeys.v20141, maskMove509), (EN.Certificate.SharedKeys.v20489,
       maskMove1171)]⟩,
     ⟨(blockIndex 27), (blockIndex 197), mark27, mark197, template196, [
       (EN.Certificate.SharedKeys.v20154, maskMove509), (EN.Certificate.SharedKeys.v20497,
       maskMove1171)]⟩,
     ⟨(blockIndex 27), (blockIndex 199), mark27, mark199, template196, [
       (EN.Certificate.SharedKeys.v20164, maskMove509), (EN.Certificate.SharedKeys.v20500,
       maskMove1171)]⟩,
     ⟨(blockIndex 27), (blockIndex 200), mark27, mark200, template196, [
       (EN.Certificate.SharedKeys.v20158, maskMove509), (EN.Certificate.SharedKeys.v20476,
       maskMove1171)]⟩,
     ⟨(blockIndex 27), (blockIndex 201), mark27, mark201, template196, [
       (EN.Certificate.SharedKeys.v20162, maskMove509), (EN.Certificate.SharedKeys.v20484,
       maskMove1171)]⟩,
     ⟨(blockIndex 27), (blockIndex 203), mark27, mark203, template197, [
       (EN.Certificate.SharedKeys.v20180, maskMove512), (EN.Certificate.SharedKeys.v20537,
       maskMove1176)]⟩] (by checked_rfl)

end Representatives3392

namespace Representatives3424


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 204), mark27, mark204, template197, [
      (EN.Certificate.SharedKeys.v20193, maskMove512), (EN.Certificate.SharedKeys.v20545,
      maskMove1176)]⟩,
     ⟨(blockIndex 27), (blockIndex 206), mark27, mark206, template197, [
       (EN.Certificate.SharedKeys.v20173, maskMove512), (EN.Certificate.SharedKeys.v20509,
       maskMove1176)]⟩,
     ⟨(blockIndex 27), (blockIndex 207), mark27, mark207, template197, [
       (EN.Certificate.SharedKeys.v20203, maskMove512), (EN.Certificate.SharedKeys.v20548,
       maskMove1176)]⟩,
     ⟨(blockIndex 27), (blockIndex 208), mark27, mark208, template197, [
       (EN.Certificate.SharedKeys.v20197, maskMove512), (EN.Certificate.SharedKeys.v20524,
       maskMove1176)]⟩,
     ⟨(blockIndex 27), (blockIndex 209), mark27, mark209, template197, [
       (EN.Certificate.SharedKeys.v20201, maskMove512), (EN.Certificate.SharedKeys.v20532,
       maskMove1176)]⟩,
     ⟨(blockIndex 27), (blockIndex 211), mark27, mark211, template198, [
       (EN.Certificate.SharedKeys.v20421, maskMove517), (EN.Certificate.SharedKeys.v20585,
       maskMove1189)]⟩,
     ⟨(blockIndex 27), (blockIndex 212), mark27, mark212, template198, [
       (EN.Certificate.SharedKeys.v20433, maskMove517), (EN.Certificate.SharedKeys.v20593,
       maskMove1189)]⟩,
     ⟨(blockIndex 27), (blockIndex 214), mark27, mark214, template198, [
       (EN.Certificate.SharedKeys.v20435, maskMove517), (EN.Certificate.SharedKeys.v20596,
       maskMove1189)]⟩,
     ⟨(blockIndex 27), (blockIndex 215), mark27, mark215, template198, [
       (EN.Certificate.SharedKeys.v20420, maskMove518), (EN.Certificate.SharedKeys.v20557,
       maskMove1189)]⟩,
     ⟨(blockIndex 27), (blockIndex 216), mark27, mark216, template198, [
       (EN.Certificate.SharedKeys.v20426, maskMove518), (EN.Certificate.SharedKeys.v20572,
       maskMove1189)]⟩,
     ⟨(blockIndex 27), (blockIndex 217), mark27, mark217, template198, [
       (EN.Certificate.SharedKeys.v20432, maskMove518), (EN.Certificate.SharedKeys.v20580,
       maskMove1189)]⟩,
     ⟨(blockIndex 27), (blockIndex 219), mark27, mark219, template199, [
       (EN.Certificate.SharedKeys.v20448, maskMove521), (EN.Certificate.SharedKeys.v20643,
       maskMove1197)]⟩,
     ⟨(blockIndex 27), (blockIndex 220), mark27, mark220, template199, [
       (EN.Certificate.SharedKeys.v20460, maskMove521), (EN.Certificate.SharedKeys.v20651,
       maskMove1197)]⟩,
     ⟨(blockIndex 27), (blockIndex 222), mark27, mark222, template199, [
       (EN.Certificate.SharedKeys.v20440, maskMove522), (EN.Certificate.SharedKeys.v20606,
       maskMove1197)]⟩,
     ⟨(blockIndex 27), (blockIndex 223), mark27, mark223, template199, [
       (EN.Certificate.SharedKeys.v20462, maskMove521), (EN.Certificate.SharedKeys.v20654,
       maskMove1197)]⟩,
     ⟨(blockIndex 27), (blockIndex 224), mark27, mark224, template199, [
       (EN.Certificate.SharedKeys.v20447, maskMove522), (EN.Certificate.SharedKeys.v20615,
       maskMove1197)]⟩,
     ⟨(blockIndex 27), (blockIndex 225), mark27, mark225, template199, [
       (EN.Certificate.SharedKeys.v20453, maskMove522), (EN.Certificate.SharedKeys.v20630,
       maskMove1197)]⟩,
     ⟨(blockIndex 27), (blockIndex 226), mark27, mark226, template199, [
       (EN.Certificate.SharedKeys.v20459, maskMove522), (EN.Certificate.SharedKeys.v20638,
       maskMove1197)]⟩,
     ⟨(blockIndex 28), (blockIndex 28), mark28, mark28, template209, [
       (EN.Certificate.SharedKeys.v00755, maskMove0)]⟩,
     ⟨(blockIndex 28), (blockIndex 29), mark28, mark29, template210, [
       (EN.Certificate.SharedKeys.v03901, maskMove18)]⟩,
     ⟨(blockIndex 28), (blockIndex 30), mark28, mark30, template209, [
       (EN.Certificate.SharedKeys.v00774, maskMove0)]⟩,
     ⟨(blockIndex 28), (blockIndex 31), mark28, mark31, template210, [
       (EN.Certificate.SharedKeys.v03908, maskMove18)]⟩,
     ⟨(blockIndex 28), (blockIndex 34), mark28, mark34, template209, [
       (EN.Certificate.SharedKeys.v00792, maskMove0)]⟩,
     ⟨(blockIndex 28), (blockIndex 35), mark28, mark35, template210, [
       (EN.Certificate.SharedKeys.v03914, maskMove18)]⟩,
     ⟨(blockIndex 28), (blockIndex 36), mark28, mark36, template210, [
       (EN.Certificate.SharedKeys.v03920, maskMove18)]⟩,
     ⟨(blockIndex 28), (blockIndex 37), mark28, mark37, template211, [
       (EN.Certificate.SharedKeys.v04072, maskMove20)]⟩,
     ⟨(blockIndex 28), (blockIndex 38), mark28, mark38, template211, [
       (EN.Certificate.SharedKeys.v04084, maskMove20)]⟩,
     ⟨(blockIndex 28), (blockIndex 40), mark28, mark40, template211, [
       (EN.Certificate.SharedKeys.v04077, maskMove20)]⟩,
     ⟨(blockIndex 28), (blockIndex 41), mark28, mark41, template211, [
       (EN.Certificate.SharedKeys.v04090, maskMove20)]⟩,
     ⟨(blockIndex 28), (blockIndex 42), mark28, mark42, template211, [
       (EN.Certificate.SharedKeys.v04096, maskMove20)]⟩,
     ⟨(blockIndex 28), (blockIndex 43), mark28, mark43, template212, [
       (EN.Certificate.SharedKeys.v04494, maskMove26)]⟩,
     ⟨(blockIndex 28), (blockIndex 44), mark28, mark44, template212, [
       (EN.Certificate.SharedKeys.v04500, maskMove26)]⟩] (by checked_rfl)

end Representatives3424

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives3456


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 46), mark28, mark46, template212, [
      (EN.Certificate.SharedKeys.v04506, maskMove24)]⟩,
     ⟨(blockIndex 28), (blockIndex 47), mark28, mark47, template212, [
       (EN.Certificate.SharedKeys.v04505, maskMove26)]⟩,
     ⟨(blockIndex 28), (blockIndex 48), mark28, mark48, template212, [
       (EN.Certificate.SharedKeys.v04511, maskMove26)]⟩,
     ⟨(blockIndex 28), (blockIndex 49), mark28, mark49, template213, [
       (EN.Certificate.SharedKeys.v04562, maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 50), mark28, mark50, template213, [
       (EN.Certificate.SharedKeys.v04574, maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 52), mark28, mark52, template213, [
       (EN.Certificate.SharedKeys.v04568, maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 53), mark28, mark53, template213, [
       (EN.Certificate.SharedKeys.v04586, maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 54), mark28, mark54, template213, [
       (EN.Certificate.SharedKeys.v04580, maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 55), mark28, mark55, template213, [
       (EN.Certificate.SharedKeys.v04592, maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 56), mark28, mark56, template214, [
       (EN.Certificate.SharedKeys.v00754, maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 57), mark28, mark57, template215, [
       (EN.Certificate.SharedKeys.v04696, maskMove32)]⟩,
     ⟨(blockIndex 28), (blockIndex 58), mark28, mark58, template214, [
       (EN.Certificate.SharedKeys.v00773, maskMove0)]⟩,
     ⟨(blockIndex 28), (blockIndex 59), mark28, mark59, template215, [
       (EN.Certificate.SharedKeys.v04703, maskMove32)]⟩,
     ⟨(blockIndex 28), (blockIndex 60), mark28, mark60, template214, [
       (EN.Certificate.SharedKeys.v00772, maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 61), mark28, mark61, template215, [
       (EN.Certificate.SharedKeys.v04708, maskMove32)]⟩,
     ⟨(blockIndex 28), (blockIndex 62), mark28, mark62, template214, [
       (EN.Certificate.SharedKeys.v00791, maskMove1)]⟩,
     ⟨(blockIndex 28), (blockIndex 63), mark28, mark63, template215, [
       (EN.Certificate.SharedKeys.v04715, maskMove32)]⟩,
     ⟨(blockIndex 28), (blockIndex 64), mark28, mark64, template215, [
       (EN.Certificate.SharedKeys.v04722, maskMove32)]⟩,
     ⟨(blockIndex 28), (blockIndex 65), mark28, mark65, template216, [
       (EN.Certificate.SharedKeys.v04753, maskMove34)]⟩,
     ⟨(blockIndex 28), (blockIndex 66), mark28, mark66, template216, [
       (EN.Certificate.SharedKeys.v04759, maskMove34)]⟩,
     ⟨(blockIndex 28), (blockIndex 67), mark28, mark67, template216, [
       (EN.Certificate.SharedKeys.v04766, maskMove34)]⟩,
     ⟨(blockIndex 28), (blockIndex 68), mark28, mark68, template216, [
       (EN.Certificate.SharedKeys.v04759, maskMove35)]⟩,
     ⟨(blockIndex 28), (blockIndex 69), mark28, mark69, template216, [
       (EN.Certificate.SharedKeys.v04772, maskMove34)]⟩,
     ⟨(blockIndex 28), (blockIndex 70), mark28, mark70, template216, [
       (EN.Certificate.SharedKeys.v04778, maskMove34)]⟩,
     ⟨(blockIndex 28), (blockIndex 71), mark28, mark71, template217, [
       (EN.Certificate.SharedKeys.v04991, maskMove37)]⟩,
     ⟨(blockIndex 28), (blockIndex 72), mark28, mark72, template217, [
       (EN.Certificate.SharedKeys.v04996, maskMove36)]⟩,
     ⟨(blockIndex 28), (blockIndex 73), mark28, mark73, template217, [
       (EN.Certificate.SharedKeys.v05003, maskMove36)]⟩,
     ⟨(blockIndex 28), (blockIndex 74), mark28, mark74, template217, [
       (EN.Certificate.SharedKeys.v05002, maskMove37)]⟩,
     ⟨(blockIndex 28), (blockIndex 75), mark28, mark75, template217, [
       (EN.Certificate.SharedKeys.v04995, maskMove37)]⟩,
     ⟨(blockIndex 28), (blockIndex 76), mark28, mark76, template217, [
       (EN.Certificate.SharedKeys.v05009, maskMove37)]⟩,
     ⟨(blockIndex 28), (blockIndex 77), mark28, mark77, template218, [
       (EN.Certificate.SharedKeys.v05215, maskMove38)]⟩,
     ⟨(blockIndex 28), (blockIndex 78), mark28, mark78, template218, [
       (EN.Certificate.SharedKeys.v05229, maskMove38)]⟩] (by checked_rfl)

end Representatives3456

namespace Representatives3488


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 79), mark28, mark79, template218, [
      (EN.Certificate.SharedKeys.v05236, maskMove38)]⟩,
     ⟨(blockIndex 28), (blockIndex 80), mark28, mark80, template218, [
       (EN.Certificate.SharedKeys.v05222, maskMove38)]⟩,
     ⟨(blockIndex 28), (blockIndex 81), mark28, mark81, template218, [
       (EN.Certificate.SharedKeys.v05250, maskMove38)]⟩,
     ⟨(blockIndex 28), (blockIndex 82), mark28, mark82, template218, [
       (EN.Certificate.SharedKeys.v05243, maskMove38)]⟩,
     ⟨(blockIndex 28), (blockIndex 83), mark28, mark83, template218, [
       (EN.Certificate.SharedKeys.v05257, maskMove38)]⟩,
     ⟨(blockIndex 28), (blockIndex 84), mark28, mark84, template219, [
       (EN.Certificate.SharedKeys.v05413, maskMove39)]⟩,
     ⟨(blockIndex 28), (blockIndex 85), mark28, mark85, template219, [
       (EN.Certificate.SharedKeys.v05419, maskMove39)]⟩,
     ⟨(blockIndex 28), (blockIndex 86), mark28, mark86, template219, [
       (EN.Certificate.SharedKeys.v05425, maskMove39)]⟩,
     ⟨(blockIndex 28), (blockIndex 87), mark28, mark87, template219, [
       (EN.Certificate.SharedKeys.v05446, maskMove39)]⟩,
     ⟨(blockIndex 28), (blockIndex 88), mark28, mark88, template219, [
       (EN.Certificate.SharedKeys.v05432, maskMove39)]⟩,
     ⟨(blockIndex 28), (blockIndex 89), mark28, mark89, template219, [
       (EN.Certificate.SharedKeys.v05439, maskMove39)]⟩,
     ⟨(blockIndex 28), (blockIndex 90), mark28, mark90, template220, [
       (EN.Certificate.SharedKeys.v05543, maskMove41)]⟩,
     ⟨(blockIndex 28), (blockIndex 91), mark28, mark91, template220, [
       (EN.Certificate.SharedKeys.v05550, maskMove41)]⟩,
     ⟨(blockIndex 28), (blockIndex 92), mark28, mark92, template220, [
       (EN.Certificate.SharedKeys.v05557, maskMove41)]⟩,
     ⟨(blockIndex 28), (blockIndex 93), mark28, mark93, template220, [
       (EN.Certificate.SharedKeys.v05501, maskMove41)]⟩,
     ⟨(blockIndex 28), (blockIndex 94), mark28, mark94, template220, [
       (EN.Certificate.SharedKeys.v05578, maskMove41)]⟩,
     ⟨(blockIndex 28), (blockIndex 95), mark28, mark95, template220, [
       (EN.Certificate.SharedKeys.v05564, maskMove41)]⟩,
     ⟨(blockIndex 28), (blockIndex 96), mark28, mark96, template220, [
       (EN.Certificate.SharedKeys.v05571, maskMove41)]⟩,
     ⟨(blockIndex 28), (blockIndex 97), mark28, mark97, template221, [
       (EN.Certificate.SharedKeys.v06210, maskMove42)]⟩,
     ⟨(blockIndex 28), (blockIndex 98), mark28, mark98, template221, [
       (EN.Certificate.SharedKeys.v06217, maskMove42)]⟩,
     ⟨(blockIndex 28), (blockIndex 99), mark28, mark99, template221, [
       (EN.Certificate.SharedKeys.v06224, maskMove42)]⟩,
     ⟨(blockIndex 28), (blockIndex 100), mark28, mark100, template221, [
       (EN.Certificate.SharedKeys.v06252, maskMove42)]⟩,
     ⟨(blockIndex 28), (blockIndex 101), mark28, mark101, template221, [
       (EN.Certificate.SharedKeys.v06231, maskMove42)]⟩,
     ⟨(blockIndex 28), (blockIndex 102), mark28, mark102, template221, [
       (EN.Certificate.SharedKeys.v06238, maskMove42)]⟩,
     ⟨(blockIndex 28), (blockIndex 103), mark28, mark103, template221, [
       (EN.Certificate.SharedKeys.v06245, maskMove42)]⟩,
     ⟨(blockIndex 28), (blockIndex 104), mark28, mark104, template222, [
       (EN.Certificate.SharedKeys.v06462, maskMove43)]⟩,
     ⟨(blockIndex 28), (blockIndex 105), mark28, mark105, template222, [
       (EN.Certificate.SharedKeys.v06469, maskMove43)]⟩,
     ⟨(blockIndex 28), (blockIndex 106), mark28, mark106, template222, [
       (EN.Certificate.SharedKeys.v06476, maskMove43)]⟩,
     ⟨(blockIndex 28), (blockIndex 107), mark28, mark107, template222, [
       (EN.Certificate.SharedKeys.v06413, maskMove43)]⟩,
     ⟨(blockIndex 28), (blockIndex 108), mark28, mark108, template222, [
       (EN.Certificate.SharedKeys.v06504, maskMove43)]⟩,
     ⟨(blockIndex 28), (blockIndex 109), mark28, mark109, template222, [
       (EN.Certificate.SharedKeys.v06483, maskMove43)]⟩,
     ⟨(blockIndex 28), (blockIndex 110), mark28, mark110, template222, [
       (EN.Certificate.SharedKeys.v06490, maskMove43)]⟩] (by checked_rfl)

end Representatives3488

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives3520


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 111), mark28, mark111, template222, [
      (EN.Certificate.SharedKeys.v06497, maskMove43)]⟩,
     ⟨(blockIndex 28), (blockIndex 168), mark28, mark168, template223, [
       (EN.Certificate.SharedKeys.v07013, maskMove56)]⟩,
     ⟨(blockIndex 28), (blockIndex 169), mark28, mark169, template223, [
       (EN.Certificate.SharedKeys.v07020, maskMove56)]⟩,
     ⟨(blockIndex 28), (blockIndex 171), mark28, mark171, template223, [
       (EN.Certificate.SharedKeys.v07033, maskMove56)]⟩,
     ⟨(blockIndex 28), (blockIndex 172), mark28, mark172, template223, [
       (EN.Certificate.SharedKeys.v07027, maskMove56)]⟩,
     ⟨(blockIndex 28), (blockIndex 174), mark28, mark174, template224, [
       (EN.Certificate.SharedKeys.v07131, maskMove58)]⟩,
     ⟨(blockIndex 28), (blockIndex 175), mark28, mark175, template224, [
       (EN.Certificate.SharedKeys.v07138, maskMove58)]⟩,
     ⟨(blockIndex 28), (blockIndex 177), mark28, mark177, template224, [
       (EN.Certificate.SharedKeys.v07105, maskMove58)]⟩,
     ⟨(blockIndex 28), (blockIndex 178), mark28, mark178, template224, [
       (EN.Certificate.SharedKeys.v07151, maskMove58)]⟩,
     ⟨(blockIndex 28), (blockIndex 179), mark28, mark179, template224, [
       (EN.Certificate.SharedKeys.v07145, maskMove58)]⟩,
     ⟨(blockIndex 28), (blockIndex 181), mark28, mark181, template225, [
       (EN.Certificate.SharedKeys.v07409, maskMove60)]⟩,
     ⟨(blockIndex 28), (blockIndex 182), mark28, mark182, template225, [
       (EN.Certificate.SharedKeys.v07416, maskMove60)]⟩,
     ⟨(blockIndex 28), (blockIndex 184), mark28, mark184, template225, [
       (EN.Certificate.SharedKeys.v07434, maskMove60)]⟩,
     ⟨(blockIndex 28), (blockIndex 185), mark28, mark185, template225, [
       (EN.Certificate.SharedKeys.v07422, maskMove60)]⟩,
     ⟨(blockIndex 28), (blockIndex 186), mark28, mark186, template225, [
       (EN.Certificate.SharedKeys.v07428, maskMove60)]⟩,
     ⟨(blockIndex 28), (blockIndex 188), mark28, mark188, template226, [
       (EN.Certificate.SharedKeys.v07499, maskMove64)]⟩,
     ⟨(blockIndex 28), (blockIndex 189), mark28, mark189, template226, [
       (EN.Certificate.SharedKeys.v07506, maskMove64)]⟩,
     ⟨(blockIndex 28), (blockIndex 191), mark28, mark191, template226, [
       (EN.Certificate.SharedKeys.v07481, maskMove64)]⟩,
     ⟨(blockIndex 28), (blockIndex 192), mark28, mark192, template226, [
       (EN.Certificate.SharedKeys.v07524, maskMove64)]⟩,
     ⟨(blockIndex 28), (blockIndex 193), mark28, mark193, template226, [
       (EN.Certificate.SharedKeys.v07512, maskMove64)]⟩,
     ⟨(blockIndex 28), (blockIndex 194), mark28, mark194, template226, [
       (EN.Certificate.SharedKeys.v07518, maskMove64)]⟩,
     ⟨(blockIndex 28), (blockIndex 196), mark28, mark196, template227, [
       (EN.Certificate.SharedKeys.v07567, maskMove68)]⟩,
     ⟨(blockIndex 28), (blockIndex 197), mark28, mark197, template227, [
       (EN.Certificate.SharedKeys.v07574, maskMove68)]⟩,
     ⟨(blockIndex 28), (blockIndex 199), mark28, mark199, template227, [
       (EN.Certificate.SharedKeys.v07591, maskMove68)]⟩,
     ⟨(blockIndex 28), (blockIndex 200), mark28, mark200, template227, [
       (EN.Certificate.SharedKeys.v07579, maskMove70)]⟩,
     ⟨(blockIndex 28), (blockIndex 201), mark28, mark201, template227, [
       (EN.Certificate.SharedKeys.v07585, maskMove68)]⟩,
     ⟨(blockIndex 28), (blockIndex 203), mark28, mark203, template228, [
       (EN.Certificate.SharedKeys.v07651, maskMove72)]⟩,
     ⟨(blockIndex 28), (blockIndex 204), mark28, mark204, template228, [
       (EN.Certificate.SharedKeys.v07658, maskMove72)]⟩,
     ⟨(blockIndex 28), (blockIndex 206), mark28, mark206, template228, [
       (EN.Certificate.SharedKeys.v07634, maskMove72)]⟩,
     ⟨(blockIndex 28), (blockIndex 207), mark28, mark207, template228, [
       (EN.Certificate.SharedKeys.v07675, maskMove72)]⟩,
     ⟨(blockIndex 28), (blockIndex 208), mark28, mark208, template228, [
       (EN.Certificate.SharedKeys.v07663, maskMove74)]⟩,
     ⟨(blockIndex 28), (blockIndex 209), mark28, mark209, template228, [
       (EN.Certificate.SharedKeys.v07669, maskMove72)]⟩] (by checked_rfl)

end Representatives3520

namespace Representatives3552


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 211), mark28, mark211, template229, [
      (EN.Certificate.SharedKeys.v07824, maskMove76)]⟩,
     ⟨(blockIndex 28), (blockIndex 212), mark28, mark212, template229, [
       (EN.Certificate.SharedKeys.v07831, maskMove76)]⟩,
     ⟨(blockIndex 28), (blockIndex 214), mark28, mark214, template229, [
       (EN.Certificate.SharedKeys.v07837, maskMove76)]⟩,
     ⟨(blockIndex 28), (blockIndex 215), mark28, mark215, template229, [
       (EN.Certificate.SharedKeys.v07732, maskMove76)]⟩,
     ⟨(blockIndex 28), (blockIndex 216), mark28, mark216, template229, [
       (EN.Certificate.SharedKeys.v07764, maskMove76)]⟩,
     ⟨(blockIndex 28), (blockIndex 217), mark28, mark217, template229, [
       (EN.Certificate.SharedKeys.v07797, maskMove76)]⟩,
     ⟨(blockIndex 28), (blockIndex 219), mark28, mark219, template230, [
       (EN.Certificate.SharedKeys.v08024, maskMove78)]⟩,
     ⟨(blockIndex 28), (blockIndex 220), mark28, mark220, template230, [
       (EN.Certificate.SharedKeys.v08031, maskMove78)]⟩,
     ⟨(blockIndex 28), (blockIndex 222), mark28, mark222, template230, [
       (EN.Certificate.SharedKeys.v07894, maskMove78)]⟩,
     ⟨(blockIndex 28), (blockIndex 223), mark28, mark223, template230, [
       (EN.Certificate.SharedKeys.v08037, maskMove78)]⟩,
     ⟨(blockIndex 28), (blockIndex 224), mark28, mark224, template230, [
       (EN.Certificate.SharedKeys.v07932, maskMove78)]⟩,
     ⟨(blockIndex 28), (blockIndex 225), mark28, mark225, template230, [
       (EN.Certificate.SharedKeys.v07964, maskMove78)]⟩,
     ⟨(blockIndex 28), (blockIndex 226), mark28, mark226, template230, [
       (EN.Certificate.SharedKeys.v07997, maskMove78)]⟩,
     ⟨(blockIndex 29), (blockIndex 29), mark29, mark29, template231, [
       (EN.Certificate.SharedKeys.v16015, maskMove131), (EN.Certificate.SharedKeys.v16510,
       maskMove791)]⟩,
     ⟨(blockIndex 29), (blockIndex 30), mark29, mark30, template232, [
       (EN.Certificate.SharedKeys.v03908, maskMove18)]⟩,
     ⟨(blockIndex 29), (blockIndex 31), mark29, mark31, template231, [
       (EN.Certificate.SharedKeys.v16016, maskMove131), (EN.Certificate.SharedKeys.v16511,
       maskMove791)]⟩,
     ⟨(blockIndex 29), (blockIndex 34), mark29, mark34, template232, [
       (EN.Certificate.SharedKeys.v03914, maskMove18)]⟩,
     ⟨(blockIndex 29), (blockIndex 35), mark29, mark35, template231, [
       (EN.Certificate.SharedKeys.v16017, maskMove131), (EN.Certificate.SharedKeys.v16513,
       maskMove791)]⟩,
     ⟨(blockIndex 29), (blockIndex 36), mark29, mark36, template231, [
       (EN.Certificate.SharedKeys.v16018, maskMove132), (EN.Certificate.SharedKeys.v16512,
       maskMove792)]⟩,
     ⟨(blockIndex 29), (blockIndex 37), mark29, mark37, template233, [
       (EN.Certificate.SharedKeys.v16032, maskMove135), (EN.Certificate.SharedKeys.v16557,
       maskMove793)]⟩,
     ⟨(blockIndex 29), (blockIndex 38), mark29, mark38, template233, [
       (EN.Certificate.SharedKeys.v16034, maskMove135), (EN.Certificate.SharedKeys.v16558,
       maskMove793)]⟩,
     ⟨(blockIndex 29), (blockIndex 40), mark29, mark40, template233, [
       (EN.Certificate.SharedKeys.v16033, maskMove135), (EN.Certificate.SharedKeys.v16551,
       maskMove793)]⟩,
     ⟨(blockIndex 29), (blockIndex 41), mark29, mark41, template233, [
       (EN.Certificate.SharedKeys.v16035, maskMove135), (EN.Certificate.SharedKeys.v16561,
       maskMove793)]⟩,
     ⟨(blockIndex 29), (blockIndex 42), mark29, mark42, template233, [
       (EN.Certificate.SharedKeys.v16036, maskMove135), (EN.Certificate.SharedKeys.v16559,
       maskMove793)]⟩,
     ⟨(blockIndex 29), (blockIndex 43), mark29, mark43, template234, [
       (EN.Certificate.SharedKeys.v16415, maskMove143), (EN.Certificate.SharedKeys.v17767,
       maskMove796)]⟩,
     ⟨(blockIndex 29), (blockIndex 44), mark29, mark44, template234, [
       (EN.Certificate.SharedKeys.v16416, maskMove143), (EN.Certificate.SharedKeys.v17768,
       maskMove796)]⟩,
     ⟨(blockIndex 29), (blockIndex 46), mark29, mark46, template234, [
       (EN.Certificate.SharedKeys.v16417, maskMove143), (EN.Certificate.SharedKeys.v17770,
       maskMove796)]⟩,
     ⟨(blockIndex 29), (blockIndex 47), mark29, mark47, template234, [
       (EN.Certificate.SharedKeys.v16420, maskMove143), (EN.Certificate.SharedKeys.v17770,
       maskMove797)]⟩,
     ⟨(blockIndex 29), (blockIndex 48), mark29, mark48, template234, [
       (EN.Certificate.SharedKeys.v16418, maskMove143), (EN.Certificate.SharedKeys.v17769,
       maskMove796)]⟩,
     ⟨(blockIndex 29), (blockIndex 49), mark29, mark49, template235, [
       (EN.Certificate.SharedKeys.v16466, maskMove145), (EN.Certificate.SharedKeys.v17794,
       maskMove802)]⟩,
     ⟨(blockIndex 29), (blockIndex 50), mark29, mark50, template235, [
       (EN.Certificate.SharedKeys.v16468, maskMove145), (EN.Certificate.SharedKeys.v17795,
       maskMove802)]⟩,
     ⟨(blockIndex 29), (blockIndex 52), mark29, mark52, template235, [
       (EN.Certificate.SharedKeys.v16467, maskMove145), (EN.Certificate.SharedKeys.v17787,
       maskMove802)]⟩] (by checked_rfl)

end Representatives3552

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives3584


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 53), mark29, mark53, template235, [
      (EN.Certificate.SharedKeys.v16469, maskMove145), (EN.Certificate.SharedKeys.v17799,
      maskMove802)]⟩,
     ⟨(blockIndex 29), (blockIndex 54), mark29, mark54, template235, [
       (EN.Certificate.SharedKeys.v16472, maskMove145), (EN.Certificate.SharedKeys.v17797,
       maskMove802)]⟩,
     ⟨(blockIndex 29), (blockIndex 55), mark29, mark55, template235, [
       (EN.Certificate.SharedKeys.v16470, maskMove145), (EN.Certificate.SharedKeys.v17796,
       maskMove802)]⟩,
     ⟨(blockIndex 29), (blockIndex 56), mark29, mark56, template236, [
       (EN.Certificate.SharedKeys.v03898, maskMove19)]⟩,
     ⟨(blockIndex 29), (blockIndex 57), mark29, mark57, template237, [
       (EN.Certificate.SharedKeys.v16679, maskMove182), (EN.Certificate.SharedKeys.v18200,
       maskMove838)]⟩,
     ⟨(blockIndex 29), (blockIndex 58), mark29, mark58, template236, [
       (EN.Certificate.SharedKeys.v03905, maskMove18)]⟩,
     ⟨(blockIndex 29), (blockIndex 59), mark29, mark59, template237, [
       (EN.Certificate.SharedKeys.v16674, maskMove182), (EN.Certificate.SharedKeys.v18201,
       maskMove839)]⟩,
     ⟨(blockIndex 29), (blockIndex 60), mark29, mark60, template236, [
       (EN.Certificate.SharedKeys.v03904, maskMove19)]⟩,
     ⟨(blockIndex 29), (blockIndex 61), mark29, mark61, template237, [
       (EN.Certificate.SharedKeys.v16680, maskMove182), (EN.Certificate.SharedKeys.v18202,
       maskMove838)]⟩,
     ⟨(blockIndex 29), (blockIndex 62), mark29, mark62, template236, [
       (EN.Certificate.SharedKeys.v03911, maskMove19)]⟩,
     ⟨(blockIndex 29), (blockIndex 63), mark29, mark63, template237, [
       (EN.Certificate.SharedKeys.v16681, maskMove182), (EN.Certificate.SharedKeys.v18206,
       maskMove838)]⟩,
     ⟨(blockIndex 29), (blockIndex 64), mark29, mark64, template237, [
       (EN.Certificate.SharedKeys.v16683, maskMove182), (EN.Certificate.SharedKeys.v18204,
       maskMove838)]⟩,
     ⟨(blockIndex 29), (blockIndex 65), mark29, mark65, template238, [
       (EN.Certificate.SharedKeys.v16729, maskMove185), (EN.Certificate.SharedKeys.v18224,
       maskMove842)]⟩,
     ⟨(blockIndex 29), (blockIndex 66), mark29, mark66, template238, [
       (EN.Certificate.SharedKeys.v16724, maskMove185), (EN.Certificate.SharedKeys.v18225,
       maskMove842)]⟩,
     ⟨(blockIndex 29), (blockIndex 67), mark29, mark67, template238, [
       (EN.Certificate.SharedKeys.v16730, maskMove185), (EN.Certificate.SharedKeys.v18226,
       maskMove842)]⟩,
     ⟨(blockIndex 29), (blockIndex 68), mark29, mark68, template238, [
       (EN.Certificate.SharedKeys.v16724, maskMove186), (EN.Certificate.SharedKeys.v18217,
       maskMove842)]⟩,
     ⟨(blockIndex 29), (blockIndex 69), mark29, mark69, template238, [
       (EN.Certificate.SharedKeys.v16731, maskMove185), (EN.Certificate.SharedKeys.v18230,
       maskMove842)]⟩,
     ⟨(blockIndex 29), (blockIndex 70), mark29, mark70, template238, [
       (EN.Certificate.SharedKeys.v16733, maskMove185), (EN.Certificate.SharedKeys.v18228,
       maskMove842)]⟩,
     ⟨(blockIndex 29), (blockIndex 71), mark29, mark71, template239, [
       (EN.Certificate.SharedKeys.v18055, maskMove203), (EN.Certificate.SharedKeys.v19017,
       maskMove848)]⟩,
     ⟨(blockIndex 29), (blockIndex 72), mark29, mark72, template239, [
       (EN.Certificate.SharedKeys.v18056, maskMove203), (EN.Certificate.SharedKeys.v19018,
       maskMove848)]⟩,
     ⟨(blockIndex 29), (blockIndex 73), mark29, mark73, template239, [
       (EN.Certificate.SharedKeys.v18057, maskMove203), (EN.Certificate.SharedKeys.v19019,
       maskMove848)]⟩,
     ⟨(blockIndex 29), (blockIndex 74), mark29, mark74, template239, [
       (EN.Certificate.SharedKeys.v18058, maskMove203), (EN.Certificate.SharedKeys.v19023,
       maskMove848)]⟩,
     ⟨(blockIndex 29), (blockIndex 75), mark29, mark75, template239, [
       (EN.Certificate.SharedKeys.v18060, maskMove203), (EN.Certificate.SharedKeys.v19020,
       maskMove848)]⟩,
     ⟨(blockIndex 29), (blockIndex 76), mark29, mark76, template239, [
       (EN.Certificate.SharedKeys.v18061, maskMove203), (EN.Certificate.SharedKeys.v19022,
       maskMove848)]⟩,
     ⟨(blockIndex 29), (blockIndex 77), mark29, mark77, template240, [
       (EN.Certificate.SharedKeys.v18127, maskMove206), (EN.Certificate.SharedKeys.v19062,
       maskMove851)]⟩,
     ⟨(blockIndex 29), (blockIndex 78), mark29, mark78, template240, [
       (EN.Certificate.SharedKeys.v18128, maskMove206), (EN.Certificate.SharedKeys.v19063,
       maskMove851)]⟩,
     ⟨(blockIndex 29), (blockIndex 79), mark29, mark79, template240, [
       (EN.Certificate.SharedKeys.v18129, maskMove206), (EN.Certificate.SharedKeys.v19064,
       maskMove851)]⟩,
     ⟨(blockIndex 29), (blockIndex 80), mark29, mark80, template240, [
       (EN.Certificate.SharedKeys.v18120, maskMove206), (EN.Certificate.SharedKeys.v19054,
       maskMove851)]⟩,
     ⟨(blockIndex 29), (blockIndex 81), mark29, mark81, template240, [
       (EN.Certificate.SharedKeys.v18130, maskMove206), (EN.Certificate.SharedKeys.v19068,
       maskMove851)]⟩,
     ⟨(blockIndex 29), (blockIndex 82), mark29, mark82, template240, [
       (EN.Certificate.SharedKeys.v18132, maskMove206), (EN.Certificate.SharedKeys.v19065,
       maskMove851)]⟩,
     ⟨(blockIndex 29), (blockIndex 83), mark29, mark83, template240, [
       (EN.Certificate.SharedKeys.v18133, maskMove206), (EN.Certificate.SharedKeys.v19067,
       maskMove851)]⟩,
     ⟨(blockIndex 29), (blockIndex 84), mark29, mark84, template241, [
       (EN.Certificate.SharedKeys.v16903, maskMove236), (EN.Certificate.SharedKeys.v18612,
       maskMove880)]⟩] (by checked_rfl)

end Representatives3584

namespace Representatives3616


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 85), mark29, mark85, template241, [
      (EN.Certificate.SharedKeys.v16897, maskMove236), (EN.Certificate.SharedKeys.v18613,
      maskMove881)]⟩,
     ⟨(blockIndex 29), (blockIndex 86), mark29, mark86, template241, [
       (EN.Certificate.SharedKeys.v16904, maskMove236), (EN.Certificate.SharedKeys.v18614,
       maskMove880)]⟩,
     ⟨(blockIndex 29), (blockIndex 87), mark29, mark87, template241, [
       (EN.Certificate.SharedKeys.v16905, maskMove236), (EN.Certificate.SharedKeys.v18619,
       maskMove880)]⟩,
     ⟨(blockIndex 29), (blockIndex 88), mark29, mark88, template241, [
       (EN.Certificate.SharedKeys.v16900, maskMove237), (EN.Certificate.SharedKeys.v18615,
       maskMove880)]⟩,
     ⟨(blockIndex 29), (blockIndex 89), mark29, mark89, template241, [
       (EN.Certificate.SharedKeys.v16907, maskMove236), (EN.Certificate.SharedKeys.v18617,
       maskMove880)]⟩,
     ⟨(blockIndex 29), (blockIndex 90), mark29, mark90, template242, [
       (EN.Certificate.SharedKeys.v16948, maskMove240), (EN.Certificate.SharedKeys.v18642,
       maskMove884)]⟩,
     ⟨(blockIndex 29), (blockIndex 91), mark29, mark91, template242, [
       (EN.Certificate.SharedKeys.v16942, maskMove240), (EN.Certificate.SharedKeys.v18643,
       maskMove884)]⟩,
     ⟨(blockIndex 29), (blockIndex 92), mark29, mark92, template242, [
       (EN.Certificate.SharedKeys.v16949, maskMove240), (EN.Certificate.SharedKeys.v18644,
       maskMove884)]⟩,
     ⟨(blockIndex 29), (blockIndex 93), mark29, mark93, template242, [
       (EN.Certificate.SharedKeys.v16935, maskMove240), (EN.Certificate.SharedKeys.v18634,
       maskMove884)]⟩,
     ⟨(blockIndex 29), (blockIndex 94), mark29, mark94, template242, [
       (EN.Certificate.SharedKeys.v16951, maskMove240), (EN.Certificate.SharedKeys.v18649,
       maskMove884)]⟩,
     ⟨(blockIndex 29), (blockIndex 95), mark29, mark95, template242, [
       (EN.Certificate.SharedKeys.v16950, maskMove240), (EN.Certificate.SharedKeys.v18645,
       maskMove884)]⟩,
     ⟨(blockIndex 29), (blockIndex 96), mark29, mark96, template242, [
       (EN.Certificate.SharedKeys.v16953, maskMove240), (EN.Certificate.SharedKeys.v18647,
       maskMove884)]⟩,
     ⟨(blockIndex 29), (blockIndex 97), mark29, mark97, template243, [
       (EN.Certificate.SharedKeys.v18431, maskMove249), (EN.Certificate.SharedKeys.v19505,
       maskMove892)]⟩,
     ⟨(blockIndex 29), (blockIndex 98), mark29, mark98, template243, [
       (EN.Certificate.SharedKeys.v18432, maskMove249), (EN.Certificate.SharedKeys.v19506,
       maskMove892)]⟩,
     ⟨(blockIndex 29), (blockIndex 99), mark29, mark99, template243, [
       (EN.Certificate.SharedKeys.v18433, maskMove249), (EN.Certificate.SharedKeys.v19507,
       maskMove892)]⟩,
     ⟨(blockIndex 29), (blockIndex 100), mark29, mark100, template243, [
       (EN.Certificate.SharedKeys.v18435, maskMove249), (EN.Certificate.SharedKeys.v19512,
       maskMove892)]⟩,
     ⟨(blockIndex 29), (blockIndex 101), mark29, mark101, template243, [
       (EN.Certificate.SharedKeys.v18437, maskMove249), (EN.Certificate.SharedKeys.v19509,
       maskMove892)]⟩,
     ⟨(blockIndex 29), (blockIndex 102), mark29, mark102, template243, [
       (EN.Certificate.SharedKeys.v18434, maskMove249), (EN.Certificate.SharedKeys.v19508,
       maskMove892)]⟩,
     ⟨(blockIndex 29), (blockIndex 103), mark29, mark103, template243, [
       (EN.Certificate.SharedKeys.v18438, maskMove249), (EN.Certificate.SharedKeys.v19511,
       maskMove892)]⟩,
     ⟨(blockIndex 29), (blockIndex 104), mark29, mark104, template244, [
       (EN.Certificate.SharedKeys.v18521, maskMove252), (EN.Certificate.SharedKeys.v19560,
       maskMove895)]⟩,
     ⟨(blockIndex 29), (blockIndex 105), mark29, mark105, template244, [
       (EN.Certificate.SharedKeys.v18522, maskMove252), (EN.Certificate.SharedKeys.v19561,
       maskMove895)]⟩,
     ⟨(blockIndex 29), (blockIndex 106), mark29, mark106, template244, [
       (EN.Certificate.SharedKeys.v18523, maskMove252), (EN.Certificate.SharedKeys.v19562,
       maskMove895)]⟩,
     ⟨(blockIndex 29), (blockIndex 107), mark29, mark107, template244, [
       (EN.Certificate.SharedKeys.v18513, maskMove252), (EN.Certificate.SharedKeys.v19551,
       maskMove895)]⟩,
     ⟨(blockIndex 29), (blockIndex 108), mark29, mark108, template244, [
       (EN.Certificate.SharedKeys.v18525, maskMove252), (EN.Certificate.SharedKeys.v19567,
       maskMove895)]⟩,
     ⟨(blockIndex 29), (blockIndex 109), mark29, mark109, template244, [
       (EN.Certificate.SharedKeys.v18527, maskMove252), (EN.Certificate.SharedKeys.v19564,
       maskMove895)]⟩,
     ⟨(blockIndex 29), (blockIndex 110), mark29, mark110, template244, [
       (EN.Certificate.SharedKeys.v18524, maskMove252), (EN.Certificate.SharedKeys.v19563,
       maskMove895)]⟩,
     ⟨(blockIndex 29), (blockIndex 111), mark29, mark111, template244, [
       (EN.Certificate.SharedKeys.v18528, maskMove252), (EN.Certificate.SharedKeys.v19566,
       maskMove895)]⟩,
     ⟨(blockIndex 29), (blockIndex 168), mark29, mark168, template245, [
       (EN.Certificate.SharedKeys.v18934, maskMove473), (EN.Certificate.SharedKeys.v20103,
       maskMove1119)]⟩,
     ⟨(blockIndex 29), (blockIndex 169), mark29, mark169, template245, [
       (EN.Certificate.SharedKeys.v18931, maskMove473), (EN.Certificate.SharedKeys.v20104,
       maskMove1119)]⟩,
     ⟨(blockIndex 29), (blockIndex 171), mark29, mark171, template245, [
       (EN.Certificate.SharedKeys.v18923, maskMove473), (EN.Certificate.SharedKeys.v20108,
       maskMove1119)]⟩,
     ⟨(blockIndex 29), (blockIndex 172), mark29, mark172, template245, [
       (EN.Certificate.SharedKeys.v18935, maskMove473), (EN.Certificate.SharedKeys.v20106,
       maskMove1119)]⟩,
     ⟨(blockIndex 29), (blockIndex 174), mark29, mark174, template246, [
       (EN.Certificate.SharedKeys.v19400, maskMove478), (EN.Certificate.SharedKeys.v20121,
       maskMove1122)]⟩] (by checked_rfl)

end Representatives3616

end EN.Certificate.ReplayFlagActions.Block313
end
end
end
end
