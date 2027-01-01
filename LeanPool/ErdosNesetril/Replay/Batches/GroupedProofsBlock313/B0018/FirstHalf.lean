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
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0040698
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0006843
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042234
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042486
public import LeanPool.ErdosNesetril.Replay.Keys.P043

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GroupedProofsBlock313.B0018 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives5184


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 219), mark43, mark219, template318, [
      (EN.Certificate.SharedKeys.v23760, maskMove549), (EN.Certificate.SharedKeys.v23901,
      maskMove1231)]⟩,
     ⟨(blockIndex 43), (blockIndex 220), mark43, mark220, template318, [
       (EN.Certificate.SharedKeys.v23761, maskMove549), (EN.Certificate.SharedKeys.v23902,
       maskMove1231)]⟩,
     ⟨(blockIndex 43), (blockIndex 222), mark43, mark222, template318, [
       (EN.Certificate.SharedKeys.v23732, maskMove549), (EN.Certificate.SharedKeys.v23875,
       maskMove1231)]⟩,
     ⟨(blockIndex 43), (blockIndex 223), mark43, mark223, template318, [
       (EN.Certificate.SharedKeys.v23762, maskMove549), (EN.Certificate.SharedKeys.v23903,
       maskMove1231)]⟩,
     ⟨(blockIndex 43), (blockIndex 224), mark43, mark224, template318, [
       (EN.Certificate.SharedKeys.v23740, maskMove549), (EN.Certificate.SharedKeys.v23882,
       maskMove1231)]⟩,
     ⟨(blockIndex 43), (blockIndex 225), mark43, mark225, template318, [
       (EN.Certificate.SharedKeys.v23747, maskMove549), (EN.Certificate.SharedKeys.v23889,
       maskMove1231)]⟩,
     ⟨(blockIndex 43), (blockIndex 226), mark43, mark226, template318, [
       (EN.Certificate.SharedKeys.v23754, maskMove549), (EN.Certificate.SharedKeys.v23896,
       maskMove1231)]⟩,
     ⟨(blockIndex 44), (blockIndex 44), mark44, mark44, template300, [
       (EN.Certificate.SharedKeys.v17737, maskMove149), (EN.Certificate.SharedKeys.v21562,
       maskMove805)]⟩,
     ⟨(blockIndex 44), (blockIndex 45), mark44, mark45, template300, [
       (EN.Certificate.SharedKeys.v17738, maskMove149), (EN.Certificate.SharedKeys.v21563,
       maskMove805)]⟩,
     ⟨(blockIndex 44), (blockIndex 46), mark44, mark46, template300, [
       (EN.Certificate.SharedKeys.v17739, maskMove149), (EN.Certificate.SharedKeys.v21564,
       maskMove805)]⟩,
     ⟨(blockIndex 44), (blockIndex 47), mark44, mark47, template300, [
       (EN.Certificate.SharedKeys.v17740, maskMove150), (EN.Certificate.SharedKeys.v21564,
       maskMove808)]⟩,
     ⟨(blockIndex 44), (blockIndex 48), mark44, mark48, template300, [
       (EN.Certificate.SharedKeys.v17741, maskMove150), (EN.Certificate.SharedKeys.v21565,
       maskMove806)]⟩,
     ⟨(blockIndex 44), (blockIndex 49), mark44, mark49, template301, [
       (EN.Certificate.SharedKeys.v17788, maskMove151), (EN.Certificate.SharedKeys.v21574,
       maskMove810)]⟩,
     ⟨(blockIndex 44), (blockIndex 50), mark44, mark50, template301, [
       (EN.Certificate.SharedKeys.v17801, maskMove151), (EN.Certificate.SharedKeys.v21579,
       maskMove810)]⟩,
     ⟨(blockIndex 44), (blockIndex 51), mark44, mark51, template301, [
       (EN.Certificate.SharedKeys.v17802, maskMove151), (EN.Certificate.SharedKeys.v21580,
       maskMove810)]⟩,
     ⟨(blockIndex 44), (blockIndex 52), mark44, mark52, template301, [
       (EN.Certificate.SharedKeys.v17795, maskMove151), (EN.Certificate.SharedKeys.v21574,
       maskMove812)]⟩,
     ⟨(blockIndex 44), (blockIndex 53), mark44, mark53, template301, [
       (EN.Certificate.SharedKeys.v17803, maskMove151), (EN.Certificate.SharedKeys.v21582,
       maskMove810)]⟩,
     ⟨(blockIndex 44), (blockIndex 54), mark44, mark54, template301, [
       (EN.Certificate.SharedKeys.v17804, maskMove151), (EN.Certificate.SharedKeys.v21581,
       maskMove810)]⟩,
     ⟨(blockIndex 44), (blockIndex 55), mark44, mark55, template301, [
       (EN.Certificate.SharedKeys.v17806, maskMove151), (EN.Certificate.SharedKeys.v21582,
       maskMove812)]⟩,
     ⟨(blockIndex 44), (blockIndex 56), mark44, mark56, template302, [
       (EN.Certificate.SharedKeys.v04499, maskMove24)]⟩,
     ⟨(blockIndex 44), (blockIndex 57), mark44, mark57, template303, [
       (EN.Certificate.SharedKeys.v21622, maskMove191), (EN.Certificate.SharedKeys.v22146,
       maskMove844)]⟩,
     ⟨(blockIndex 44), (blockIndex 58), mark44, mark58, template302, [
       (EN.Certificate.SharedKeys.v04516, maskMove24)]⟩,
     ⟨(blockIndex 44), (blockIndex 59), mark44, mark59, template303, [
       (EN.Certificate.SharedKeys.v21621, maskMove191), (EN.Certificate.SharedKeys.v22153,
       maskMove844)]⟩,
     ⟨(blockIndex 44), (blockIndex 60), mark44, mark60, template302, [
       (EN.Certificate.SharedKeys.v04521, maskMove25)]⟩,
     ⟨(blockIndex 44), (blockIndex 61), mark44, mark61, template303, [
       (EN.Certificate.SharedKeys.v21623, maskMove191), (EN.Certificate.SharedKeys.v22154,
       maskMove844)]⟩,
     ⟨(blockIndex 44), (blockIndex 62), mark44, mark62, template302, [
       (EN.Certificate.SharedKeys.v04527, maskMove24)]⟩,
     ⟨(blockIndex 44), (blockIndex 63), mark44, mark63, template303, [
       (EN.Certificate.SharedKeys.v21625, maskMove191), (EN.Certificate.SharedKeys.v22159,
       maskMove844)]⟩,
     ⟨(blockIndex 44), (blockIndex 64), mark44, mark64, template303, [
       (EN.Certificate.SharedKeys.v21624, maskMove191), (EN.Certificate.SharedKeys.v22156,
       maskMove844)]⟩,
     ⟨(blockIndex 44), (blockIndex 65), mark44, mark65, template304, [
       (EN.Certificate.SharedKeys.v21686, maskMove195), (EN.Certificate.SharedKeys.v22191,
       maskMove846)]⟩,
     ⟨(blockIndex 44), (blockIndex 66), mark44, mark66, template304, [
       (EN.Certificate.SharedKeys.v21685, maskMove195), (EN.Certificate.SharedKeys.v22198,
       maskMove846)]⟩,
     ⟨(blockIndex 44), (blockIndex 67), mark44, mark67, template304, [
       (EN.Certificate.SharedKeys.v21688, maskMove195), (EN.Certificate.SharedKeys.v22199,
       maskMove846)]⟩,
     ⟨(blockIndex 44), (blockIndex 68), mark44, mark68, template304, [
       (EN.Certificate.SharedKeys.v21687, maskMove195), (EN.Certificate.SharedKeys.v22183,
       maskMove846)]⟩] (by checked_rfl)

end Representatives5184

namespace Representatives5216


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 69), mark44, mark69, template304, [
      (EN.Certificate.SharedKeys.v21690, maskMove195), (EN.Certificate.SharedKeys.v22204,
      maskMove846)]⟩,
     ⟨(blockIndex 44), (blockIndex 70), mark44, mark70, template304, [
       (EN.Certificate.SharedKeys.v21689, maskMove195), (EN.Certificate.SharedKeys.v22201,
       maskMove846)]⟩,
     ⟨(blockIndex 44), (blockIndex 71), mark44, mark71, template305, [
       (EN.Certificate.SharedKeys.v22080, maskMove208), (EN.Certificate.SharedKeys.v22710,
       maskMove854)]⟩,
     ⟨(blockIndex 44), (blockIndex 72), mark44, mark72, template305, [
       (EN.Certificate.SharedKeys.v22086, maskMove208), (EN.Certificate.SharedKeys.v22718,
       maskMove854)]⟩,
     ⟨(blockIndex 44), (blockIndex 73), mark44, mark73, template305, [
       (EN.Certificate.SharedKeys.v22087, maskMove208), (EN.Certificate.SharedKeys.v22719,
       maskMove854)]⟩,
     ⟨(blockIndex 44), (blockIndex 74), mark44, mark74, template305, [
       (EN.Certificate.SharedKeys.v22090, maskMove208), (EN.Certificate.SharedKeys.v22724,
       maskMove854)]⟩,
     ⟨(blockIndex 44), (blockIndex 75), mark44, mark75, template305, [
       (EN.Certificate.SharedKeys.v22088, maskMove208), (EN.Certificate.SharedKeys.v22720,
       maskMove854)]⟩,
     ⟨(blockIndex 44), (blockIndex 76), mark44, mark76, template305, [
       (EN.Certificate.SharedKeys.v22089, maskMove208), (EN.Certificate.SharedKeys.v22722,
       maskMove854)]⟩,
     ⟨(blockIndex 44), (blockIndex 77), mark44, mark77, template306, [
       (EN.Certificate.SharedKeys.v22117, maskMove211), (EN.Certificate.SharedKeys.v22765,
       maskMove857)]⟩,
     ⟨(blockIndex 44), (blockIndex 78), mark44, mark78, template306, [
       (EN.Certificate.SharedKeys.v22123, maskMove211), (EN.Certificate.SharedKeys.v22773,
       maskMove857)]⟩,
     ⟨(blockIndex 44), (blockIndex 79), mark44, mark79, template306, [
       (EN.Certificate.SharedKeys.v22124, maskMove211), (EN.Certificate.SharedKeys.v22774,
       maskMove857)]⟩,
     ⟨(blockIndex 44), (blockIndex 80), mark44, mark80, template306, [
       (EN.Certificate.SharedKeys.v22110, maskMove211), (EN.Certificate.SharedKeys.v22756,
       maskMove857)]⟩,
     ⟨(blockIndex 44), (blockIndex 81), mark44, mark81, template306, [
       (EN.Certificate.SharedKeys.v22127, maskMove211), (EN.Certificate.SharedKeys.v22779,
       maskMove857)]⟩,
     ⟨(blockIndex 44), (blockIndex 82), mark44, mark82, template306, [
       (EN.Certificate.SharedKeys.v22125, maskMove211), (EN.Certificate.SharedKeys.v22775,
       maskMove857)]⟩,
     ⟨(blockIndex 44), (blockIndex 83), mark44, mark83, template306, [
       (EN.Certificate.SharedKeys.v22126, maskMove211), (EN.Certificate.SharedKeys.v22777,
       maskMove857)]⟩,
     ⟨(blockIndex 44), (blockIndex 84), mark44, mark84, template307, [
       (EN.Certificate.SharedKeys.v22146, maskMove243), (EN.Certificate.SharedKeys.v22886,
       maskMove886)]⟩,
     ⟨(blockIndex 44), (blockIndex 85), mark44, mark85, template307, [
       (EN.Certificate.SharedKeys.v22153, maskMove243), (EN.Certificate.SharedKeys.v22892,
       maskMove886)]⟩,
     ⟨(blockIndex 44), (blockIndex 86), mark44, mark86, template307, [
       (EN.Certificate.SharedKeys.v22154, maskMove243), (EN.Certificate.SharedKeys.v22893,
       maskMove886)]⟩,
     ⟨(blockIndex 44), (blockIndex 87), mark44, mark87, template307, [
       (EN.Certificate.SharedKeys.v22157, maskMove243), (EN.Certificate.SharedKeys.v22897,
       maskMove886)]⟩,
     ⟨(blockIndex 44), (blockIndex 88), mark44, mark88, template307, [
       (EN.Certificate.SharedKeys.v22155, maskMove243), (EN.Certificate.SharedKeys.v22894,
       maskMove886)]⟩,
     ⟨(blockIndex 44), (blockIndex 89), mark44, mark89, template307, [
       (EN.Certificate.SharedKeys.v22156, maskMove243), (EN.Certificate.SharedKeys.v22895,
       maskMove886)]⟩,
     ⟨(blockIndex 44), (blockIndex 90), mark44, mark90, template308, [
       (EN.Certificate.SharedKeys.v22191, maskMove246), (EN.Certificate.SharedKeys.v22925,
       maskMove889)]⟩,
     ⟨(blockIndex 44), (blockIndex 91), mark44, mark91, template308, [
       (EN.Certificate.SharedKeys.v22198, maskMove246), (EN.Certificate.SharedKeys.v22931,
       maskMove889)]⟩,
     ⟨(blockIndex 44), (blockIndex 92), mark44, mark92, template308, [
       (EN.Certificate.SharedKeys.v22199, maskMove246), (EN.Certificate.SharedKeys.v22932,
       maskMove889)]⟩,
     ⟨(blockIndex 44), (blockIndex 93), mark44, mark93, template308, [
       (EN.Certificate.SharedKeys.v22183, maskMove246), (EN.Certificate.SharedKeys.v22918,
       maskMove889)]⟩,
     ⟨(blockIndex 44), (blockIndex 94), mark44, mark94, template308, [
       (EN.Certificate.SharedKeys.v22202, maskMove246), (EN.Certificate.SharedKeys.v22936,
       maskMove889)]⟩,
     ⟨(blockIndex 44), (blockIndex 95), mark44, mark95, template308, [
       (EN.Certificate.SharedKeys.v22200, maskMove246), (EN.Certificate.SharedKeys.v22933,
       maskMove889)]⟩,
     ⟨(blockIndex 44), (blockIndex 96), mark44, mark96, template308, [
       (EN.Certificate.SharedKeys.v22201, maskMove246), (EN.Certificate.SharedKeys.v22934,
       maskMove889)]⟩,
     ⟨(blockIndex 44), (blockIndex 97), mark44, mark97, template309, [
       (EN.Certificate.SharedKeys.v22710, maskMove254), (EN.Certificate.SharedKeys.v23242,
       maskMove898)]⟩,
     ⟨(blockIndex 44), (blockIndex 98), mark44, mark98, template309, [
       (EN.Certificate.SharedKeys.v22718, maskMove254), (EN.Certificate.SharedKeys.v23249,
       maskMove898)]⟩,
     ⟨(blockIndex 44), (blockIndex 99), mark44, mark99, template309, [
       (EN.Certificate.SharedKeys.v22719, maskMove254), (EN.Certificate.SharedKeys.v23250,
       maskMove898)]⟩,
     ⟨(blockIndex 44), (blockIndex 100), mark44, mark100, template309, [
       (EN.Certificate.SharedKeys.v22723, maskMove254), (EN.Certificate.SharedKeys.v23254,
       maskMove898)]⟩] (by checked_rfl)

end Representatives5216

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives5248


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 101), mark44, mark101, template309, [
      (EN.Certificate.SharedKeys.v22720, maskMove254), (EN.Certificate.SharedKeys.v23251,
      maskMove898)]⟩,
     ⟨(blockIndex 44), (blockIndex 102), mark44, mark102, template309, [
       (EN.Certificate.SharedKeys.v22721, maskMove254), (EN.Certificate.SharedKeys.v23252,
       maskMove898)]⟩,
     ⟨(blockIndex 44), (blockIndex 103), mark44, mark103, template309, [
       (EN.Certificate.SharedKeys.v22722, maskMove254), (EN.Certificate.SharedKeys.v23253,
       maskMove898)]⟩,
     ⟨(blockIndex 44), (blockIndex 104), mark44, mark104, template310, [
       (EN.Certificate.SharedKeys.v22765, maskMove256), (EN.Certificate.SharedKeys.v23290,
       maskMove902)]⟩,
     ⟨(blockIndex 44), (blockIndex 105), mark44, mark105, template310, [
       (EN.Certificate.SharedKeys.v22773, maskMove256), (EN.Certificate.SharedKeys.v23297,
       maskMove902)]⟩,
     ⟨(blockIndex 44), (blockIndex 106), mark44, mark106, template310, [
       (EN.Certificate.SharedKeys.v22774, maskMove256), (EN.Certificate.SharedKeys.v23298,
       maskMove902)]⟩,
     ⟨(blockIndex 44), (blockIndex 107), mark44, mark107, template310, [
       (EN.Certificate.SharedKeys.v22756, maskMove256), (EN.Certificate.SharedKeys.v23282,
       maskMove902)]⟩,
     ⟨(blockIndex 44), (blockIndex 108), mark44, mark108, template310, [
       (EN.Certificate.SharedKeys.v22778, maskMove256), (EN.Certificate.SharedKeys.v23302,
       maskMove902)]⟩,
     ⟨(blockIndex 44), (blockIndex 109), mark44, mark109, template310, [
       (EN.Certificate.SharedKeys.v22775, maskMove256), (EN.Certificate.SharedKeys.v23299,
       maskMove902)]⟩,
     ⟨(blockIndex 44), (blockIndex 110), mark44, mark110, template310, [
       (EN.Certificate.SharedKeys.v22776, maskMove256), (EN.Certificate.SharedKeys.v23300,
       maskMove902)]⟩,
     ⟨(blockIndex 44), (blockIndex 111), mark44, mark111, template310, [
       (EN.Certificate.SharedKeys.v22777, maskMove256), (EN.Certificate.SharedKeys.v23301,
       maskMove902)]⟩,
     ⟨(blockIndex 44), (blockIndex 112), mark44, mark112, template319, [
       (EN.Certificate.SharedKeys.v04498, maskMove24)]⟩,
     ⟨(blockIndex 44), (blockIndex 113), mark44, mark113, template320, [
       (EN.Certificate.SharedKeys.v21628, maskMove335), (EN.Certificate.SharedKeys.v22147,
       maskMove985)]⟩,
     ⟨(blockIndex 44), (blockIndex 114), mark44, mark114, template319, [
       (EN.Certificate.SharedKeys.v04515, maskMove24)]⟩,
     ⟨(blockIndex 44), (blockIndex 115), mark44, mark115, template320, [
       (EN.Certificate.SharedKeys.v21632, maskMove335), (EN.Certificate.SharedKeys.v22160,
       maskMove985)]⟩,
     ⟨(blockIndex 44), (blockIndex 116), mark44, mark116, template319, [
       (EN.Certificate.SharedKeys.v04521, maskMove24)]⟩,
     ⟨(blockIndex 44), (blockIndex 117), mark44, mark117, template320, [
       (EN.Certificate.SharedKeys.v21623, maskMove335), (EN.Certificate.SharedKeys.v22154,
       maskMove985)]⟩,
     ⟨(blockIndex 44), (blockIndex 118), mark44, mark118, template319, [
       (EN.Certificate.SharedKeys.v04526, maskMove24)]⟩,
     ⟨(blockIndex 44), (blockIndex 119), mark44, mark119, template320, [
       (EN.Certificate.SharedKeys.v21634, maskMove335), (EN.Certificate.SharedKeys.v22165,
       maskMove985)]⟩,
     ⟨(blockIndex 44), (blockIndex 120), mark44, mark120, template320, [
       (EN.Certificate.SharedKeys.v21633, maskMove335), (EN.Certificate.SharedKeys.v22162,
       maskMove985)]⟩,
     ⟨(blockIndex 44), (blockIndex 121), mark44, mark121, template321, [
       (EN.Certificate.SharedKeys.v21693, maskMove337), (EN.Certificate.SharedKeys.v22192,
       maskMove987)]⟩,
     ⟨(blockIndex 44), (blockIndex 122), mark44, mark122, template321, [
       (EN.Certificate.SharedKeys.v21697, maskMove337), (EN.Certificate.SharedKeys.v22205,
       maskMove987)]⟩,
     ⟨(blockIndex 44), (blockIndex 123), mark44, mark123, template321, [
       (EN.Certificate.SharedKeys.v21688, maskMove337), (EN.Certificate.SharedKeys.v22199,
       maskMove987)]⟩,
     ⟨(blockIndex 44), (blockIndex 124), mark44, mark124, template321, [
       (EN.Certificate.SharedKeys.v21688, maskMove338), (EN.Certificate.SharedKeys.v22184,
       maskMove987)]⟩,
     ⟨(blockIndex 44), (blockIndex 125), mark44, mark125, template321, [
       (EN.Certificate.SharedKeys.v21699, maskMove337), (EN.Certificate.SharedKeys.v22210,
       maskMove987)]⟩,
     ⟨(blockIndex 44), (blockIndex 126), mark44, mark126, template321, [
       (EN.Certificate.SharedKeys.v21698, maskMove337), (EN.Certificate.SharedKeys.v22207,
       maskMove987)]⟩,
     ⟨(blockIndex 44), (blockIndex 127), mark44, mark127, template322, [
       (EN.Certificate.SharedKeys.v22081, maskMove346), (EN.Certificate.SharedKeys.v22711,
       maskMove993)]⟩,
     ⟨(blockIndex 44), (blockIndex 128), mark44, mark128, template322, [
       (EN.Certificate.SharedKeys.v22092, maskMove346), (EN.Certificate.SharedKeys.v22726,
       maskMove993)]⟩,
     ⟨(blockIndex 44), (blockIndex 129), mark44, mark129, template322, [
       (EN.Certificate.SharedKeys.v22087, maskMove346), (EN.Certificate.SharedKeys.v22719,
       maskMove993)]⟩,
     ⟨(blockIndex 44), (blockIndex 130), mark44, mark130, template322, [
       (EN.Certificate.SharedKeys.v22095, maskMove346), (EN.Certificate.SharedKeys.v22731,
       maskMove993)]⟩,
     ⟨(blockIndex 44), (blockIndex 131), mark44, mark131, template322, [
       (EN.Certificate.SharedKeys.v22093, maskMove346), (EN.Certificate.SharedKeys.v22727,
       maskMove993)]⟩,
     ⟨(blockIndex 44), (blockIndex 132), mark44, mark132, template322, [
       (EN.Certificate.SharedKeys.v22094, maskMove346), (EN.Certificate.SharedKeys.v22729,
       maskMove993)]⟩] (by checked_rfl)

end Representatives5248

namespace Representatives5280


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 133), mark44, mark133, template323, [
      (EN.Certificate.SharedKeys.v22118, maskMove348), (EN.Certificate.SharedKeys.v22766,
      maskMove995)]⟩,
     ⟨(blockIndex 44), (blockIndex 134), mark44, mark134, template323, [
       (EN.Certificate.SharedKeys.v22129, maskMove348), (EN.Certificate.SharedKeys.v22781,
       maskMove995)]⟩,
     ⟨(blockIndex 44), (blockIndex 135), mark44, mark135, template323, [
       (EN.Certificate.SharedKeys.v22124, maskMove348), (EN.Certificate.SharedKeys.v22774,
       maskMove995)]⟩,
     ⟨(blockIndex 44), (blockIndex 136), mark44, mark136, template323, [
       (EN.Certificate.SharedKeys.v22111, maskMove348), (EN.Certificate.SharedKeys.v22757,
       maskMove995)]⟩,
     ⟨(blockIndex 44), (blockIndex 137), mark44, mark137, template323, [
       (EN.Certificate.SharedKeys.v22132, maskMove348), (EN.Certificate.SharedKeys.v22786,
       maskMove995)]⟩,
     ⟨(blockIndex 44), (blockIndex 138), mark44, mark138, template323, [
       (EN.Certificate.SharedKeys.v22130, maskMove348), (EN.Certificate.SharedKeys.v22782,
       maskMove995)]⟩,
     ⟨(blockIndex 44), (blockIndex 139), mark44, mark139, template323, [
       (EN.Certificate.SharedKeys.v22131, maskMove348), (EN.Certificate.SharedKeys.v22784,
       maskMove995)]⟩,
     ⟨(blockIndex 44), (blockIndex 140), mark44, mark140, template324, [
       (EN.Certificate.SharedKeys.v22147, maskMove372), (EN.Certificate.SharedKeys.v22887,
       maskMove1015)]⟩,
     ⟨(blockIndex 44), (blockIndex 141), mark44, mark141, template324, [
       (EN.Certificate.SharedKeys.v22160, maskMove372), (EN.Certificate.SharedKeys.v22898,
       maskMove1015)]⟩,
     ⟨(blockIndex 44), (blockIndex 142), mark44, mark142, template324, [
       (EN.Certificate.SharedKeys.v22154, maskMove372), (EN.Certificate.SharedKeys.v22893,
       maskMove1015)]⟩,
     ⟨(blockIndex 44), (blockIndex 143), mark44, mark143, template324, [
       (EN.Certificate.SharedKeys.v22163, maskMove372), (EN.Certificate.SharedKeys.v22902,
       maskMove1015)]⟩,
     ⟨(blockIndex 44), (blockIndex 144), mark44, mark144, template324, [
       (EN.Certificate.SharedKeys.v22161, maskMove372), (EN.Certificate.SharedKeys.v22899,
       maskMove1015)]⟩,
     ⟨(blockIndex 44), (blockIndex 145), mark44, mark145, template324, [
       (EN.Certificate.SharedKeys.v22162, maskMove372), (EN.Certificate.SharedKeys.v22900,
       maskMove1015)]⟩,
     ⟨(blockIndex 44), (blockIndex 146), mark44, mark146, template325, [
       (EN.Certificate.SharedKeys.v22192, maskMove374), (EN.Certificate.SharedKeys.v22926,
       maskMove1017)]⟩,
     ⟨(blockIndex 44), (blockIndex 147), mark44, mark147, template325, [
       (EN.Certificate.SharedKeys.v22205, maskMove374), (EN.Certificate.SharedKeys.v22937,
       maskMove1017)]⟩,
     ⟨(blockIndex 44), (blockIndex 148), mark44, mark148, template325, [
       (EN.Certificate.SharedKeys.v22199, maskMove374), (EN.Certificate.SharedKeys.v22932,
       maskMove1017)]⟩,
     ⟨(blockIndex 44), (blockIndex 149), mark44, mark149, template325, [
       (EN.Certificate.SharedKeys.v22184, maskMove374), (EN.Certificate.SharedKeys.v22919,
       maskMove1017)]⟩,
     ⟨(blockIndex 44), (blockIndex 150), mark44, mark150, template325, [
       (EN.Certificate.SharedKeys.v22208, maskMove374), (EN.Certificate.SharedKeys.v22941,
       maskMove1017)]⟩,
     ⟨(blockIndex 44), (blockIndex 151), mark44, mark151, template325, [
       (EN.Certificate.SharedKeys.v22206, maskMove374), (EN.Certificate.SharedKeys.v22938,
       maskMove1017)]⟩,
     ⟨(blockIndex 44), (blockIndex 152), mark44, mark152, template325, [
       (EN.Certificate.SharedKeys.v22207, maskMove374), (EN.Certificate.SharedKeys.v22939,
       maskMove1017)]⟩,
     ⟨(blockIndex 44), (blockIndex 153), mark44, mark153, template326, [
       (EN.Certificate.SharedKeys.v22711, maskMove381), (EN.Certificate.SharedKeys.v23243,
       maskMove1023)]⟩,
     ⟨(blockIndex 44), (blockIndex 154), mark44, mark154, template326, [
       (EN.Certificate.SharedKeys.v22726, maskMove381), (EN.Certificate.SharedKeys.v23256,
       maskMove1023)]⟩,
     ⟨(blockIndex 44), (blockIndex 155), mark44, mark155, template326, [
       (EN.Certificate.SharedKeys.v22719, maskMove381), (EN.Certificate.SharedKeys.v23250,
       maskMove1023)]⟩,
     ⟨(blockIndex 44), (blockIndex 156), mark44, mark156, template326, [
       (EN.Certificate.SharedKeys.v22730, maskMove381), (EN.Certificate.SharedKeys.v23260,
       maskMove1023)]⟩,
     ⟨(blockIndex 44), (blockIndex 157), mark44, mark157, template326, [
       (EN.Certificate.SharedKeys.v22727, maskMove381), (EN.Certificate.SharedKeys.v23257,
       maskMove1023)]⟩,
     ⟨(blockIndex 44), (blockIndex 158), mark44, mark158, template326, [
       (EN.Certificate.SharedKeys.v22728, maskMove381), (EN.Certificate.SharedKeys.v23258,
       maskMove1023)]⟩,
     ⟨(blockIndex 44), (blockIndex 159), mark44, mark159, template326, [
       (EN.Certificate.SharedKeys.v22729, maskMove381), (EN.Certificate.SharedKeys.v23259,
       maskMove1023)]⟩,
     ⟨(blockIndex 44), (blockIndex 160), mark44, mark160, template327, [
       (EN.Certificate.SharedKeys.v22766, maskMove383), (EN.Certificate.SharedKeys.v23291,
       maskMove1025)]⟩,
     ⟨(blockIndex 44), (blockIndex 161), mark44, mark161, template327, [
       (EN.Certificate.SharedKeys.v22781, maskMove383), (EN.Certificate.SharedKeys.v23304,
       maskMove1025)]⟩,
     ⟨(blockIndex 44), (blockIndex 162), mark44, mark162, template327, [
       (EN.Certificate.SharedKeys.v22774, maskMove383), (EN.Certificate.SharedKeys.v23298,
       maskMove1025)]⟩,
     ⟨(blockIndex 44), (blockIndex 163), mark44, mark163, template327, [
       (EN.Certificate.SharedKeys.v22757, maskMove383), (EN.Certificate.SharedKeys.v23283,
       maskMove1025)]⟩,
     ⟨(blockIndex 44), (blockIndex 164), mark44, mark164, template327, [
       (EN.Certificate.SharedKeys.v22785, maskMove383), (EN.Certificate.SharedKeys.v23308,
       maskMove1025)]⟩] (by checked_rfl)

end Representatives5280

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives5312


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 165), mark44, mark165, template327, [
      (EN.Certificate.SharedKeys.v22782, maskMove383), (EN.Certificate.SharedKeys.v23305,
      maskMove1025)]⟩,
     ⟨(blockIndex 44), (blockIndex 166), mark44, mark166, template327, [
       (EN.Certificate.SharedKeys.v22783, maskMove383), (EN.Certificate.SharedKeys.v23306,
       maskMove1025)]⟩,
     ⟨(blockIndex 44), (blockIndex 167), mark44, mark167, template327, [
       (EN.Certificate.SharedKeys.v22784, maskMove383), (EN.Certificate.SharedKeys.v23307,
       maskMove1025)]⟩,
     ⟨(blockIndex 44), (blockIndex 168), mark44, mark168, template311, [
       (EN.Certificate.SharedKeys.v23483, maskMove481), (EN.Certificate.SharedKeys.v23649,
       maskMove1125)]⟩,
     ⟨(blockIndex 44), (blockIndex 169), mark44, mark169, template311, [
       (EN.Certificate.SharedKeys.v23487, maskMove481), (EN.Certificate.SharedKeys.v23655,
       maskMove1125)]⟩,
     ⟨(blockIndex 44), (blockIndex 170), mark44, mark170, template311, [
       (EN.Certificate.SharedKeys.v23488, maskMove481), (EN.Certificate.SharedKeys.v23656,
       maskMove1125)]⟩,
     ⟨(blockIndex 44), (blockIndex 171), mark44, mark171, template311, [
       (EN.Certificate.SharedKeys.v23491, maskMove481), (EN.Certificate.SharedKeys.v23661,
       maskMove1125)]⟩,
     ⟨(blockIndex 44), (blockIndex 172), mark44, mark172, template311, [
       (EN.Certificate.SharedKeys.v23489, maskMove481), (EN.Certificate.SharedKeys.v23657,
       maskMove1125)]⟩,
     ⟨(blockIndex 44), (blockIndex 173), mark44, mark173, template311, [
       (EN.Certificate.SharedKeys.v23490, maskMove481), (EN.Certificate.SharedKeys.v23658,
       maskMove1125)]⟩,
     ⟨(blockIndex 44), (blockIndex 174), mark44, mark174, template312, [
       (EN.Certificate.SharedKeys.v23508, maskMove485), (EN.Certificate.SharedKeys.v23672,
       maskMove1128)]⟩,
     ⟨(blockIndex 44), (blockIndex 175), mark44, mark175, template312, [
       (EN.Certificate.SharedKeys.v23512, maskMove485), (EN.Certificate.SharedKeys.v23678,
       maskMove1128)]⟩,
     ⟨(blockIndex 44), (blockIndex 176), mark44, mark176, template312, [
       (EN.Certificate.SharedKeys.v23513, maskMove485), (EN.Certificate.SharedKeys.v23679,
       maskMove1128)]⟩,
     ⟨(blockIndex 44), (blockIndex 177), mark44, mark177, template312, [
       (EN.Certificate.SharedKeys.v23503, maskMove485), (EN.Certificate.SharedKeys.v23668,
       maskMove1128)]⟩,
     ⟨(blockIndex 44), (blockIndex 178), mark44, mark178, template312, [
       (EN.Certificate.SharedKeys.v23516, maskMove485), (EN.Certificate.SharedKeys.v23684,
       maskMove1128)]⟩,
     ⟨(blockIndex 44), (blockIndex 179), mark44, mark179, template312, [
       (EN.Certificate.SharedKeys.v23514, maskMove485), (EN.Certificate.SharedKeys.v23680,
       maskMove1128)]⟩,
     ⟨(blockIndex 44), (blockIndex 180), mark44, mark180, template312, [
       (EN.Certificate.SharedKeys.v23515, maskMove485), (EN.Certificate.SharedKeys.v23681,
       maskMove1128)]⟩,
     ⟨(blockIndex 44), (blockIndex 181), mark44, mark181, template313, [
       (EN.Certificate.SharedKeys.v23612, maskMove495), (EN.Certificate.SharedKeys.v23713,
       maskMove1143)]⟩,
     ⟨(blockIndex 44), (blockIndex 182), mark44, mark182, template313, [
       (EN.Certificate.SharedKeys.v23617, maskMove495), (EN.Certificate.SharedKeys.v23717,
       maskMove1143)]⟩,
     ⟨(blockIndex 44), (blockIndex 183), mark44, mark183, template313, [
       (EN.Certificate.SharedKeys.v23618, maskMove495), (EN.Certificate.SharedKeys.v23718,
       maskMove1143)]⟩,
     ⟨(blockIndex 44), (blockIndex 184), mark44, mark184, template313, [
       (EN.Certificate.SharedKeys.v23621, maskMove495), (EN.Certificate.SharedKeys.v23720,
       maskMove1143)]⟩,
     ⟨(blockIndex 44), (blockIndex 185), mark44, mark185, template313, [
       (EN.Certificate.SharedKeys.v23614, maskMove497), (EN.Certificate.SharedKeys.v23693,
       maskMove1143)]⟩,
     ⟨(blockIndex 44), (blockIndex 186), mark44, mark186, template313, [
       (EN.Certificate.SharedKeys.v23619, maskMove495), (EN.Certificate.SharedKeys.v23707,
       maskMove1143)]⟩,
     ⟨(blockIndex 44), (blockIndex 187), mark44, mark187, template313, [
       (EN.Certificate.SharedKeys.v23620, maskMove495), (EN.Certificate.SharedKeys.v23708,
       maskMove1144)]⟩,
     ⟨(blockIndex 44), (blockIndex 188), mark44, mark188, template314, [
       (EN.Certificate.SharedKeys.v23633, maskMove500), (EN.Certificate.SharedKeys.v23761,
       maskMove1149)]⟩,
     ⟨(blockIndex 44), (blockIndex 189), mark44, mark189, template314, [
       (EN.Certificate.SharedKeys.v23638, maskMove500), (EN.Certificate.SharedKeys.v23765,
       maskMove1149)]⟩,
     ⟨(blockIndex 44), (blockIndex 190), mark44, mark190, template314, [
       (EN.Certificate.SharedKeys.v23639, maskMove500), (EN.Certificate.SharedKeys.v23766,
       maskMove1149)]⟩,
     ⟨(blockIndex 44), (blockIndex 191), mark44, mark191, template314, [
       (EN.Certificate.SharedKeys.v23629, maskMove500), (EN.Certificate.SharedKeys.v23733,
       maskMove1149)]⟩,
     ⟨(blockIndex 44), (blockIndex 192), mark44, mark192, template314, [
       (EN.Certificate.SharedKeys.v23642, maskMove500), (EN.Certificate.SharedKeys.v23768,
       maskMove1149)]⟩,
     ⟨(blockIndex 44), (blockIndex 193), mark44, mark193, template314, [
       (EN.Certificate.SharedKeys.v23635, maskMove502), (EN.Certificate.SharedKeys.v23741,
       maskMove1149)]⟩,
     ⟨(blockIndex 44), (blockIndex 194), mark44, mark194, template314, [
       (EN.Certificate.SharedKeys.v23640, maskMove500), (EN.Certificate.SharedKeys.v23755,
       maskMove1149)]⟩,
     ⟨(blockIndex 44), (blockIndex 195), mark44, mark195, template314, [
       (EN.Certificate.SharedKeys.v23641, maskMove500), (EN.Certificate.SharedKeys.v23756,
       maskMove1150)]⟩,
     ⟨(blockIndex 44), (blockIndex 196), mark44, mark196, template315, [
       (EN.Certificate.SharedKeys.v23649, maskMove531), (EN.Certificate.SharedKeys.v23792,
       maskMove1205)]⟩] (by checked_rfl)

end Representatives5312

namespace Representatives5344


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 197), mark44, mark197, template315, [
      (EN.Certificate.SharedKeys.v23655, maskMove531), (EN.Certificate.SharedKeys.v23795,
      maskMove1205)]⟩,
     ⟨(blockIndex 44), (blockIndex 198), mark44, mark198, template315, [
       (EN.Certificate.SharedKeys.v23656, maskMove531), (EN.Certificate.SharedKeys.v23796,
       maskMove1205)]⟩,
     ⟨(blockIndex 44), (blockIndex 199), mark44, mark199, template315, [
       (EN.Certificate.SharedKeys.v23659, maskMove531), (EN.Certificate.SharedKeys.v23797,
       maskMove1205)]⟩,
     ⟨(blockIndex 44), (blockIndex 200), mark44, mark200, template315, [
       (EN.Certificate.SharedKeys.v23651, maskMove532), (EN.Certificate.SharedKeys.v23780,
       maskMove1205)]⟩,
     ⟨(blockIndex 44), (blockIndex 201), mark44, mark201, template315, [
       (EN.Certificate.SharedKeys.v23657, maskMove531), (EN.Certificate.SharedKeys.v23787,
       maskMove1205)]⟩,
     ⟨(blockIndex 44), (blockIndex 202), mark44, mark202, template315, [
       (EN.Certificate.SharedKeys.v23658, maskMove531), (EN.Certificate.SharedKeys.v23788,
       maskMove1206)]⟩,
     ⟨(blockIndex 44), (blockIndex 203), mark44, mark203, template316, [
       (EN.Certificate.SharedKeys.v23672, maskMove535), (EN.Certificate.SharedKeys.v23826,
       maskMove1210)]⟩,
     ⟨(blockIndex 44), (blockIndex 204), mark44, mark204, template316, [
       (EN.Certificate.SharedKeys.v23678, maskMove535), (EN.Certificate.SharedKeys.v23829,
       maskMove1210)]⟩,
     ⟨(blockIndex 44), (blockIndex 205), mark44, mark205, template316, [
       (EN.Certificate.SharedKeys.v23679, maskMove535), (EN.Certificate.SharedKeys.v23830,
       maskMove1210)]⟩,
     ⟨(blockIndex 44), (blockIndex 206), mark44, mark206, template316, [
       (EN.Certificate.SharedKeys.v23668, maskMove535), (EN.Certificate.SharedKeys.v23807,
       maskMove1210)]⟩,
     ⟨(blockIndex 44), (blockIndex 207), mark44, mark207, template316, [
       (EN.Certificate.SharedKeys.v23682, maskMove535), (EN.Certificate.SharedKeys.v23831,
       maskMove1210)]⟩,
     ⟨(blockIndex 44), (blockIndex 208), mark44, mark208, template316, [
       (EN.Certificate.SharedKeys.v23674, maskMove536), (EN.Certificate.SharedKeys.v23814,
       maskMove1210)]⟩,
     ⟨(blockIndex 44), (blockIndex 209), mark44, mark209, template316, [
       (EN.Certificate.SharedKeys.v23680, maskMove535), (EN.Certificate.SharedKeys.v23821,
       maskMove1210)]⟩,
     ⟨(blockIndex 44), (blockIndex 210), mark44, mark210, template316, [
       (EN.Certificate.SharedKeys.v23681, maskMove535), (EN.Certificate.SharedKeys.v23822,
       maskMove1211)]⟩,
     ⟨(blockIndex 44), (blockIndex 211), mark44, mark211, template317, [
       (EN.Certificate.SharedKeys.v23713, maskMove545), (EN.Certificate.SharedKeys.v23860,
       maskMove1225)]⟩,
     ⟨(blockIndex 44), (blockIndex 212), mark44, mark212, template317, [
       (EN.Certificate.SharedKeys.v23717, maskMove545), (EN.Certificate.SharedKeys.v23863,
       maskMove1225)]⟩,
     ⟨(blockIndex 44), (blockIndex 213), mark44, mark213, template317, [
       (EN.Certificate.SharedKeys.v23718, maskMove545), (EN.Certificate.SharedKeys.v23864,
       maskMove1225)]⟩,
     ⟨(blockIndex 44), (blockIndex 214), mark44, mark214, template317, [
       (EN.Certificate.SharedKeys.v23719, maskMove545), (EN.Certificate.SharedKeys.v23865,
       maskMove1225)]⟩,
     ⟨(blockIndex 44), (blockIndex 215), mark44, mark215, template317, [
       (EN.Certificate.SharedKeys.v23693, maskMove545), (EN.Certificate.SharedKeys.v23841,
       maskMove1225)]⟩,
     ⟨(blockIndex 44), (blockIndex 216), mark44, mark216, template317, [
       (EN.Certificate.SharedKeys.v23700, maskMove545), (EN.Certificate.SharedKeys.v23848,
       maskMove1225)]⟩,
     ⟨(blockIndex 44), (blockIndex 217), mark44, mark217, template317, [
       (EN.Certificate.SharedKeys.v23707, maskMove545), (EN.Certificate.SharedKeys.v23855,
       maskMove1225)]⟩,
     ⟨(blockIndex 44), (blockIndex 218), mark44, mark218, template317, [
       (EN.Certificate.SharedKeys.v23708, maskMove546), (EN.Certificate.SharedKeys.v23856,
       maskMove1226)]⟩,
     ⟨(blockIndex 44), (blockIndex 219), mark44, mark219, template318, [
       (EN.Certificate.SharedKeys.v23761, maskMove549), (EN.Certificate.SharedKeys.v23902,
       maskMove1231)]⟩,
     ⟨(blockIndex 44), (blockIndex 220), mark44, mark220, template318, [
       (EN.Certificate.SharedKeys.v23765, maskMove549), (EN.Certificate.SharedKeys.v23905,
       maskMove1231)]⟩,
     ⟨(blockIndex 44), (blockIndex 221), mark44, mark221, template318, [
       (EN.Certificate.SharedKeys.v23766, maskMove549), (EN.Certificate.SharedKeys.v23906,
       maskMove1231)]⟩,
     ⟨(blockIndex 44), (blockIndex 222), mark44, mark222, template318, [
       (EN.Certificate.SharedKeys.v23733, maskMove549), (EN.Certificate.SharedKeys.v23876,
       maskMove1231)]⟩,
     ⟨(blockIndex 44), (blockIndex 223), mark44, mark223, template318, [
       (EN.Certificate.SharedKeys.v23767, maskMove549), (EN.Certificate.SharedKeys.v23907,
       maskMove1231)]⟩,
     ⟨(blockIndex 44), (blockIndex 224), mark44, mark224, template318, [
       (EN.Certificate.SharedKeys.v23741, maskMove549), (EN.Certificate.SharedKeys.v23883,
       maskMove1231)]⟩,
     ⟨(blockIndex 44), (blockIndex 225), mark44, mark225, template318, [
       (EN.Certificate.SharedKeys.v23748, maskMove549), (EN.Certificate.SharedKeys.v23890,
       maskMove1231)]⟩,
     ⟨(blockIndex 44), (blockIndex 226), mark44, mark226, template318, [
       (EN.Certificate.SharedKeys.v23755, maskMove549), (EN.Certificate.SharedKeys.v23897,
       maskMove1231)]⟩,
     ⟨(blockIndex 44), (blockIndex 227), mark44, mark227, template318, [
       (EN.Certificate.SharedKeys.v23756, maskMove550), (EN.Certificate.SharedKeys.v23898,
       maskMove1232)]⟩,
     ⟨(blockIndex 46), (blockIndex 46), mark46, mark46, template300, [
       (EN.Certificate.SharedKeys.v17742, maskMove149), (EN.Certificate.SharedKeys.v21566,
       maskMove805)]⟩] (by checked_rfl)

end Representatives5344

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives5376


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 46), (blockIndex 47), mark46, mark47, template300, [
      (EN.Certificate.SharedKeys.v17743, maskMove150), (EN.Certificate.SharedKeys.v21567,
      maskMove806)]⟩,
     ⟨(blockIndex 46), (blockIndex 48), mark46, mark48, template300, [
       (EN.Certificate.SharedKeys.v17744, maskMove150), (EN.Certificate.SharedKeys.v21568,
       maskMove806)]⟩,
     ⟨(blockIndex 46), (blockIndex 49), mark46, mark49, template301, [
       (EN.Certificate.SharedKeys.v17789, maskMove151), (EN.Certificate.SharedKeys.v21576,
       maskMove810)]⟩,
     ⟨(blockIndex 46), (blockIndex 50), mark46, mark50, template301, [
       (EN.Certificate.SharedKeys.v17803, maskMove151), (EN.Certificate.SharedKeys.v21582,
       maskMove810)]⟩,
     ⟨(blockIndex 46), (blockIndex 52), mark46, mark52, template301, [
       (EN.Certificate.SharedKeys.v17796, maskMove151), (EN.Certificate.SharedKeys.v21577,
       maskMove812)]⟩,
     ⟨(blockIndex 46), (blockIndex 53), mark46, mark53, template301, [
       (EN.Certificate.SharedKeys.v17808, maskMove151), (EN.Certificate.SharedKeys.v21587,
       maskMove810)]⟩,
     ⟨(blockIndex 46), (blockIndex 54), mark46, mark54, template301, [
       (EN.Certificate.SharedKeys.v17809, maskMove151), (EN.Certificate.SharedKeys.v21585,
       maskMove810)]⟩,
     ⟨(blockIndex 46), (blockIndex 55), mark46, mark55, template301, [
       (EN.Certificate.SharedKeys.v17811, maskMove151), (EN.Certificate.SharedKeys.v21589,
       maskMove810)]⟩,
     ⟨(blockIndex 46), (blockIndex 56), mark46, mark56, template302, [
       (EN.Certificate.SharedKeys.v04504, maskMove25)]⟩,
     ⟨(blockIndex 46), (blockIndex 57), mark46, mark57, template303, [
       (EN.Certificate.SharedKeys.v21630, maskMove191), (EN.Certificate.SharedKeys.v22152,
       maskMove844)]⟩,
     ⟨(blockIndex 46), (blockIndex 58), mark46, mark58, template302, [
       (EN.Certificate.SharedKeys.v04527, maskMove24)]⟩,
     ⟨(blockIndex 46), (blockIndex 59), mark46, mark59, template303, [
       (EN.Certificate.SharedKeys.v21625, maskMove191), (EN.Certificate.SharedKeys.v22159,
       maskMove844)]⟩,
     ⟨(blockIndex 46), (blockIndex 60), mark46, mark60, template302, [
       (EN.Certificate.SharedKeys.v04526, maskMove25)]⟩,
     ⟨(blockIndex 46), (blockIndex 61), mark46, mark61, template303, [
       (EN.Certificate.SharedKeys.v21634, maskMove191), (EN.Certificate.SharedKeys.v22165,
       maskMove844)]⟩,
     ⟨(blockIndex 46), (blockIndex 62), mark46, mark62, template302, [
       (EN.Certificate.SharedKeys.v04539, maskMove25)]⟩,
     ⟨(blockIndex 46), (blockIndex 63), mark46, mark63, template303, [
       (EN.Certificate.SharedKeys.v21639, maskMove191), (EN.Certificate.SharedKeys.v22180,
       maskMove844)]⟩,
     ⟨(blockIndex 46), (blockIndex 64), mark46, mark64, template303, [
       (EN.Certificate.SharedKeys.v21637, maskMove191), (EN.Certificate.SharedKeys.v22174,
       maskMove844)]⟩,
     ⟨(blockIndex 46), (blockIndex 65), mark46, mark65, template304, [
       (EN.Certificate.SharedKeys.v21695, maskMove195), (EN.Certificate.SharedKeys.v22197,
       maskMove846)]⟩,
     ⟨(blockIndex 46), (blockIndex 66), mark46, mark66, template304, [
       (EN.Certificate.SharedKeys.v21690, maskMove195), (EN.Certificate.SharedKeys.v22204,
       maskMove846)]⟩,
     ⟨(blockIndex 46), (blockIndex 67), mark46, mark67, template304, [
       (EN.Certificate.SharedKeys.v21699, maskMove195), (EN.Certificate.SharedKeys.v22210,
       maskMove846)]⟩,
     ⟨(blockIndex 46), (blockIndex 68), mark46, mark68, template304, [
       (EN.Certificate.SharedKeys.v21690, maskMove196), (EN.Certificate.SharedKeys.v22189,
       maskMove846)]⟩,
     ⟨(blockIndex 46), (blockIndex 69), mark46, mark69, template304, [
       (EN.Certificate.SharedKeys.v21704, maskMove195), (EN.Certificate.SharedKeys.v22225,
       maskMove846)]⟩,
     ⟨(blockIndex 46), (blockIndex 70), mark46, mark70, template304, [
       (EN.Certificate.SharedKeys.v21702, maskMove195), (EN.Certificate.SharedKeys.v22219,
       maskMove846)]⟩,
     ⟨(blockIndex 46), (blockIndex 71), mark46, mark71, template305, [
       (EN.Certificate.SharedKeys.v22084, maskMove208), (EN.Certificate.SharedKeys.v22716,
       maskMove854)]⟩,
     ⟨(blockIndex 46), (blockIndex 72), mark46, mark72, template305, [
       (EN.Certificate.SharedKeys.v22090, maskMove208), (EN.Certificate.SharedKeys.v22724,
       maskMove854)]⟩,
     ⟨(blockIndex 46), (blockIndex 73), mark46, mark73, template305, [
       (EN.Certificate.SharedKeys.v22095, maskMove208), (EN.Certificate.SharedKeys.v22731,
       maskMove854)]⟩,
     ⟨(blockIndex 46), (blockIndex 74), mark46, mark74, template305, [
       (EN.Certificate.SharedKeys.v22104, maskMove208), (EN.Certificate.SharedKeys.v22751,
       maskMove854)]⟩,
     ⟨(blockIndex 46), (blockIndex 75), mark46, mark75, template305, [
       (EN.Certificate.SharedKeys.v22099, maskMove208), (EN.Certificate.SharedKeys.v22737,
       maskMove854)]⟩,
     ⟨(blockIndex 46), (blockIndex 76), mark46, mark76, template305, [
       (EN.Certificate.SharedKeys.v22102, maskMove208), (EN.Certificate.SharedKeys.v22746,
       maskMove854)]⟩,
     ⟨(blockIndex 46), (blockIndex 77), mark46, mark77, template306, [
       (EN.Certificate.SharedKeys.v22121, maskMove211), (EN.Certificate.SharedKeys.v22771,
       maskMove857)]⟩,
     ⟨(blockIndex 46), (blockIndex 78), mark46, mark78, template306, [
       (EN.Certificate.SharedKeys.v22127, maskMove211), (EN.Certificate.SharedKeys.v22779,
       maskMove857)]⟩,
     ⟨(blockIndex 46), (blockIndex 79), mark46, mark79, template306, [
       (EN.Certificate.SharedKeys.v22132, maskMove211), (EN.Certificate.SharedKeys.v22786,
       maskMove857)]⟩] (by checked_rfl)

end Representatives5376

namespace Representatives5408


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 46), (blockIndex 80), mark46, mark80, template306, [
      (EN.Certificate.SharedKeys.v22114, maskMove211), (EN.Certificate.SharedKeys.v22762,
      maskMove857)]⟩,
     ⟨(blockIndex 46), (blockIndex 81), mark46, mark81, template306, [
       (EN.Certificate.SharedKeys.v22141, maskMove211), (EN.Certificate.SharedKeys.v22806,
       maskMove857)]⟩,
     ⟨(blockIndex 46), (blockIndex 82), mark46, mark82, template306, [
       (EN.Certificate.SharedKeys.v22136, maskMove211), (EN.Certificate.SharedKeys.v22792,
       maskMove857)]⟩,
     ⟨(blockIndex 46), (blockIndex 83), mark46, mark83, template306, [
       (EN.Certificate.SharedKeys.v22139, maskMove211), (EN.Certificate.SharedKeys.v22801,
       maskMove857)]⟩,
     ⟨(blockIndex 46), (blockIndex 84), mark46, mark84, template307, [
       (EN.Certificate.SharedKeys.v22150, maskMove243), (EN.Certificate.SharedKeys.v22891,
       maskMove886)]⟩,
     ⟨(blockIndex 46), (blockIndex 85), mark46, mark85, template307, [
       (EN.Certificate.SharedKeys.v22157, maskMove243), (EN.Certificate.SharedKeys.v22897,
       maskMove886)]⟩,
     ⟨(blockIndex 46), (blockIndex 86), mark46, mark86, template307, [
       (EN.Certificate.SharedKeys.v22163, maskMove243), (EN.Certificate.SharedKeys.v22902,
       maskMove886)]⟩,
     ⟨(blockIndex 46), (blockIndex 87), mark46, mark87, template307, [
       (EN.Certificate.SharedKeys.v22175, maskMove243), (EN.Certificate.SharedKeys.v22914,
       maskMove886)]⟩,
     ⟨(blockIndex 46), (blockIndex 88), mark46, mark88, template307, [
       (EN.Certificate.SharedKeys.v22168, maskMove243), (EN.Certificate.SharedKeys.v22907,
       maskMove886)]⟩,
     ⟨(blockIndex 46), (blockIndex 89), mark46, mark89, template307, [
       (EN.Certificate.SharedKeys.v22172, maskMove243), (EN.Certificate.SharedKeys.v22911,
       maskMove886)]⟩,
     ⟨(blockIndex 46), (blockIndex 90), mark46, mark90, template308, [
       (EN.Certificate.SharedKeys.v22195, maskMove246), (EN.Certificate.SharedKeys.v22930,
       maskMove889)]⟩,
     ⟨(blockIndex 46), (blockIndex 91), mark46, mark91, template308, [
       (EN.Certificate.SharedKeys.v22202, maskMove246), (EN.Certificate.SharedKeys.v22936,
       maskMove889)]⟩,
     ⟨(blockIndex 46), (blockIndex 92), mark46, mark92, template308, [
       (EN.Certificate.SharedKeys.v22208, maskMove246), (EN.Certificate.SharedKeys.v22941,
       maskMove889)]⟩,
     ⟨(blockIndex 46), (blockIndex 93), mark46, mark93, template308, [
       (EN.Certificate.SharedKeys.v22187, maskMove246), (EN.Certificate.SharedKeys.v22923,
       maskMove889)]⟩,
     ⟨(blockIndex 46), (blockIndex 94), mark46, mark94, template308, [
       (EN.Certificate.SharedKeys.v22220, maskMove246), (EN.Certificate.SharedKeys.v22953,
       maskMove889)]⟩,
     ⟨(blockIndex 46), (blockIndex 95), mark46, mark95, template308, [
       (EN.Certificate.SharedKeys.v22213, maskMove246), (EN.Certificate.SharedKeys.v22946,
       maskMove889)]⟩,
     ⟨(blockIndex 46), (blockIndex 96), mark46, mark96, template308, [
       (EN.Certificate.SharedKeys.v22217, maskMove246), (EN.Certificate.SharedKeys.v22950,
       maskMove889)]⟩,
     ⟨(blockIndex 46), (blockIndex 97), mark46, mark97, template309, [
       (EN.Certificate.SharedKeys.v22715, maskMove254), (EN.Certificate.SharedKeys.v23247,
       maskMove898)]⟩,
     ⟨(blockIndex 46), (blockIndex 98), mark46, mark98, template309, [
       (EN.Certificate.SharedKeys.v22723, maskMove254), (EN.Certificate.SharedKeys.v23254,
       maskMove898)]⟩,
     ⟨(blockIndex 46), (blockIndex 99), mark46, mark99, template309, [
       (EN.Certificate.SharedKeys.v22730, maskMove254), (EN.Certificate.SharedKeys.v23260,
       maskMove898)]⟩,
     ⟨(blockIndex 46), (blockIndex 100), mark46, mark100, template309, [
       (EN.Certificate.SharedKeys.v22748, maskMove254), (EN.Certificate.SharedKeys.v23276,
       maskMove898)]⟩,
     ⟨(blockIndex 46), (blockIndex 101), mark46, mark101, template309, [
       (EN.Certificate.SharedKeys.v22736, maskMove254), (EN.Certificate.SharedKeys.v23265,
       maskMove898)]⟩,
     ⟨(blockIndex 46), (blockIndex 102), mark46, mark102, template309, [
       (EN.Certificate.SharedKeys.v22741, maskMove254), (EN.Certificate.SharedKeys.v23270,
       maskMove898)]⟩,
     ⟨(blockIndex 46), (blockIndex 103), mark46, mark103, template309, [
       (EN.Certificate.SharedKeys.v22745, maskMove254), (EN.Certificate.SharedKeys.v23274,
       maskMove898)]⟩,
     ⟨(blockIndex 46), (blockIndex 104), mark46, mark104, template310, [
       (EN.Certificate.SharedKeys.v22770, maskMove256), (EN.Certificate.SharedKeys.v23295,
       maskMove902)]⟩,
     ⟨(blockIndex 46), (blockIndex 105), mark46, mark105, template310, [
       (EN.Certificate.SharedKeys.v22778, maskMove256), (EN.Certificate.SharedKeys.v23302,
       maskMove902)]⟩,
     ⟨(blockIndex 46), (blockIndex 106), mark46, mark106, template310, [
       (EN.Certificate.SharedKeys.v22785, maskMove256), (EN.Certificate.SharedKeys.v23308,
       maskMove902)]⟩,
     ⟨(blockIndex 46), (blockIndex 107), mark46, mark107, template310, [
       (EN.Certificate.SharedKeys.v22761, maskMove256), (EN.Certificate.SharedKeys.v23287,
       maskMove902)]⟩,
     ⟨(blockIndex 46), (blockIndex 108), mark46, mark108, template310, [
       (EN.Certificate.SharedKeys.v22803, maskMove256), (EN.Certificate.SharedKeys.v23324,
       maskMove902)]⟩,
     ⟨(blockIndex 46), (blockIndex 109), mark46, mark109, template310, [
       (EN.Certificate.SharedKeys.v22791, maskMove256), (EN.Certificate.SharedKeys.v23313,
       maskMove902)]⟩,
     ⟨(blockIndex 46), (blockIndex 110), mark46, mark110, template310, [
       (EN.Certificate.SharedKeys.v22796, maskMove256), (EN.Certificate.SharedKeys.v23318,
       maskMove902)]⟩,
     ⟨(blockIndex 46), (blockIndex 111), mark46, mark111, template310, [
       (EN.Certificate.SharedKeys.v22800, maskMove256), (EN.Certificate.SharedKeys.v23322,
       maskMove902)]⟩] (by checked_rfl)

end Representatives5408

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives5440


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 46), (blockIndex 168), mark46, mark168, template311, [
      (EN.Certificate.SharedKeys.v23485, maskMove481), (EN.Certificate.SharedKeys.v23654,
      maskMove1125)]⟩,
     ⟨(blockIndex 46), (blockIndex 169), mark46, mark169, template311, [
       (EN.Certificate.SharedKeys.v23491, maskMove481), (EN.Certificate.SharedKeys.v23661,
       maskMove1125)]⟩,
     ⟨(blockIndex 46), (blockIndex 171), mark46, mark171, template311, [
       (EN.Certificate.SharedKeys.v23497, maskMove481), (EN.Certificate.SharedKeys.v23664,
       maskMove1126)]⟩,
     ⟨(blockIndex 46), (blockIndex 172), mark46, mark172, template311, [
       (EN.Certificate.SharedKeys.v23495, maskMove481), (EN.Certificate.SharedKeys.v23660,
       maskMove1126)]⟩,
     ⟨(blockIndex 46), (blockIndex 174), mark46, mark174, template312, [
       (EN.Certificate.SharedKeys.v23510, maskMove485), (EN.Certificate.SharedKeys.v23677,
       maskMove1128)]⟩,
     ⟨(blockIndex 46), (blockIndex 175), mark46, mark175, template312, [
       (EN.Certificate.SharedKeys.v23516, maskMove485), (EN.Certificate.SharedKeys.v23684,
       maskMove1128)]⟩,
     ⟨(blockIndex 46), (blockIndex 177), mark46, mark177, template312, [
       (EN.Certificate.SharedKeys.v23505, maskMove485), (EN.Certificate.SharedKeys.v23670,
       maskMove1129)]⟩,
     ⟨(blockIndex 46), (blockIndex 178), mark46, mark178, template312, [
       (EN.Certificate.SharedKeys.v23522, maskMove485), (EN.Certificate.SharedKeys.v23687,
       maskMove1129)]⟩,
     ⟨(blockIndex 46), (blockIndex 179), mark46, mark179, template312, [
       (EN.Certificate.SharedKeys.v23520, maskMove485), (EN.Certificate.SharedKeys.v23683,
       maskMove1129)]⟩,
     ⟨(blockIndex 46), (blockIndex 181), mark46, mark181, template313, [
       (EN.Certificate.SharedKeys.v23615, maskMove495), (EN.Certificate.SharedKeys.v23715,
       maskMove1143)]⟩,
     ⟨(blockIndex 46), (blockIndex 182), mark46, mark182, template313, [
       (EN.Certificate.SharedKeys.v23621, maskMove495), (EN.Certificate.SharedKeys.v23720,
       maskMove1143)]⟩,
     ⟨(blockIndex 46), (blockIndex 184), mark46, mark184, template313, [
       (EN.Certificate.SharedKeys.v23623, maskMove495), (EN.Certificate.SharedKeys.v23725,
       maskMove1143)]⟩,
     ⟨(blockIndex 46), (blockIndex 185), mark46, mark185, template313, [
       (EN.Certificate.SharedKeys.v23615, maskMove497), (EN.Certificate.SharedKeys.v23695,
       maskMove1143)]⟩,
     ⟨(blockIndex 46), (blockIndex 186), mark46, mark186, template313, [
       (EN.Certificate.SharedKeys.v23621, maskMove497), (EN.Certificate.SharedKeys.v23710,
       maskMove1143)]⟩,
     ⟨(blockIndex 46), (blockIndex 188), mark46, mark188, template314, [
       (EN.Certificate.SharedKeys.v23636, maskMove500), (EN.Certificate.SharedKeys.v23763,
       maskMove1149)]⟩,
     ⟨(blockIndex 46), (blockIndex 189), mark46, mark189, template314, [
       (EN.Certificate.SharedKeys.v23642, maskMove500), (EN.Certificate.SharedKeys.v23768,
       maskMove1149)]⟩,
     ⟨(blockIndex 46), (blockIndex 191), mark46, mark191, template314, [
       (EN.Certificate.SharedKeys.v23630, maskMove500), (EN.Certificate.SharedKeys.v23735,
       maskMove1149)]⟩,
     ⟨(blockIndex 46), (blockIndex 192), mark46, mark192, template314, [
       (EN.Certificate.SharedKeys.v23644, maskMove500), (EN.Certificate.SharedKeys.v23773,
       maskMove1149)]⟩,
     ⟨(blockIndex 46), (blockIndex 193), mark46, mark193, template314, [
       (EN.Certificate.SharedKeys.v23636, maskMove502), (EN.Certificate.SharedKeys.v23743,
       maskMove1149)]⟩,
     ⟨(blockIndex 46), (blockIndex 194), mark46, mark194, template314, [
       (EN.Certificate.SharedKeys.v23642, maskMove502), (EN.Certificate.SharedKeys.v23758,
       maskMove1149)]⟩,
     ⟨(blockIndex 46), (blockIndex 196), mark46, mark196, template315, [
       (EN.Certificate.SharedKeys.v23652, maskMove531), (EN.Certificate.SharedKeys.v23793,
       maskMove1205)]⟩,
     ⟨(blockIndex 46), (blockIndex 197), mark46, mark197, template315, [
       (EN.Certificate.SharedKeys.v23659, maskMove531), (EN.Certificate.SharedKeys.v23797,
       maskMove1205)]⟩,
     ⟨(blockIndex 46), (blockIndex 199), mark46, mark199, template315, [
       (EN.Certificate.SharedKeys.v23662, maskMove531), (EN.Certificate.SharedKeys.v23799,
       maskMove1205)]⟩,
     ⟨(blockIndex 46), (blockIndex 200), mark46, mark200, template315, [
       (EN.Certificate.SharedKeys.v23652, maskMove532), (EN.Certificate.SharedKeys.v23781,
       maskMove1205)]⟩,
     ⟨(blockIndex 46), (blockIndex 201), mark46, mark201, template315, [
       (EN.Certificate.SharedKeys.v23659, maskMove532), (EN.Certificate.SharedKeys.v23789,
       maskMove1205)]⟩,
     ⟨(blockIndex 46), (blockIndex 203), mark46, mark203, template316, [
       (EN.Certificate.SharedKeys.v23675, maskMove535), (EN.Certificate.SharedKeys.v23827,
       maskMove1210)]⟩,
     ⟨(blockIndex 46), (blockIndex 204), mark46, mark204, template316, [
       (EN.Certificate.SharedKeys.v23682, maskMove535), (EN.Certificate.SharedKeys.v23831,
       maskMove1210)]⟩,
     ⟨(blockIndex 46), (blockIndex 206), mark46, mark206, template316, [
       (EN.Certificate.SharedKeys.v23669, maskMove535), (EN.Certificate.SharedKeys.v23808,
       maskMove1210)]⟩,
     ⟨(blockIndex 46), (blockIndex 207), mark46, mark207, template316, [
       (EN.Certificate.SharedKeys.v23685, maskMove535), (EN.Certificate.SharedKeys.v23833,
       maskMove1210)]⟩,
     ⟨(blockIndex 46), (blockIndex 208), mark46, mark208, template316, [
       (EN.Certificate.SharedKeys.v23675, maskMove536), (EN.Certificate.SharedKeys.v23815,
       maskMove1210)]⟩,
     ⟨(blockIndex 46), (blockIndex 209), mark46, mark209, template316, [
       (EN.Certificate.SharedKeys.v23682, maskMove536), (EN.Certificate.SharedKeys.v23823,
       maskMove1210)]⟩,
     ⟨(blockIndex 46), (blockIndex 211), mark46, mark211, template317, [
       (EN.Certificate.SharedKeys.v23714, maskMove545), (EN.Certificate.SharedKeys.v23861,
       maskMove1225)]⟩] (by checked_rfl)

end Representatives5440

namespace Representatives5472


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 46), (blockIndex 212), mark46, mark212, template317, [
      (EN.Certificate.SharedKeys.v23719, maskMove545), (EN.Certificate.SharedKeys.v23865,
      maskMove1225)]⟩,
     ⟨(blockIndex 46), (blockIndex 214), mark46, mark214, template317, [
       (EN.Certificate.SharedKeys.v23722, maskMove545), (EN.Certificate.SharedKeys.v23867,
       maskMove1225)]⟩,
     ⟨(blockIndex 46), (blockIndex 215), mark46, mark215, template317, [
       (EN.Certificate.SharedKeys.v23694, maskMove545), (EN.Certificate.SharedKeys.v23842,
       maskMove1225)]⟩,
     ⟨(blockIndex 46), (blockIndex 216), mark46, mark216, template317, [
       (EN.Certificate.SharedKeys.v23701, maskMove545), (EN.Certificate.SharedKeys.v23849,
       maskMove1225)]⟩,
     ⟨(blockIndex 46), (blockIndex 217), mark46, mark217, template317, [
       (EN.Certificate.SharedKeys.v23709, maskMove545), (EN.Certificate.SharedKeys.v23857,
       maskMove1225)]⟩,
     ⟨(blockIndex 46), (blockIndex 219), mark46, mark219, template318, [
       (EN.Certificate.SharedKeys.v23762, maskMove549), (EN.Certificate.SharedKeys.v23903,
       maskMove1231)]⟩,
     ⟨(blockIndex 46), (blockIndex 220), mark46, mark220, template318, [
       (EN.Certificate.SharedKeys.v23767, maskMove549), (EN.Certificate.SharedKeys.v23907,
       maskMove1231)]⟩,
     ⟨(blockIndex 46), (blockIndex 222), mark46, mark222, template318, [
       (EN.Certificate.SharedKeys.v23734, maskMove549), (EN.Certificate.SharedKeys.v23877,
       maskMove1231)]⟩,
     ⟨(blockIndex 46), (blockIndex 223), mark46, mark223, template318, [
       (EN.Certificate.SharedKeys.v23770, maskMove549), (EN.Certificate.SharedKeys.v23909,
       maskMove1231)]⟩,
     ⟨(blockIndex 46), (blockIndex 224), mark46, mark224, template318, [
       (EN.Certificate.SharedKeys.v23742, maskMove549), (EN.Certificate.SharedKeys.v23884,
       maskMove1231)]⟩,
     ⟨(blockIndex 46), (blockIndex 225), mark46, mark225, template318, [
       (EN.Certificate.SharedKeys.v23749, maskMove549), (EN.Certificate.SharedKeys.v23891,
       maskMove1231)]⟩,
     ⟨(blockIndex 46), (blockIndex 226), mark46, mark226, template318, [
       (EN.Certificate.SharedKeys.v23757, maskMove549), (EN.Certificate.SharedKeys.v23899,
       maskMove1231)]⟩,
     ⟨(blockIndex 47), (blockIndex 47), mark47, mark47, template300, [
       (EN.Certificate.SharedKeys.v17746, maskMove149), (EN.Certificate.SharedKeys.v21567,
       maskMove809)]⟩,
     ⟨(blockIndex 47), (blockIndex 48), mark47, mark48, template300, [
       (EN.Certificate.SharedKeys.v17748, maskMove149), (EN.Certificate.SharedKeys.v21569,
       maskMove807)]⟩,
     ⟨(blockIndex 47), (blockIndex 49), mark47, mark49, template301, [
       (EN.Certificate.SharedKeys.v17791, maskMove151), (EN.Certificate.SharedKeys.v21576,
       maskMove811)]⟩,
     ⟨(blockIndex 47), (blockIndex 50), mark47, mark50, template301, [
       (EN.Certificate.SharedKeys.v17805, maskMove151), (EN.Certificate.SharedKeys.v21582,
       maskMove811)]⟩,
     ⟨(blockIndex 47), (blockIndex 52), mark47, mark52, template301, [
       (EN.Certificate.SharedKeys.v17798, maskMove151), (EN.Certificate.SharedKeys.v21577,
       maskMove813)]⟩,
     ⟨(blockIndex 47), (blockIndex 53), mark47, mark53, template301, [
       (EN.Certificate.SharedKeys.v17810, maskMove151), (EN.Certificate.SharedKeys.v21588,
       maskMove810)]⟩,
     ⟨(blockIndex 47), (blockIndex 54), mark47, mark54, template301, [
       (EN.Certificate.SharedKeys.v17814, maskMove151), (EN.Certificate.SharedKeys.v21585,
       maskMove811)]⟩,
     ⟨(blockIndex 47), (blockIndex 55), mark47, mark55, template301, [
       (EN.Certificate.SharedKeys.v17818, maskMove151), (EN.Certificate.SharedKeys.v21590,
       maskMove811)]⟩,
     ⟨(blockIndex 47), (blockIndex 56), mark47, mark56, template302, [
       (EN.Certificate.SharedKeys.v04504, maskMove27)]⟩,
     ⟨(blockIndex 47), (blockIndex 57), mark47, mark57, template303, [
       (EN.Certificate.SharedKeys.v21630, maskMove192), (EN.Certificate.SharedKeys.v22150,
       maskMove844)]⟩,
     ⟨(blockIndex 47), (blockIndex 58), mark47, mark58, template302, [
       (EN.Certificate.SharedKeys.v04527, maskMove26)]⟩,
     ⟨(blockIndex 47), (blockIndex 59), mark47, mark59, template303, [
       (EN.Certificate.SharedKeys.v21625, maskMove192), (EN.Certificate.SharedKeys.v22157,
       maskMove844)]⟩,
     ⟨(blockIndex 47), (blockIndex 60), mark47, mark60, template302, [
       (EN.Certificate.SharedKeys.v04526, maskMove27)]⟩,
     ⟨(blockIndex 47), (blockIndex 61), mark47, mark61, template303, [
       (EN.Certificate.SharedKeys.v21634, maskMove192), (EN.Certificate.SharedKeys.v22163,
       maskMove844)]⟩,
     ⟨(blockIndex 47), (blockIndex 62), mark47, mark62, template302, [
       (EN.Certificate.SharedKeys.v04545, maskMove25)]⟩,
     ⟨(blockIndex 47), (blockIndex 63), mark47, mark63, template303, [
       (EN.Certificate.SharedKeys.v21640, maskMove191), (EN.Certificate.SharedKeys.v22177,
       maskMove844)]⟩,
     ⟨(blockIndex 47), (blockIndex 64), mark47, mark64, template303, [
       (EN.Certificate.SharedKeys.v21637, maskMove192), (EN.Certificate.SharedKeys.v22172,
       maskMove844)]⟩,
     ⟨(blockIndex 47), (blockIndex 65), mark47, mark65, template304, [
       (EN.Certificate.SharedKeys.v21695, maskMove197), (EN.Certificate.SharedKeys.v22195,
       maskMove846)]⟩,
     ⟨(blockIndex 47), (blockIndex 66), mark47, mark66, template304, [
       (EN.Certificate.SharedKeys.v21690, maskMove197), (EN.Certificate.SharedKeys.v22202,
       maskMove846)]⟩,
     ⟨(blockIndex 47), (blockIndex 67), mark47, mark67, template304, [
       (EN.Certificate.SharedKeys.v21699, maskMove197), (EN.Certificate.SharedKeys.v22208,
       maskMove846)]⟩] (by checked_rfl)

end Representatives5472

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives5504


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 47), (blockIndex 68), mark47, mark68, template304, [
      (EN.Certificate.SharedKeys.v21690, maskMove198), (EN.Certificate.SharedKeys.v22187,
      maskMove846)]⟩,
     ⟨(blockIndex 47), (blockIndex 69), mark47, mark69, template304, [
       (EN.Certificate.SharedKeys.v21705, maskMove195), (EN.Certificate.SharedKeys.v22222,
       maskMove846)]⟩,
     ⟨(blockIndex 47), (blockIndex 70), mark47, mark70, template304, [
       (EN.Certificate.SharedKeys.v21702, maskMove197), (EN.Certificate.SharedKeys.v22217,
       maskMove846)]⟩,
     ⟨(blockIndex 47), (blockIndex 71), mark47, mark71, template305, [
       (EN.Certificate.SharedKeys.v22084, maskMove209), (EN.Certificate.SharedKeys.v22715,
       maskMove854)]⟩,
     ⟨(blockIndex 47), (blockIndex 72), mark47, mark72, template305, [
       (EN.Certificate.SharedKeys.v22090, maskMove209), (EN.Certificate.SharedKeys.v22723,
       maskMove854)]⟩,
     ⟨(blockIndex 47), (blockIndex 73), mark47, mark73, template305, [
       (EN.Certificate.SharedKeys.v22095, maskMove209), (EN.Certificate.SharedKeys.v22730,
       maskMove854)]⟩,
     ⟨(blockIndex 47), (blockIndex 74), mark47, mark74, template305, [
       (EN.Certificate.SharedKeys.v22105, maskMove208), (EN.Certificate.SharedKeys.v22749,
       maskMove854)]⟩,
     ⟨(blockIndex 47), (blockIndex 75), mark47, mark75, template305, [
       (EN.Certificate.SharedKeys.v22099, maskMove209), (EN.Certificate.SharedKeys.v22736,
       maskMove854)]⟩,
     ⟨(blockIndex 47), (blockIndex 76), mark47, mark76, template305, [
       (EN.Certificate.SharedKeys.v22102, maskMove209), (EN.Certificate.SharedKeys.v22745,
       maskMove854)]⟩,
     ⟨(blockIndex 47), (blockIndex 77), mark47, mark77, template306, [
       (EN.Certificate.SharedKeys.v22121, maskMove212), (EN.Certificate.SharedKeys.v22770,
       maskMove857)]⟩,
     ⟨(blockIndex 47), (blockIndex 78), mark47, mark78, template306, [
       (EN.Certificate.SharedKeys.v22127, maskMove212), (EN.Certificate.SharedKeys.v22778,
       maskMove857)]⟩,
     ⟨(blockIndex 47), (blockIndex 79), mark47, mark79, template306, [
       (EN.Certificate.SharedKeys.v22132, maskMove212), (EN.Certificate.SharedKeys.v22785,
       maskMove857)]⟩,
     ⟨(blockIndex 47), (blockIndex 80), mark47, mark80, template306, [
       (EN.Certificate.SharedKeys.v22114, maskMove212), (EN.Certificate.SharedKeys.v22761,
       maskMove857)]⟩,
     ⟨(blockIndex 47), (blockIndex 81), mark47, mark81, template306, [
       (EN.Certificate.SharedKeys.v22142, maskMove211), (EN.Certificate.SharedKeys.v22804,
       maskMove857)]⟩,
     ⟨(blockIndex 47), (blockIndex 82), mark47, mark82, template306, [
       (EN.Certificate.SharedKeys.v22136, maskMove212), (EN.Certificate.SharedKeys.v22791,
       maskMove857)]⟩,
     ⟨(blockIndex 47), (blockIndex 83), mark47, mark83, template306, [
       (EN.Certificate.SharedKeys.v22139, maskMove212), (EN.Certificate.SharedKeys.v22800,
       maskMove857)]⟩,
     ⟨(blockIndex 47), (blockIndex 84), mark47, mark84, template307, [
       (EN.Certificate.SharedKeys.v22152, maskMove243), (EN.Certificate.SharedKeys.v22891,
       maskMove887)]⟩,
     ⟨(blockIndex 47), (blockIndex 85), mark47, mark85, template307, [
       (EN.Certificate.SharedKeys.v22159, maskMove243), (EN.Certificate.SharedKeys.v22897,
       maskMove887)]⟩,
     ⟨(blockIndex 47), (blockIndex 86), mark47, mark86, template307, [
       (EN.Certificate.SharedKeys.v22165, maskMove243), (EN.Certificate.SharedKeys.v22902,
       maskMove887)]⟩,
     ⟨(blockIndex 47), (blockIndex 87), mark47, mark87, template307, [
       (EN.Certificate.SharedKeys.v22177, maskMove243), (EN.Certificate.SharedKeys.v22915,
       maskMove886)]⟩,
     ⟨(blockIndex 47), (blockIndex 88), mark47, mark88, template307, [
       (EN.Certificate.SharedKeys.v22170, maskMove243), (EN.Certificate.SharedKeys.v22908,
       maskMove886)]⟩,
     ⟨(blockIndex 47), (blockIndex 89), mark47, mark89, template307, [
       (EN.Certificate.SharedKeys.v22174, maskMove243), (EN.Certificate.SharedKeys.v22911,
       maskMove887)]⟩,
     ⟨(blockIndex 47), (blockIndex 90), mark47, mark90, template308, [
       (EN.Certificate.SharedKeys.v22197, maskMove246), (EN.Certificate.SharedKeys.v22930,
       maskMove890)]⟩,
     ⟨(blockIndex 47), (blockIndex 91), mark47, mark91, template308, [
       (EN.Certificate.SharedKeys.v22204, maskMove246), (EN.Certificate.SharedKeys.v22936,
       maskMove890)]⟩,
     ⟨(blockIndex 47), (blockIndex 92), mark47, mark92, template308, [
       (EN.Certificate.SharedKeys.v22210, maskMove246), (EN.Certificate.SharedKeys.v22941,
       maskMove890)]⟩,
     ⟨(blockIndex 47), (blockIndex 93), mark47, mark93, template308, [
       (EN.Certificate.SharedKeys.v22189, maskMove246), (EN.Certificate.SharedKeys.v22923,
       maskMove890)]⟩,
     ⟨(blockIndex 47), (blockIndex 94), mark47, mark94, template308, [
       (EN.Certificate.SharedKeys.v22222, maskMove246), (EN.Certificate.SharedKeys.v22954,
       maskMove889)]⟩,
     ⟨(blockIndex 47), (blockIndex 95), mark47, mark95, template308, [
       (EN.Certificate.SharedKeys.v22215, maskMove246), (EN.Certificate.SharedKeys.v22947,
       maskMove889)]⟩,
     ⟨(blockIndex 47), (blockIndex 96), mark47, mark96, template308, [
       (EN.Certificate.SharedKeys.v22219, maskMove246), (EN.Certificate.SharedKeys.v22950,
       maskMove890)]⟩,
     ⟨(blockIndex 47), (blockIndex 97), mark47, mark97, template309, [
       (EN.Certificate.SharedKeys.v22716, maskMove254), (EN.Certificate.SharedKeys.v23247,
       maskMove899)]⟩,
     ⟨(blockIndex 47), (blockIndex 98), mark47, mark98, template309, [
       (EN.Certificate.SharedKeys.v22724, maskMove254), (EN.Certificate.SharedKeys.v23254,
       maskMove899)]⟩,
     ⟨(blockIndex 47), (blockIndex 99), mark47, mark99, template309, [
       (EN.Certificate.SharedKeys.v22731, maskMove254), (EN.Certificate.SharedKeys.v23260,
       maskMove899)]⟩] (by checked_rfl)

end Representatives5504

namespace Representatives5536


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 47), (blockIndex 100), mark47, mark100, template309, [
      (EN.Certificate.SharedKeys.v22749, maskMove254), (EN.Certificate.SharedKeys.v23277,
      maskMove898)]⟩,
     ⟨(blockIndex 47), (blockIndex 101), mark47, mark101, template309, [
       (EN.Certificate.SharedKeys.v22737, maskMove254), (EN.Certificate.SharedKeys.v23265,
       maskMove899)]⟩,
     ⟨(blockIndex 47), (blockIndex 102), mark47, mark102, template309, [
       (EN.Certificate.SharedKeys.v22742, maskMove254), (EN.Certificate.SharedKeys.v23271,
       maskMove898)]⟩,
     ⟨(blockIndex 47), (blockIndex 103), mark47, mark103, template309, [
       (EN.Certificate.SharedKeys.v22746, maskMove254), (EN.Certificate.SharedKeys.v23274,
       maskMove899)]⟩,
     ⟨(blockIndex 47), (blockIndex 104), mark47, mark104, template310, [
       (EN.Certificate.SharedKeys.v22771, maskMove256), (EN.Certificate.SharedKeys.v23295,
       maskMove903)]⟩,
     ⟨(blockIndex 47), (blockIndex 105), mark47, mark105, template310, [
       (EN.Certificate.SharedKeys.v22779, maskMove256), (EN.Certificate.SharedKeys.v23302,
       maskMove903)]⟩,
     ⟨(blockIndex 47), (blockIndex 106), mark47, mark106, template310, [
       (EN.Certificate.SharedKeys.v22786, maskMove256), (EN.Certificate.SharedKeys.v23308,
       maskMove903)]⟩,
     ⟨(blockIndex 47), (blockIndex 107), mark47, mark107, template310, [
       (EN.Certificate.SharedKeys.v22762, maskMove256), (EN.Certificate.SharedKeys.v23287,
       maskMove903)]⟩,
     ⟨(blockIndex 47), (blockIndex 108), mark47, mark108, template310, [
       (EN.Certificate.SharedKeys.v22804, maskMove256), (EN.Certificate.SharedKeys.v23325,
       maskMove902)]⟩,
     ⟨(blockIndex 47), (blockIndex 109), mark47, mark109, template310, [
       (EN.Certificate.SharedKeys.v22792, maskMove256), (EN.Certificate.SharedKeys.v23313,
       maskMove903)]⟩,
     ⟨(blockIndex 47), (blockIndex 110), mark47, mark110, template310, [
       (EN.Certificate.SharedKeys.v22797, maskMove256), (EN.Certificate.SharedKeys.v23319,
       maskMove902)]⟩,
     ⟨(blockIndex 47), (blockIndex 111), mark47, mark111, template310, [
       (EN.Certificate.SharedKeys.v22801, maskMove256), (EN.Certificate.SharedKeys.v23322,
       maskMove903)]⟩,
     ⟨(blockIndex 47), (blockIndex 168), mark47, mark168, template311, [
       (EN.Certificate.SharedKeys.v23485, maskMove482), (EN.Certificate.SharedKeys.v23652,
       maskMove1125)]⟩,
     ⟨(blockIndex 47), (blockIndex 169), mark47, mark169, template311, [
       (EN.Certificate.SharedKeys.v23491, maskMove482), (EN.Certificate.SharedKeys.v23659,
       maskMove1125)]⟩,
     ⟨(blockIndex 47), (blockIndex 171), mark47, mark171, template311, [
       (EN.Certificate.SharedKeys.v23498, maskMove481), (EN.Certificate.SharedKeys.v23663,
       maskMove1126)]⟩,
     ⟨(blockIndex 47), (blockIndex 172), mark47, mark172, template311, [
       (EN.Certificate.SharedKeys.v23495, maskMove482), (EN.Certificate.SharedKeys.v23659,
       maskMove1126)]⟩,
     ⟨(blockIndex 47), (blockIndex 174), mark47, mark174, template312, [
       (EN.Certificate.SharedKeys.v23510, maskMove486), (EN.Certificate.SharedKeys.v23675,
       maskMove1128)]⟩,
     ⟨(blockIndex 47), (blockIndex 175), mark47, mark175, template312, [
       (EN.Certificate.SharedKeys.v23516, maskMove486), (EN.Certificate.SharedKeys.v23682,
       maskMove1128)]⟩,
     ⟨(blockIndex 47), (blockIndex 177), mark47, mark177, template312, [
       (EN.Certificate.SharedKeys.v23505, maskMove486), (EN.Certificate.SharedKeys.v23669,
       maskMove1128)]⟩,
     ⟨(blockIndex 47), (blockIndex 178), mark47, mark178, template312, [
       (EN.Certificate.SharedKeys.v23523, maskMove485), (EN.Certificate.SharedKeys.v23686,
       maskMove1129)]⟩,
     ⟨(blockIndex 47), (blockIndex 179), mark47, mark179, template312, [
       (EN.Certificate.SharedKeys.v23520, maskMove486), (EN.Certificate.SharedKeys.v23682,
       maskMove1129)]⟩,
     ⟨(blockIndex 47), (blockIndex 181), mark47, mark181, template313, [
       (EN.Certificate.SharedKeys.v23615, maskMove496), (EN.Certificate.SharedKeys.v23714,
       maskMove1143)]⟩,
     ⟨(blockIndex 47), (blockIndex 182), mark47, mark182, template313, [
       (EN.Certificate.SharedKeys.v23621, maskMove496), (EN.Certificate.SharedKeys.v23719,
       maskMove1143)]⟩,
     ⟨(blockIndex 47), (blockIndex 184), mark47, mark184, template313, [
       (EN.Certificate.SharedKeys.v23624, maskMove495), (EN.Certificate.SharedKeys.v23723,
       maskMove1143)]⟩,
     ⟨(blockIndex 47), (blockIndex 185), mark47, mark185, template313, [
       (EN.Certificate.SharedKeys.v23615, maskMove498), (EN.Certificate.SharedKeys.v23694,
       maskMove1143)]⟩,
     ⟨(blockIndex 47), (blockIndex 186), mark47, mark186, template313, [
       (EN.Certificate.SharedKeys.v23621, maskMove498), (EN.Certificate.SharedKeys.v23709,
       maskMove1143)]⟩,
     ⟨(blockIndex 47), (blockIndex 188), mark47, mark188, template314, [
       (EN.Certificate.SharedKeys.v23636, maskMove501), (EN.Certificate.SharedKeys.v23762,
       maskMove1149)]⟩,
     ⟨(blockIndex 47), (blockIndex 189), mark47, mark189, template314, [
       (EN.Certificate.SharedKeys.v23642, maskMove501), (EN.Certificate.SharedKeys.v23767,
       maskMove1149)]⟩,
     ⟨(blockIndex 47), (blockIndex 191), mark47, mark191, template314, [
       (EN.Certificate.SharedKeys.v23630, maskMove501), (EN.Certificate.SharedKeys.v23734,
       maskMove1149)]⟩,
     ⟨(blockIndex 47), (blockIndex 192), mark47, mark192, template314, [
       (EN.Certificate.SharedKeys.v23645, maskMove500), (EN.Certificate.SharedKeys.v23771,
       maskMove1149)]⟩,
     ⟨(blockIndex 47), (blockIndex 193), mark47, mark193, template314, [
       (EN.Certificate.SharedKeys.v23636, maskMove503), (EN.Certificate.SharedKeys.v23742,
       maskMove1149)]⟩,
     ⟨(blockIndex 47), (blockIndex 194), mark47, mark194, template314, [
       (EN.Certificate.SharedKeys.v23642, maskMove503), (EN.Certificate.SharedKeys.v23757,
       maskMove1149)]⟩] (by checked_rfl)

end Representatives5536

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives5568


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 47), (blockIndex 196), mark47, mark196, template315, [
      (EN.Certificate.SharedKeys.v23654, maskMove531), (EN.Certificate.SharedKeys.v23793,
      maskMove1207)]⟩,
     ⟨(blockIndex 47), (blockIndex 197), mark47, mark197, template315, [
       (EN.Certificate.SharedKeys.v23661, maskMove531), (EN.Certificate.SharedKeys.v23797,
       maskMove1207)]⟩,
     ⟨(blockIndex 47), (blockIndex 199), mark47, mark199, template315, [
       (EN.Certificate.SharedKeys.v23663, maskMove532), (EN.Certificate.SharedKeys.v23800,
       maskMove1205)]⟩,
     ⟨(blockIndex 47), (blockIndex 200), mark47, mark200, template315, [
       (EN.Certificate.SharedKeys.v23653, maskMove532), (EN.Certificate.SharedKeys.v23782,
       maskMove1205)]⟩,
     ⟨(blockIndex 47), (blockIndex 201), mark47, mark201, template315, [
       (EN.Certificate.SharedKeys.v23660, maskMove532), (EN.Certificate.SharedKeys.v23789,
       maskMove1207)]⟩,
     ⟨(blockIndex 47), (blockIndex 203), mark47, mark203, template316, [
       (EN.Certificate.SharedKeys.v23677, maskMove535), (EN.Certificate.SharedKeys.v23827,
       maskMove1212)]⟩,
     ⟨(blockIndex 47), (blockIndex 204), mark47, mark204, template316, [
       (EN.Certificate.SharedKeys.v23684, maskMove535), (EN.Certificate.SharedKeys.v23831,
       maskMove1212)]⟩,
     ⟨(blockIndex 47), (blockIndex 206), mark47, mark206, template316, [
       (EN.Certificate.SharedKeys.v23670, maskMove536), (EN.Certificate.SharedKeys.v23808,
       maskMove1212)]⟩,
     ⟨(blockIndex 47), (blockIndex 207), mark47, mark207, template316, [
       (EN.Certificate.SharedKeys.v23686, maskMove536), (EN.Certificate.SharedKeys.v23834,
       maskMove1210)]⟩,
     ⟨(blockIndex 47), (blockIndex 208), mark47, mark208, template316, [
       (EN.Certificate.SharedKeys.v23676, maskMove536), (EN.Certificate.SharedKeys.v23816,
       maskMove1210)]⟩,
     ⟨(blockIndex 47), (blockIndex 209), mark47, mark209, template316, [
       (EN.Certificate.SharedKeys.v23683, maskMove536), (EN.Certificate.SharedKeys.v23823,
       maskMove1212)]⟩,
     ⟨(blockIndex 47), (blockIndex 211), mark47, mark211, template317, [
       (EN.Certificate.SharedKeys.v23715, maskMove545), (EN.Certificate.SharedKeys.v23861,
       maskMove1227)]⟩,
     ⟨(blockIndex 47), (blockIndex 212), mark47, mark212, template317, [
       (EN.Certificate.SharedKeys.v23720, maskMove545), (EN.Certificate.SharedKeys.v23865,
       maskMove1227)]⟩,
     ⟨(blockIndex 47), (blockIndex 214), mark47, mark214, template317, [
       (EN.Certificate.SharedKeys.v23723, maskMove545), (EN.Certificate.SharedKeys.v23868,
       maskMove1225)]⟩,
     ⟨(blockIndex 47), (blockIndex 215), mark47, mark215, template317, [
       (EN.Certificate.SharedKeys.v23695, maskMove545), (EN.Certificate.SharedKeys.v23842,
       maskMove1227)]⟩,
     ⟨(blockIndex 47), (blockIndex 216), mark47, mark216, template317, [
       (EN.Certificate.SharedKeys.v23702, maskMove545), (EN.Certificate.SharedKeys.v23850,
       maskMove1225)]⟩,
     ⟨(blockIndex 47), (blockIndex 217), mark47, mark217, template317, [
       (EN.Certificate.SharedKeys.v23710, maskMove545), (EN.Certificate.SharedKeys.v23857,
       maskMove1227)]⟩,
     ⟨(blockIndex 47), (blockIndex 219), mark47, mark219, template318, [
       (EN.Certificate.SharedKeys.v23763, maskMove549), (EN.Certificate.SharedKeys.v23903,
       maskMove1233)]⟩,
     ⟨(blockIndex 47), (blockIndex 220), mark47, mark220, template318, [
       (EN.Certificate.SharedKeys.v23768, maskMove549), (EN.Certificate.SharedKeys.v23907,
       maskMove1233)]⟩,
     ⟨(blockIndex 47), (blockIndex 222), mark47, mark222, template318, [
       (EN.Certificate.SharedKeys.v23735, maskMove549), (EN.Certificate.SharedKeys.v23877,
       maskMove1233)]⟩,
     ⟨(blockIndex 47), (blockIndex 223), mark47, mark223, template318, [
       (EN.Certificate.SharedKeys.v23771, maskMove549), (EN.Certificate.SharedKeys.v23910,
       maskMove1231)]⟩,
     ⟨(blockIndex 47), (blockIndex 224), mark47, mark224, template318, [
       (EN.Certificate.SharedKeys.v23743, maskMove549), (EN.Certificate.SharedKeys.v23884,
       maskMove1233)]⟩,
     ⟨(blockIndex 47), (blockIndex 225), mark47, mark225, template318, [
       (EN.Certificate.SharedKeys.v23750, maskMove549), (EN.Certificate.SharedKeys.v23892,
       maskMove1231)]⟩,
     ⟨(blockIndex 47), (blockIndex 226), mark47, mark226, template318, [
       (EN.Certificate.SharedKeys.v23758, maskMove549), (EN.Certificate.SharedKeys.v23899,
       maskMove1233)]⟩,
     ⟨(blockIndex 48), (blockIndex 48), mark48, mark48, template300, [
       (EN.Certificate.SharedKeys.v17750, maskMove149), (EN.Certificate.SharedKeys.v21571,
       maskMove805)]⟩,
     ⟨(blockIndex 48), (blockIndex 49), mark48, mark49, template301, [
       (EN.Certificate.SharedKeys.v17793, maskMove151), (EN.Certificate.SharedKeys.v21578,
       maskMove810)]⟩,
     ⟨(blockIndex 48), (blockIndex 50), mark48, mark50, template301, [
       (EN.Certificate.SharedKeys.v17807, maskMove151), (EN.Certificate.SharedKeys.v21583,
       maskMove810)]⟩,
     ⟨(blockIndex 48), (blockIndex 52), mark48, mark52, template301, [
       (EN.Certificate.SharedKeys.v17800, maskMove151), (EN.Certificate.SharedKeys.v21578,
       maskMove812)]⟩,
     ⟨(blockIndex 48), (blockIndex 53), mark48, mark53, template301, [
       (EN.Certificate.SharedKeys.v17812, maskMove151), (EN.Certificate.SharedKeys.v21591,
       maskMove810)]⟩,
     ⟨(blockIndex 48), (blockIndex 54), mark48, mark54, template301, [
       (EN.Certificate.SharedKeys.v17816, maskMove151), (EN.Certificate.SharedKeys.v21586,
       maskMove810)]⟩,
     ⟨(blockIndex 48), (blockIndex 55), mark48, mark55, template301, [
       (EN.Certificate.SharedKeys.v17821, maskMove151), (EN.Certificate.SharedKeys.v21591,
       maskMove812)]⟩,
     ⟨(blockIndex 48), (blockIndex 56), mark48, mark56, template302, [
       (EN.Certificate.SharedKeys.v04510, maskMove25)]⟩] (by checked_rfl)

end Representatives5568

namespace Representatives5600


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 48), (blockIndex 57), mark48, mark57, template303, [
      (EN.Certificate.SharedKeys.v21631, maskMove191), (EN.Certificate.SharedKeys.v22151,
      maskMove844)]⟩,
     ⟨(blockIndex 48), (blockIndex 58), mark48, mark58, template302, [
       (EN.Certificate.SharedKeys.v04534, maskMove24)]⟩,
     ⟨(blockIndex 48), (blockIndex 59), mark48, mark59, template303, [
       (EN.Certificate.SharedKeys.v21626, maskMove191), (EN.Certificate.SharedKeys.v22158,
       maskMove844)]⟩,
     ⟨(blockIndex 48), (blockIndex 60), mark48, mark60, template302, [
       (EN.Certificate.SharedKeys.v04533, maskMove25)]⟩,
     ⟨(blockIndex 48), (blockIndex 61), mark48, mark61, template303, [
       (EN.Certificate.SharedKeys.v21635, maskMove191), (EN.Certificate.SharedKeys.v22164,
       maskMove844)]⟩,
     ⟨(blockIndex 48), (blockIndex 62), mark48, mark62, template302, [
       (EN.Certificate.SharedKeys.v04550, maskMove25)]⟩,
     ⟨(blockIndex 48), (blockIndex 63), mark48, mark63, template303, [
       (EN.Certificate.SharedKeys.v21641, maskMove191), (EN.Certificate.SharedKeys.v22179,
       maskMove844)]⟩,
     ⟨(blockIndex 48), (blockIndex 64), mark48, mark64, template303, [
       (EN.Certificate.SharedKeys.v21638, maskMove191), (EN.Certificate.SharedKeys.v22173,
       maskMove844)]⟩,
     ⟨(blockIndex 48), (blockIndex 65), mark48, mark65, template304, [
       (EN.Certificate.SharedKeys.v21696, maskMove195), (EN.Certificate.SharedKeys.v22196,
       maskMove846)]⟩,
     ⟨(blockIndex 48), (blockIndex 66), mark48, mark66, template304, [
       (EN.Certificate.SharedKeys.v21691, maskMove195), (EN.Certificate.SharedKeys.v22203,
       maskMove846)]⟩,
     ⟨(blockIndex 48), (blockIndex 67), mark48, mark67, template304, [
       (EN.Certificate.SharedKeys.v21700, maskMove195), (EN.Certificate.SharedKeys.v22209,
       maskMove846)]⟩,
     ⟨(blockIndex 48), (blockIndex 68), mark48, mark68, template304, [
       (EN.Certificate.SharedKeys.v21691, maskMove196), (EN.Certificate.SharedKeys.v22188,
       maskMove846)]⟩,
     ⟨(blockIndex 48), (blockIndex 69), mark48, mark69, template304, [
       (EN.Certificate.SharedKeys.v21706, maskMove195), (EN.Certificate.SharedKeys.v22224,
       maskMove846)]⟩,
     ⟨(blockIndex 48), (blockIndex 70), mark48, mark70, template304, [
       (EN.Certificate.SharedKeys.v21703, maskMove195), (EN.Certificate.SharedKeys.v22218,
       maskMove846)]⟩,
     ⟨(blockIndex 48), (blockIndex 71), mark48, mark71, template305, [
       (EN.Certificate.SharedKeys.v22085, maskMove208), (EN.Certificate.SharedKeys.v22717,
       maskMove854)]⟩,
     ⟨(blockIndex 48), (blockIndex 72), mark48, mark72, template305, [
       (EN.Certificate.SharedKeys.v22091, maskMove208), (EN.Certificate.SharedKeys.v22725,
       maskMove854)]⟩,
     ⟨(blockIndex 48), (blockIndex 73), mark48, mark73, template305, [
       (EN.Certificate.SharedKeys.v22096, maskMove208), (EN.Certificate.SharedKeys.v22732,
       maskMove854)]⟩,
     ⟨(blockIndex 48), (blockIndex 74), mark48, mark74, template305, [
       (EN.Certificate.SharedKeys.v22106, maskMove208), (EN.Certificate.SharedKeys.v22752,
       maskMove854)]⟩,
     ⟨(blockIndex 48), (blockIndex 75), mark48, mark75, template305, [
       (EN.Certificate.SharedKeys.v22100, maskMove208), (EN.Certificate.SharedKeys.v22738,
       maskMove854)]⟩,
     ⟨(blockIndex 48), (blockIndex 76), mark48, mark76, template305, [
       (EN.Certificate.SharedKeys.v22103, maskMove208), (EN.Certificate.SharedKeys.v22747,
       maskMove854)]⟩,
     ⟨(blockIndex 48), (blockIndex 77), mark48, mark77, template306, [
       (EN.Certificate.SharedKeys.v22122, maskMove211), (EN.Certificate.SharedKeys.v22772,
       maskMove857)]⟩,
     ⟨(blockIndex 48), (blockIndex 78), mark48, mark78, template306, [
       (EN.Certificate.SharedKeys.v22128, maskMove211), (EN.Certificate.SharedKeys.v22780,
       maskMove857)]⟩,
     ⟨(blockIndex 48), (blockIndex 79), mark48, mark79, template306, [
       (EN.Certificate.SharedKeys.v22133, maskMove211), (EN.Certificate.SharedKeys.v22787,
       maskMove857)]⟩,
     ⟨(blockIndex 48), (blockIndex 80), mark48, mark80, template306, [
       (EN.Certificate.SharedKeys.v22115, maskMove211), (EN.Certificate.SharedKeys.v22763,
       maskMove857)]⟩,
     ⟨(blockIndex 48), (blockIndex 81), mark48, mark81, template306, [
       (EN.Certificate.SharedKeys.v22143, maskMove211), (EN.Certificate.SharedKeys.v22807,
       maskMove857)]⟩,
     ⟨(blockIndex 48), (blockIndex 82), mark48, mark82, template306, [
       (EN.Certificate.SharedKeys.v22137, maskMove211), (EN.Certificate.SharedKeys.v22793,
       maskMove857)]⟩,
     ⟨(blockIndex 48), (blockIndex 83), mark48, mark83, template306, [
       (EN.Certificate.SharedKeys.v22140, maskMove211), (EN.Certificate.SharedKeys.v22802,
       maskMove857)]⟩,
     ⟨(blockIndex 48), (blockIndex 84), mark48, mark84, template307, [
       (EN.Certificate.SharedKeys.v22151, maskMove243), (EN.Certificate.SharedKeys.v22890,
       maskMove886)]⟩,
     ⟨(blockIndex 48), (blockIndex 85), mark48, mark85, template307, [
       (EN.Certificate.SharedKeys.v22158, maskMove243), (EN.Certificate.SharedKeys.v22896,
       maskMove886)]⟩,
     ⟨(blockIndex 48), (blockIndex 86), mark48, mark86, template307, [
       (EN.Certificate.SharedKeys.v22164, maskMove243), (EN.Certificate.SharedKeys.v22901,
       maskMove886)]⟩,
     ⟨(blockIndex 48), (blockIndex 87), mark48, mark87, template307, [
       (EN.Certificate.SharedKeys.v22176, maskMove243), (EN.Certificate.SharedKeys.v22913,
       maskMove886)]⟩,
     ⟨(blockIndex 48), (blockIndex 88), mark48, mark88, template307, [
       (EN.Certificate.SharedKeys.v22169, maskMove243), (EN.Certificate.SharedKeys.v22906,
       maskMove886)]⟩] (by checked_rfl)

end Representatives5600

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives5632


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 48), (blockIndex 89), mark48, mark89, template307, [
      (EN.Certificate.SharedKeys.v22173, maskMove243), (EN.Certificate.SharedKeys.v22910,
      maskMove886)]⟩,
     ⟨(blockIndex 48), (blockIndex 90), mark48, mark90, template308, [
       (EN.Certificate.SharedKeys.v22196, maskMove246), (EN.Certificate.SharedKeys.v22929,
       maskMove889)]⟩,
     ⟨(blockIndex 48), (blockIndex 91), mark48, mark91, template308, [
       (EN.Certificate.SharedKeys.v22203, maskMove246), (EN.Certificate.SharedKeys.v22935,
       maskMove889)]⟩,
     ⟨(blockIndex 48), (blockIndex 92), mark48, mark92, template308, [
       (EN.Certificate.SharedKeys.v22209, maskMove246), (EN.Certificate.SharedKeys.v22940,
       maskMove889)]⟩,
     ⟨(blockIndex 48), (blockIndex 93), mark48, mark93, template308, [
       (EN.Certificate.SharedKeys.v22188, maskMove246), (EN.Certificate.SharedKeys.v22922,
       maskMove889)]⟩,
     ⟨(blockIndex 48), (blockIndex 94), mark48, mark94, template308, [
       (EN.Certificate.SharedKeys.v22221, maskMove246), (EN.Certificate.SharedKeys.v22952,
       maskMove889)]⟩,
     ⟨(blockIndex 48), (blockIndex 95), mark48, mark95, template308, [
       (EN.Certificate.SharedKeys.v22214, maskMove246), (EN.Certificate.SharedKeys.v22945,
       maskMove889)]⟩,
     ⟨(blockIndex 48), (blockIndex 96), mark48, mark96, template308, [
       (EN.Certificate.SharedKeys.v22218, maskMove246), (EN.Certificate.SharedKeys.v22949,
       maskMove889)]⟩,
     ⟨(blockIndex 48), (blockIndex 97), mark48, mark97, template309, [
       (EN.Certificate.SharedKeys.v22717, maskMove254), (EN.Certificate.SharedKeys.v23248,
       maskMove898)]⟩,
     ⟨(blockIndex 48), (blockIndex 98), mark48, mark98, template309, [
       (EN.Certificate.SharedKeys.v22725, maskMove254), (EN.Certificate.SharedKeys.v23255,
       maskMove898)]⟩,
     ⟨(blockIndex 48), (blockIndex 99), mark48, mark99, template309, [
       (EN.Certificate.SharedKeys.v22732, maskMove254), (EN.Certificate.SharedKeys.v23261,
       maskMove898)]⟩,
     ⟨(blockIndex 48), (blockIndex 100), mark48, mark100, template309, [
       (EN.Certificate.SharedKeys.v22750, maskMove254), (EN.Certificate.SharedKeys.v23278,
       maskMove898)]⟩,
     ⟨(blockIndex 48), (blockIndex 101), mark48, mark101, template309, [
       (EN.Certificate.SharedKeys.v22738, maskMove254), (EN.Certificate.SharedKeys.v23266,
       maskMove898)]⟩,
     ⟨(blockIndex 48), (blockIndex 102), mark48, mark102, template309, [
       (EN.Certificate.SharedKeys.v22743, maskMove254), (EN.Certificate.SharedKeys.v23272,
       maskMove898)]⟩,
     ⟨(blockIndex 48), (blockIndex 103), mark48, mark103, template309, [
       (EN.Certificate.SharedKeys.v22747, maskMove254), (EN.Certificate.SharedKeys.v23275,
       maskMove898)]⟩,
     ⟨(blockIndex 48), (blockIndex 104), mark48, mark104, template310, [
       (EN.Certificate.SharedKeys.v22772, maskMove256), (EN.Certificate.SharedKeys.v23296,
       maskMove902)]⟩,
     ⟨(blockIndex 48), (blockIndex 105), mark48, mark105, template310, [
       (EN.Certificate.SharedKeys.v22780, maskMove256), (EN.Certificate.SharedKeys.v23303,
       maskMove902)]⟩,
     ⟨(blockIndex 48), (blockIndex 106), mark48, mark106, template310, [
       (EN.Certificate.SharedKeys.v22787, maskMove256), (EN.Certificate.SharedKeys.v23309,
       maskMove902)]⟩,
     ⟨(blockIndex 48), (blockIndex 107), mark48, mark107, template310, [
       (EN.Certificate.SharedKeys.v22763, maskMove256), (EN.Certificate.SharedKeys.v23288,
       maskMove902)]⟩,
     ⟨(blockIndex 48), (blockIndex 108), mark48, mark108, template310, [
       (EN.Certificate.SharedKeys.v22805, maskMove256), (EN.Certificate.SharedKeys.v23326,
       maskMove902)]⟩,
     ⟨(blockIndex 48), (blockIndex 109), mark48, mark109, template310, [
       (EN.Certificate.SharedKeys.v22793, maskMove256), (EN.Certificate.SharedKeys.v23314,
       maskMove902)]⟩,
     ⟨(blockIndex 48), (blockIndex 110), mark48, mark110, template310, [
       (EN.Certificate.SharedKeys.v22798, maskMove256), (EN.Certificate.SharedKeys.v23320,
       maskMove902)]⟩,
     ⟨(blockIndex 48), (blockIndex 111), mark48, mark111, template310, [
       (EN.Certificate.SharedKeys.v22802, maskMove256), (EN.Certificate.SharedKeys.v23323,
       maskMove902)]⟩,
     ⟨(blockIndex 48), (blockIndex 168), mark48, mark168, template311, [
       (EN.Certificate.SharedKeys.v23486, maskMove481), (EN.Certificate.SharedKeys.v23653,
       maskMove1125)]⟩,
     ⟨(blockIndex 48), (blockIndex 169), mark48, mark169, template311, [
       (EN.Certificate.SharedKeys.v23492, maskMove481), (EN.Certificate.SharedKeys.v23660,
       maskMove1125)]⟩,
     ⟨(blockIndex 48), (blockIndex 171), mark48, mark171, template311, [
       (EN.Certificate.SharedKeys.v23499, maskMove481), (EN.Certificate.SharedKeys.v23665,
       maskMove1125)]⟩,
     ⟨(blockIndex 48), (blockIndex 172), mark48, mark172, template311, [
       (EN.Certificate.SharedKeys.v23496, maskMove481), (EN.Certificate.SharedKeys.v23661,
       maskMove1126)]⟩,
     ⟨(blockIndex 48), (blockIndex 174), mark48, mark174, template312, [
       (EN.Certificate.SharedKeys.v23511, maskMove485), (EN.Certificate.SharedKeys.v23676,
       maskMove1128)]⟩,
     ⟨(blockIndex 48), (blockIndex 175), mark48, mark175, template312, [
       (EN.Certificate.SharedKeys.v23517, maskMove485), (EN.Certificate.SharedKeys.v23683,
       maskMove1128)]⟩,
     ⟨(blockIndex 48), (blockIndex 177), mark48, mark177, template312, [
       (EN.Certificate.SharedKeys.v23506, maskMove485), (EN.Certificate.SharedKeys.v23670,
       maskMove1128)]⟩,
     ⟨(blockIndex 48), (blockIndex 178), mark48, mark178, template312, [
       (EN.Certificate.SharedKeys.v23524, maskMove485), (EN.Certificate.SharedKeys.v23688,
       maskMove1128)]⟩,
     ⟨(blockIndex 48), (blockIndex 179), mark48, mark179, template312, [
       (EN.Certificate.SharedKeys.v23521, maskMove485), (EN.Certificate.SharedKeys.v23684,
       maskMove1129)]⟩] (by checked_rfl)

end Representatives5632

namespace Representatives5664


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 48), (blockIndex 181), mark48, mark181, template313, [
      (EN.Certificate.SharedKeys.v23616, maskMove495), (EN.Certificate.SharedKeys.v23716,
      maskMove1143)]⟩,
     ⟨(blockIndex 48), (blockIndex 182), mark48, mark182, template313, [
       (EN.Certificate.SharedKeys.v23622, maskMove495), (EN.Certificate.SharedKeys.v23721,
       maskMove1143)]⟩,
     ⟨(blockIndex 48), (blockIndex 184), mark48, mark184, template313, [
       (EN.Certificate.SharedKeys.v23625, maskMove495), (EN.Certificate.SharedKeys.v23726,
       maskMove1143)]⟩,
     ⟨(blockIndex 48), (blockIndex 185), mark48, mark185, template313, [
       (EN.Certificate.SharedKeys.v23616, maskMove497), (EN.Certificate.SharedKeys.v23696,
       maskMove1143)]⟩,
     ⟨(blockIndex 48), (blockIndex 186), mark48, mark186, template313, [
       (EN.Certificate.SharedKeys.v23622, maskMove497), (EN.Certificate.SharedKeys.v23711,
       maskMove1143)]⟩,
     ⟨(blockIndex 48), (blockIndex 188), mark48, mark188, template314, [
       (EN.Certificate.SharedKeys.v23637, maskMove500), (EN.Certificate.SharedKeys.v23764,
       maskMove1149)]⟩,
     ⟨(blockIndex 48), (blockIndex 189), mark48, mark189, template314, [
       (EN.Certificate.SharedKeys.v23643, maskMove500), (EN.Certificate.SharedKeys.v23769,
       maskMove1149)]⟩,
     ⟨(blockIndex 48), (blockIndex 191), mark48, mark191, template314, [
       (EN.Certificate.SharedKeys.v23631, maskMove500), (EN.Certificate.SharedKeys.v23736,
       maskMove1149)]⟩,
     ⟨(blockIndex 48), (blockIndex 192), mark48, mark192, template314, [
       (EN.Certificate.SharedKeys.v23646, maskMove500), (EN.Certificate.SharedKeys.v23774,
       maskMove1149)]⟩,
     ⟨(blockIndex 48), (blockIndex 193), mark48, mark193, template314, [
       (EN.Certificate.SharedKeys.v23637, maskMove502), (EN.Certificate.SharedKeys.v23744,
       maskMove1149)]⟩,
     ⟨(blockIndex 48), (blockIndex 194), mark48, mark194, template314, [
       (EN.Certificate.SharedKeys.v23643, maskMove502), (EN.Certificate.SharedKeys.v23759,
       maskMove1149)]⟩,
     ⟨(blockIndex 48), (blockIndex 196), mark48, mark196, template315, [
       (EN.Certificate.SharedKeys.v23653, maskMove531), (EN.Certificate.SharedKeys.v23794,
       maskMove1205)]⟩,
     ⟨(blockIndex 48), (blockIndex 197), mark48, mark197, template315, [
       (EN.Certificate.SharedKeys.v23660, maskMove531), (EN.Certificate.SharedKeys.v23798,
       maskMove1205)]⟩,
     ⟨(blockIndex 48), (blockIndex 199), mark48, mark199, template315, [
       (EN.Certificate.SharedKeys.v23663, maskMove531), (EN.Certificate.SharedKeys.v23801,
       maskMove1205)]⟩,
     ⟨(blockIndex 48), (blockIndex 200), mark48, mark200, template315, [
       (EN.Certificate.SharedKeys.v23654, maskMove532), (EN.Certificate.SharedKeys.v23783,
       maskMove1205)]⟩,
     ⟨(blockIndex 48), (blockIndex 201), mark48, mark201, template315, [
       (EN.Certificate.SharedKeys.v23661, maskMove532), (EN.Certificate.SharedKeys.v23790,
       maskMove1205)]⟩,
     ⟨(blockIndex 48), (blockIndex 203), mark48, mark203, template316, [
       (EN.Certificate.SharedKeys.v23676, maskMove535), (EN.Certificate.SharedKeys.v23828,
       maskMove1210)]⟩,
     ⟨(blockIndex 48), (blockIndex 204), mark48, mark204, template316, [
       (EN.Certificate.SharedKeys.v23683, maskMove535), (EN.Certificate.SharedKeys.v23832,
       maskMove1210)]⟩,
     ⟨(blockIndex 48), (blockIndex 206), mark48, mark206, template316, [
       (EN.Certificate.SharedKeys.v23670, maskMove535), (EN.Certificate.SharedKeys.v23809,
       maskMove1210)]⟩,
     ⟨(blockIndex 48), (blockIndex 207), mark48, mark207, template316, [
       (EN.Certificate.SharedKeys.v23686, maskMove535), (EN.Certificate.SharedKeys.v23835,
       maskMove1210)]⟩,
     ⟨(blockIndex 48), (blockIndex 208), mark48, mark208, template316, [
       (EN.Certificate.SharedKeys.v23677, maskMove536), (EN.Certificate.SharedKeys.v23817,
       maskMove1210)]⟩,
     ⟨(blockIndex 48), (blockIndex 209), mark48, mark209, template316, [
       (EN.Certificate.SharedKeys.v23684, maskMove536), (EN.Certificate.SharedKeys.v23824,
       maskMove1210)]⟩,
     ⟨(blockIndex 48), (blockIndex 211), mark48, mark211, template317, [
       (EN.Certificate.SharedKeys.v23716, maskMove545), (EN.Certificate.SharedKeys.v23862,
       maskMove1225)]⟩,
     ⟨(blockIndex 48), (blockIndex 212), mark48, mark212, template317, [
       (EN.Certificate.SharedKeys.v23721, maskMove545), (EN.Certificate.SharedKeys.v23866,
       maskMove1225)]⟩,
     ⟨(blockIndex 48), (blockIndex 214), mark48, mark214, template317, [
       (EN.Certificate.SharedKeys.v23724, maskMove545), (EN.Certificate.SharedKeys.v23869,
       maskMove1225)]⟩,
     ⟨(blockIndex 48), (blockIndex 215), mark48, mark215, template317, [
       (EN.Certificate.SharedKeys.v23696, maskMove545), (EN.Certificate.SharedKeys.v23843,
       maskMove1225)]⟩,
     ⟨(blockIndex 48), (blockIndex 216), mark48, mark216, template317, [
       (EN.Certificate.SharedKeys.v23703, maskMove545), (EN.Certificate.SharedKeys.v23851,
       maskMove1225)]⟩,
     ⟨(blockIndex 48), (blockIndex 217), mark48, mark217, template317, [
       (EN.Certificate.SharedKeys.v23711, maskMove545), (EN.Certificate.SharedKeys.v23858,
       maskMove1225)]⟩,
     ⟨(blockIndex 48), (blockIndex 219), mark48, mark219, template318, [
       (EN.Certificate.SharedKeys.v23764, maskMove549), (EN.Certificate.SharedKeys.v23904,
       maskMove1231)]⟩,
     ⟨(blockIndex 48), (blockIndex 220), mark48, mark220, template318, [
       (EN.Certificate.SharedKeys.v23769, maskMove549), (EN.Certificate.SharedKeys.v23908,
       maskMove1231)]⟩,
     ⟨(blockIndex 48), (blockIndex 222), mark48, mark222, template318, [
       (EN.Certificate.SharedKeys.v23736, maskMove549), (EN.Certificate.SharedKeys.v23878,
       maskMove1231)]⟩,
     ⟨(blockIndex 48), (blockIndex 223), mark48, mark223, template318, [
       (EN.Certificate.SharedKeys.v23772, maskMove549), (EN.Certificate.SharedKeys.v23911,
       maskMove1231)]⟩] (by checked_rfl)

end Representatives5664

end EN.Certificate.ReplayFlagActions.Block313
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives5696


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 48), (blockIndex 224), mark48, mark224, template318, [
      (EN.Certificate.SharedKeys.v23744, maskMove549), (EN.Certificate.SharedKeys.v23885,
      maskMove1231)]⟩,
     ⟨(blockIndex 48), (blockIndex 225), mark48, mark225, template318, [
       (EN.Certificate.SharedKeys.v23751, maskMove549), (EN.Certificate.SharedKeys.v23893,
       maskMove1231)]⟩,
     ⟨(blockIndex 48), (blockIndex 226), mark48, mark226, template318, [
       (EN.Certificate.SharedKeys.v23759, maskMove549), (EN.Certificate.SharedKeys.v23900,
       maskMove1231)]⟩,
     ⟨(blockIndex 49), (blockIndex 49), mark49, mark49, template328, [
       (EN.Certificate.SharedKeys.v17867, maskMove152), (EN.Certificate.SharedKeys.v21593,
       maskMove814)]⟩,
     ⟨(blockIndex 49), (blockIndex 50), mark49, mark50, template328, [
       (EN.Certificate.SharedKeys.v17869, maskMove152), (EN.Certificate.SharedKeys.v21595,
       maskMove814)]⟩,
     ⟨(blockIndex 49), (blockIndex 52), mark49, mark52, template328, [
       (EN.Certificate.SharedKeys.v17868, maskMove153), (EN.Certificate.SharedKeys.v21594,
       maskMove815)]⟩,
     ⟨(blockIndex 49), (blockIndex 53), mark49, mark53, template328, [
       (EN.Certificate.SharedKeys.v17870, maskMove152), (EN.Certificate.SharedKeys.v21597,
       maskMove814)]⟩,
     ⟨(blockIndex 49), (blockIndex 54), mark49, mark54, template328, [
       (EN.Certificate.SharedKeys.v17871, maskMove153), (EN.Certificate.SharedKeys.v21596,
       maskMove815)]⟩,
     ⟨(blockIndex 49), (blockIndex 55), mark49, mark55, template328, [
       (EN.Certificate.SharedKeys.v17872, maskMove153), (EN.Certificate.SharedKeys.v21599,
       maskMove815)]⟩,
     ⟨(blockIndex 49), (blockIndex 56), mark49, mark56, template329, [
       (EN.Certificate.SharedKeys.v04561, maskMove29)]⟩,
     ⟨(blockIndex 49), (blockIndex 57), mark49, mark57, template330, [
       (EN.Certificate.SharedKeys.v21649, maskMove193), (EN.Certificate.SharedKeys.v22235,
       maskMove845)]⟩,
     ⟨(blockIndex 49), (blockIndex 58), mark49, mark58, template329, [
       (EN.Certificate.SharedKeys.v04573, maskMove28)]⟩,
     ⟨(blockIndex 49), (blockIndex 59), mark49, mark59, template330, [
       (EN.Certificate.SharedKeys.v21644, maskMove193), (EN.Certificate.SharedKeys.v22236,
       maskMove845)]⟩,
     ⟨(blockIndex 49), (blockIndex 60), mark49, mark60, template329, [
       (EN.Certificate.SharedKeys.v04572, maskMove29)]⟩,
     ⟨(blockIndex 49), (blockIndex 61), mark49, mark61, template330, [
       (EN.Certificate.SharedKeys.v21651, maskMove193), (EN.Certificate.SharedKeys.v22237,
       maskMove845)]⟩,
     ⟨(blockIndex 49), (blockIndex 62), mark49, mark62, template329, [
       (EN.Certificate.SharedKeys.v04585, maskMove29)]⟩,
     ⟨(blockIndex 49), (blockIndex 63), mark49, mark63, template330, [
       (EN.Certificate.SharedKeys.v21654, maskMove193), (EN.Certificate.SharedKeys.v22242,
       maskMove845)]⟩,
     ⟨(blockIndex 49), (blockIndex 64), mark49, mark64, template330, [
       (EN.Certificate.SharedKeys.v21652, maskMove193), (EN.Certificate.SharedKeys.v22239,
       maskMove845)]⟩,
     ⟨(blockIndex 49), (blockIndex 65), mark49, mark65, template331, [
       (EN.Certificate.SharedKeys.v21715, maskMove199), (EN.Certificate.SharedKeys.v22290,
       maskMove847)]⟩,
     ⟨(blockIndex 49), (blockIndex 66), mark49, mark66, template331, [
       (EN.Certificate.SharedKeys.v21709, maskMove199), (EN.Certificate.SharedKeys.v22291,
       maskMove847)]⟩,
     ⟨(blockIndex 49), (blockIndex 67), mark49, mark67, template331, [
       (EN.Certificate.SharedKeys.v21717, maskMove199), (EN.Certificate.SharedKeys.v22292,
       maskMove847)]⟩,
     ⟨(blockIndex 49), (blockIndex 68), mark49, mark68, template331, [
       (EN.Certificate.SharedKeys.v21709, maskMove200), (EN.Certificate.SharedKeys.v22273,
       maskMove847)]⟩,
     ⟨(blockIndex 49), (blockIndex 69), mark49, mark69, template331, [
       (EN.Certificate.SharedKeys.v21720, maskMove199), (EN.Certificate.SharedKeys.v22297,
       maskMove847)]⟩,
     ⟨(blockIndex 49), (blockIndex 70), mark49, mark70, template331, [
       (EN.Certificate.SharedKeys.v21718, maskMove199), (EN.Certificate.SharedKeys.v22294,
       maskMove847)]⟩,
     ⟨(blockIndex 49), (blockIndex 71), mark49, mark71, template332, [
       (EN.Certificate.SharedKeys.v22226, maskMove210), (EN.Certificate.SharedKeys.v22809,
       maskMove855)]⟩,
     ⟨(blockIndex 49), (blockIndex 72), mark49, mark72, template332, [
       (EN.Certificate.SharedKeys.v22228, maskMove210), (EN.Certificate.SharedKeys.v22811,
       maskMove855)]⟩,
     ⟨(blockIndex 49), (blockIndex 73), mark49, mark73, template332, [
       (EN.Certificate.SharedKeys.v22229, maskMove210), (EN.Certificate.SharedKeys.v22812,
       maskMove855)]⟩,
     ⟨(blockIndex 49), (blockIndex 74), mark49, mark74, template332, [
       (EN.Certificate.SharedKeys.v22233, maskMove210), (EN.Certificate.SharedKeys.v22817,
       maskMove855)]⟩,
     ⟨(blockIndex 49), (blockIndex 75), mark49, mark75, template332, [
       (EN.Certificate.SharedKeys.v22230, maskMove210), (EN.Certificate.SharedKeys.v22813,
       maskMove855)]⟩,
     ⟨(blockIndex 49), (blockIndex 76), mark49, mark76, template332, [
       (EN.Certificate.SharedKeys.v22231, maskMove210), (EN.Certificate.SharedKeys.v22815,
       maskMove855)]⟩,
     ⟨(blockIndex 49), (blockIndex 77), mark49, mark77, template333, [
       (EN.Certificate.SharedKeys.v22281, maskMove213), (EN.Certificate.SharedKeys.v22851,
       maskMove858)]⟩,
     ⟨(blockIndex 49), (blockIndex 78), mark49, mark78, template333, [
       (EN.Certificate.SharedKeys.v22283, maskMove213), (EN.Certificate.SharedKeys.v22853,
       maskMove858)]⟩] (by checked_rfl)

end Representatives5696

namespace Representatives5728


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 49), (blockIndex 79), mark49, mark79, template333, [
      (EN.Certificate.SharedKeys.v22284, maskMove213), (EN.Certificate.SharedKeys.v22854,
      maskMove858)]⟩,
     ⟨(blockIndex 49), (blockIndex 80), mark49, mark80, template333, [
       (EN.Certificate.SharedKeys.v22272, maskMove213), (EN.Certificate.SharedKeys.v22844,
       maskMove858)]⟩,
     ⟨(blockIndex 49), (blockIndex 81), mark49, mark81, template333, [
       (EN.Certificate.SharedKeys.v22288, maskMove213), (EN.Certificate.SharedKeys.v22859,
       maskMove858)]⟩,
     ⟨(blockIndex 49), (blockIndex 82), mark49, mark82, template333, [
       (EN.Certificate.SharedKeys.v22285, maskMove213), (EN.Certificate.SharedKeys.v22855,
       maskMove858)]⟩,
     ⟨(blockIndex 49), (blockIndex 83), mark49, mark83, template333, [
       (EN.Certificate.SharedKeys.v22286, maskMove213), (EN.Certificate.SharedKeys.v22857,
       maskMove858)]⟩,
     ⟨(blockIndex 49), (blockIndex 84), mark49, mark84, template334, [
       (EN.Certificate.SharedKeys.v22326, maskMove244), (EN.Certificate.SharedKeys.v22965,
       maskMove888)]⟩,
     ⟨(blockIndex 49), (blockIndex 85), mark49, mark85, template334, [
       (EN.Certificate.SharedKeys.v22328, maskMove244), (EN.Certificate.SharedKeys.v22966,
       maskMove888)]⟩,
     ⟨(blockIndex 49), (blockIndex 86), mark49, mark86, template334, [
       (EN.Certificate.SharedKeys.v22329, maskMove244), (EN.Certificate.SharedKeys.v22967,
       maskMove888)]⟩,
     ⟨(blockIndex 49), (blockIndex 87), mark49, mark87, template334, [
       (EN.Certificate.SharedKeys.v22332, maskMove244), (EN.Certificate.SharedKeys.v22973,
       maskMove888)]⟩,
     ⟨(blockIndex 49), (blockIndex 88), mark49, mark88, template334, [
       (EN.Certificate.SharedKeys.v22330, maskMove244), (EN.Certificate.SharedKeys.v22969,
       maskMove888)]⟩,
     ⟨(blockIndex 49), (blockIndex 89), mark49, mark89, template334, [
       (EN.Certificate.SharedKeys.v22331, maskMove244), (EN.Certificate.SharedKeys.v22970,
       maskMove888)]⟩,
     ⟨(blockIndex 49), (blockIndex 90), mark49, mark90, template335, [
       (EN.Certificate.SharedKeys.v22365, maskMove247), (EN.Certificate.SharedKeys.v23031,
       maskMove891)]⟩,
     ⟨(blockIndex 49), (blockIndex 91), mark49, mark91, template335, [
       (EN.Certificate.SharedKeys.v22367, maskMove247), (EN.Certificate.SharedKeys.v23032,
       maskMove891)]⟩,
     ⟨(blockIndex 49), (blockIndex 92), mark49, mark92, template335, [
       (EN.Certificate.SharedKeys.v22368, maskMove247), (EN.Certificate.SharedKeys.v23033,
       maskMove891)]⟩,
     ⟨(blockIndex 49), (blockIndex 93), mark49, mark93, template335, [
       (EN.Certificate.SharedKeys.v22358, maskMove247), (EN.Certificate.SharedKeys.v23012,
       maskMove891)]⟩,
     ⟨(blockIndex 49), (blockIndex 94), mark49, mark94, template335, [
       (EN.Certificate.SharedKeys.v22371, maskMove247), (EN.Certificate.SharedKeys.v23039,
       maskMove891)]⟩,
     ⟨(blockIndex 49), (blockIndex 95), mark49, mark95, template335, [
       (EN.Certificate.SharedKeys.v22369, maskMove247), (EN.Certificate.SharedKeys.v23035,
       maskMove891)]⟩,
     ⟨(blockIndex 49), (blockIndex 96), mark49, mark96, template335, [
       (EN.Certificate.SharedKeys.v22370, maskMove247), (EN.Certificate.SharedKeys.v23036,
       maskMove891)]⟩,
     ⟨(blockIndex 49), (blockIndex 97), mark49, mark97, template336, [
       (EN.Certificate.SharedKeys.v22955, maskMove255), (EN.Certificate.SharedKeys.v23328,
       maskMove900)]⟩,
     ⟨(blockIndex 49), (blockIndex 98), mark49, mark98, template336, [
       (EN.Certificate.SharedKeys.v22957, maskMove255), (EN.Certificate.SharedKeys.v23330,
       maskMove900)]⟩,
     ⟨(blockIndex 49), (blockIndex 99), mark49, mark99, template336, [
       (EN.Certificate.SharedKeys.v22958, maskMove255), (EN.Certificate.SharedKeys.v23331,
       maskMove900)]⟩,
     ⟨(blockIndex 49), (blockIndex 100), mark49, mark100, template336, [
       (EN.Certificate.SharedKeys.v22962, maskMove255), (EN.Certificate.SharedKeys.v23337,
       maskMove900)]⟩,
     ⟨(blockIndex 49), (blockIndex 101), mark49, mark101, template336, [
       (EN.Certificate.SharedKeys.v22959, maskMove255), (EN.Certificate.SharedKeys.v23332,
       maskMove900)]⟩,
     ⟨(blockIndex 49), (blockIndex 102), mark49, mark102, template336, [
       (EN.Certificate.SharedKeys.v22960, maskMove255), (EN.Certificate.SharedKeys.v23334,
       maskMove900)]⟩,
     ⟨(blockIndex 49), (blockIndex 103), mark49, mark103, template336, [
       (EN.Certificate.SharedKeys.v22961, maskMove255), (EN.Certificate.SharedKeys.v23335,
       maskMove900)]⟩,
     ⟨(blockIndex 49), (blockIndex 104), mark49, mark104, template337, [
       (EN.Certificate.SharedKeys.v23021, maskMove257), (EN.Certificate.SharedKeys.v23379,
       maskMove904)]⟩,
     ⟨(blockIndex 49), (blockIndex 105), mark49, mark105, template337, [
       (EN.Certificate.SharedKeys.v23023, maskMove257), (EN.Certificate.SharedKeys.v23381,
       maskMove904)]⟩,
     ⟨(blockIndex 49), (blockIndex 106), mark49, mark106, template337, [
       (EN.Certificate.SharedKeys.v23024, maskMove257), (EN.Certificate.SharedKeys.v23382,
       maskMove904)]⟩,
     ⟨(blockIndex 49), (blockIndex 107), mark49, mark107, template337, [
       (EN.Certificate.SharedKeys.v23011, maskMove257), (EN.Certificate.SharedKeys.v23371,
       maskMove904)]⟩,
     ⟨(blockIndex 49), (blockIndex 108), mark49, mark108, template337, [
       (EN.Certificate.SharedKeys.v23028, maskMove257), (EN.Certificate.SharedKeys.v23388,
       maskMove904)]⟩,
     ⟨(blockIndex 49), (blockIndex 109), mark49, mark109, template337, [
       (EN.Certificate.SharedKeys.v23025, maskMove257), (EN.Certificate.SharedKeys.v23383,
       maskMove904)]⟩,
     ⟨(blockIndex 49), (blockIndex 110), mark49, mark110, template337, [
       (EN.Certificate.SharedKeys.v23026, maskMove257), (EN.Certificate.SharedKeys.v23385,
       maskMove904)]⟩] (by checked_rfl)

end Representatives5728

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives5760


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 49), (blockIndex 111), mark49, mark111, template337, [
      (EN.Certificate.SharedKeys.v23027, maskMove257), (EN.Certificate.SharedKeys.v23386,
      maskMove904)]⟩,
     ⟨(blockIndex 49), (blockIndex 168), mark49, mark168, template338, [
       (EN.Certificate.SharedKeys.v23526, maskMove483), (EN.Certificate.SharedKeys.v23697,
       maskMove1127)]⟩,
     ⟨(blockIndex 49), (blockIndex 169), mark49, mark169, template338, [
       (EN.Certificate.SharedKeys.v23528, maskMove483), (EN.Certificate.SharedKeys.v23698,
       maskMove1127)]⟩,
     ⟨(blockIndex 49), (blockIndex 171), mark49, mark171, template338, [
       (EN.Certificate.SharedKeys.v23531, maskMove483), (EN.Certificate.SharedKeys.v23703,
       maskMove1127)]⟩,
     ⟨(blockIndex 49), (blockIndex 172), mark49, mark172, template338, [
       (EN.Certificate.SharedKeys.v23529, maskMove483), (EN.Certificate.SharedKeys.v23700,
       maskMove1127)]⟩,
     ⟨(blockIndex 49), (blockIndex 174), mark49, mark174, template339, [
       (EN.Certificate.SharedKeys.v23553, maskMove487), (EN.Certificate.SharedKeys.v23745,
       maskMove1130)]⟩,
     ⟨(blockIndex 49), (blockIndex 175), mark49, mark175, template339, [
       (EN.Certificate.SharedKeys.v23555, maskMove487), (EN.Certificate.SharedKeys.v23746,
       maskMove1130)]⟩,
     ⟨(blockIndex 49), (blockIndex 177), mark49, mark177, template339, [
       (EN.Certificate.SharedKeys.v23548, maskMove487), (EN.Certificate.SharedKeys.v23730,
       maskMove1130)]⟩,
     ⟨(blockIndex 49), (blockIndex 178), mark49, mark178, template339, [
       (EN.Certificate.SharedKeys.v23558, maskMove487), (EN.Certificate.SharedKeys.v23751,
       maskMove1130)]⟩,
     ⟨(blockIndex 49), (blockIndex 179), mark49, mark179, template339, [
       (EN.Certificate.SharedKeys.v23556, maskMove487), (EN.Certificate.SharedKeys.v23748,
       maskMove1130)]⟩,
     ⟨(blockIndex 49), (blockIndex 181), mark49, mark181, template340, [
       (EN.Certificate.SharedKeys.v23689, maskMove499), (EN.Certificate.SharedKeys.v23913,
       maskMove1145)]⟩,
     ⟨(blockIndex 49), (blockIndex 182), mark49, mark182, template340, [
       (EN.Certificate.SharedKeys.v23691, maskMove499), (EN.Certificate.SharedKeys.v23915,
       maskMove1145)]⟩,
     ⟨(blockIndex 49), (blockIndex 184), mark49, mark184, template340, [
       (EN.Certificate.SharedKeys.v23695, maskMove499), (EN.Certificate.SharedKeys.v23920,
       maskMove1145)]⟩,
     ⟨(blockIndex 49), (blockIndex 185), mark49, mark185, template340, [
       (EN.Certificate.SharedKeys.v23692, maskMove499), (EN.Certificate.SharedKeys.v23916,
       maskMove1145)]⟩,
     ⟨(blockIndex 49), (blockIndex 186), mark49, mark186, template340, [
       (EN.Certificate.SharedKeys.v23693, maskMove499), (EN.Certificate.SharedKeys.v23918,
       maskMove1145)]⟩,
     ⟨(blockIndex 49), (blockIndex 188), mark49, mark188, template341, [
       (EN.Certificate.SharedKeys.v23737, maskMove504), (EN.Certificate.SharedKeys.v23937,
       maskMove1151)]⟩,
     ⟨(blockIndex 49), (blockIndex 189), mark49, mark189, template341, [
       (EN.Certificate.SharedKeys.v23739, maskMove504), (EN.Certificate.SharedKeys.v23939,
       maskMove1151)]⟩,
     ⟨(blockIndex 49), (blockIndex 191), mark49, mark191, template341, [
       (EN.Certificate.SharedKeys.v23729, maskMove504), (EN.Certificate.SharedKeys.v23933,
       maskMove1151)]⟩,
     ⟨(blockIndex 49), (blockIndex 192), mark49, mark192, template341, [
       (EN.Certificate.SharedKeys.v23743, maskMove504), (EN.Certificate.SharedKeys.v23944,
       maskMove1151)]⟩,
     ⟨(blockIndex 49), (blockIndex 193), mark49, mark193, template341, [
       (EN.Certificate.SharedKeys.v23740, maskMove504), (EN.Certificate.SharedKeys.v23940,
       maskMove1151)]⟩,
     ⟨(blockIndex 49), (blockIndex 194), mark49, mark194, template341, [
       (EN.Certificate.SharedKeys.v23741, maskMove504), (EN.Certificate.SharedKeys.v23942,
       maskMove1151)]⟩,
     ⟨(blockIndex 49), (blockIndex 196), mark49, mark196, template342, [
       (EN.Certificate.SharedKeys.v23776, maskMove533), (EN.Certificate.SharedKeys.v23965,
       maskMove1208)]⟩,
     ⟨(blockIndex 49), (blockIndex 197), mark49, mark197, template342, [
       (EN.Certificate.SharedKeys.v23778, maskMove533), (EN.Certificate.SharedKeys.v23966,
       maskMove1208)]⟩,
     ⟨(blockIndex 49), (blockIndex 199), mark49, mark199, template342, [
       (EN.Certificate.SharedKeys.v23781, maskMove533), (EN.Certificate.SharedKeys.v23971,
       maskMove1208)]⟩,
     ⟨(blockIndex 49), (blockIndex 200), mark49, mark200, template342, [
       (EN.Certificate.SharedKeys.v23779, maskMove533), (EN.Certificate.SharedKeys.v23967,
       maskMove1208)]⟩,
     ⟨(blockIndex 49), (blockIndex 201), mark49, mark201, template342, [
       (EN.Certificate.SharedKeys.v23780, maskMove533), (EN.Certificate.SharedKeys.v23968,
       maskMove1208)]⟩,
     ⟨(blockIndex 49), (blockIndex 203), mark49, mark203, template343, [
       (EN.Certificate.SharedKeys.v23810, maskMove537), (EN.Certificate.SharedKeys.v23998,
       maskMove1213)]⟩,
     ⟨(blockIndex 49), (blockIndex 204), mark49, mark204, template343, [
       (EN.Certificate.SharedKeys.v23812, maskMove537), (EN.Certificate.SharedKeys.v23999,
       maskMove1213)]⟩,
     ⟨(blockIndex 49), (blockIndex 206), mark49, mark206, template343, [
       (EN.Certificate.SharedKeys.v23804, maskMove537), (EN.Certificate.SharedKeys.v23985,
       maskMove1213)]⟩,
     ⟨(blockIndex 49), (blockIndex 207), mark49, mark207, template343, [
       (EN.Certificate.SharedKeys.v23815, maskMove537), (EN.Certificate.SharedKeys.v24004,
       maskMove1213)]⟩,
     ⟨(blockIndex 49), (blockIndex 208), mark49, mark208, template343, [
       (EN.Certificate.SharedKeys.v23813, maskMove537), (EN.Certificate.SharedKeys.v24000,
       maskMove1213)]⟩,
     ⟨(blockIndex 49), (blockIndex 209), mark49, mark209, template343, [
       (EN.Certificate.SharedKeys.v23814, maskMove537), (EN.Certificate.SharedKeys.v24001,
       maskMove1213)]⟩] (by checked_rfl)

end Representatives5760

namespace Representatives5792


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 49), (blockIndex 211), mark49, mark211, template344, [
      (EN.Certificate.SharedKeys.v23956, maskMove547), (EN.Certificate.SharedKeys.v24039,
      maskMove1228)]⟩,
     ⟨(blockIndex 49), (blockIndex 212), mark49, mark212, template344, [
       (EN.Certificate.SharedKeys.v23958, maskMove547), (EN.Certificate.SharedKeys.v24041,
       maskMove1228)]⟩,
     ⟨(blockIndex 49), (blockIndex 214), mark49, mark214, template344, [
       (EN.Certificate.SharedKeys.v23962, maskMove547), (EN.Certificate.SharedKeys.v24043,
       maskMove1228)]⟩,
     ⟨(blockIndex 49), (blockIndex 215), mark49, mark215, template344, [
       (EN.Certificate.SharedKeys.v23959, maskMove547), (EN.Certificate.SharedKeys.v24020,
       maskMove1228)]⟩,
     ⟨(blockIndex 49), (blockIndex 216), mark49, mark216, template344, [
       (EN.Certificate.SharedKeys.v23960, maskMove547), (EN.Certificate.SharedKeys.v24028,
       maskMove1228)]⟩,
     ⟨(blockIndex 49), (blockIndex 217), mark49, mark217, template344, [
       (EN.Certificate.SharedKeys.v23961, maskMove547), (EN.Certificate.SharedKeys.v24034,
       maskMove1228)]⟩,
     ⟨(blockIndex 49), (blockIndex 219), mark49, mark219, template345, [
       (EN.Certificate.SharedKeys.v23989, maskMove551), (EN.Certificate.SharedKeys.v24084,
       maskMove1234)]⟩,
     ⟨(blockIndex 49), (blockIndex 220), mark49, mark220, template345, [
       (EN.Certificate.SharedKeys.v23991, maskMove551), (EN.Certificate.SharedKeys.v24086,
       maskMove1234)]⟩,
     ⟨(blockIndex 49), (blockIndex 222), mark49, mark222, template345, [
       (EN.Certificate.SharedKeys.v23984, maskMove551), (EN.Certificate.SharedKeys.v24057,
       maskMove1234)]⟩,
     ⟨(blockIndex 49), (blockIndex 223), mark49, mark223, template345, [
       (EN.Certificate.SharedKeys.v23995, maskMove551), (EN.Certificate.SharedKeys.v24088,
       maskMove1234)]⟩,
     ⟨(blockIndex 49), (blockIndex 224), mark49, mark224, template345, [
       (EN.Certificate.SharedKeys.v23992, maskMove551), (EN.Certificate.SharedKeys.v24065,
       maskMove1234)]⟩,
     ⟨(blockIndex 49), (blockIndex 225), mark49, mark225, template345, [
       (EN.Certificate.SharedKeys.v23993, maskMove551), (EN.Certificate.SharedKeys.v24073,
       maskMove1234)]⟩,
     ⟨(blockIndex 49), (blockIndex 226), mark49, mark226, template345, [
       (EN.Certificate.SharedKeys.v23994, maskMove551), (EN.Certificate.SharedKeys.v24079,
       maskMove1234)]⟩,
     ⟨(blockIndex 50), (blockIndex 50), mark50, mark50, template328, [
       (EN.Certificate.SharedKeys.v17881, maskMove152), (EN.Certificate.SharedKeys.v21600,
       maskMove814)]⟩,
     ⟨(blockIndex 50), (blockIndex 51), mark50, mark51, template328, [
       (EN.Certificate.SharedKeys.v17882, maskMove152), (EN.Certificate.SharedKeys.v21601,
       maskMove814)]⟩,
     ⟨(blockIndex 50), (blockIndex 52), mark50, mark52, template328, [
       (EN.Certificate.SharedKeys.v17875, maskMove153), (EN.Certificate.SharedKeys.v21595,
       maskMove817)]⟩,
     ⟨(blockIndex 50), (blockIndex 53), mark50, mark53, template328, [
       (EN.Certificate.SharedKeys.v17883, maskMove152), (EN.Certificate.SharedKeys.v21603,
       maskMove814)]⟩,
     ⟨(blockIndex 50), (blockIndex 54), mark50, mark54, template328, [
       (EN.Certificate.SharedKeys.v17884, maskMove153), (EN.Certificate.SharedKeys.v21602,
       maskMove815)]⟩,
     ⟨(blockIndex 50), (blockIndex 55), mark50, mark55, template328, [
       (EN.Certificate.SharedKeys.v17885, maskMove153), (EN.Certificate.SharedKeys.v21603,
       maskMove817)]⟩,
     ⟨(blockIndex 50), (blockIndex 56), mark50, mark56, template329, [
       (EN.Certificate.SharedKeys.v04573, maskMove28)]⟩,
     ⟨(blockIndex 50), (blockIndex 57), mark50, mark57, template330, [
       (EN.Certificate.SharedKeys.v21644, maskMove193), (EN.Certificate.SharedKeys.v22236,
       maskMove845)]⟩,
     ⟨(blockIndex 50), (blockIndex 58), mark50, mark58, template329, [
       (EN.Certificate.SharedKeys.v04598, maskMove28)]⟩,
     ⟨(blockIndex 50), (blockIndex 59), mark50, mark59, template330, [
       (EN.Certificate.SharedKeys.v21643, maskMove193), (EN.Certificate.SharedKeys.v22243,
       maskMove845)]⟩,
     ⟨(blockIndex 50), (blockIndex 60), mark50, mark60, template329, [
       (EN.Certificate.SharedKeys.v04603, maskMove29)]⟩,
     ⟨(blockIndex 50), (blockIndex 61), mark50, mark61, template330, [
       (EN.Certificate.SharedKeys.v21645, maskMove193), (EN.Certificate.SharedKeys.v22244,
       maskMove845)]⟩,
     ⟨(blockIndex 50), (blockIndex 62), mark50, mark62, template329, [
       (EN.Certificate.SharedKeys.v04615, maskMove28)]⟩,
     ⟨(blockIndex 50), (blockIndex 63), mark50, mark63, template330, [
       (EN.Certificate.SharedKeys.v21648, maskMove193), (EN.Certificate.SharedKeys.v22249,
       maskMove845)]⟩,
     ⟨(blockIndex 50), (blockIndex 64), mark50, mark64, template330, [
       (EN.Certificate.SharedKeys.v21646, maskMove193), (EN.Certificate.SharedKeys.v22246,
       maskMove845)]⟩,
     ⟨(blockIndex 50), (blockIndex 65), mark50, mark65, template331, [
       (EN.Certificate.SharedKeys.v21709, maskMove199), (EN.Certificate.SharedKeys.v22291,
       maskMove847)]⟩,
     ⟨(blockIndex 50), (blockIndex 66), mark50, mark66, template331, [
       (EN.Certificate.SharedKeys.v21708, maskMove199), (EN.Certificate.SharedKeys.v22298,
       maskMove847)]⟩,
     ⟨(blockIndex 50), (blockIndex 67), mark50, mark67, template331, [
       (EN.Certificate.SharedKeys.v21711, maskMove199), (EN.Certificate.SharedKeys.v22299,
       maskMove847)]⟩,
     ⟨(blockIndex 50), (blockIndex 68), mark50, mark68, template331, [
       (EN.Certificate.SharedKeys.v21710, maskMove199), (EN.Certificate.SharedKeys.v22274,
       maskMove847)]⟩] (by checked_rfl)

end Representatives5792

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives5824


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 69), mark50, mark69, template331, [
      (EN.Certificate.SharedKeys.v21714, maskMove199), (EN.Certificate.SharedKeys.v22304,
      maskMove847)]⟩,
     ⟨(blockIndex 50), (blockIndex 70), mark50, mark70, template331, [
       (EN.Certificate.SharedKeys.v21712, maskMove199), (EN.Certificate.SharedKeys.v22301,
       maskMove847)]⟩,
     ⟨(blockIndex 50), (blockIndex 71), mark50, mark71, template332, [
       (EN.Certificate.SharedKeys.v22228, maskMove210), (EN.Certificate.SharedKeys.v22811,
       maskMove855)]⟩,
     ⟨(blockIndex 50), (blockIndex 72), mark50, mark72, template332, [
       (EN.Certificate.SharedKeys.v22243, maskMove210), (EN.Certificate.SharedKeys.v22819,
       maskMove855)]⟩,
     ⟨(blockIndex 50), (blockIndex 73), mark50, mark73, template332, [
       (EN.Certificate.SharedKeys.v22244, maskMove210), (EN.Certificate.SharedKeys.v22820,
       maskMove855)]⟩,
     ⟨(blockIndex 50), (blockIndex 74), mark50, mark74, template332, [
       (EN.Certificate.SharedKeys.v22248, maskMove210), (EN.Certificate.SharedKeys.v22824,
       maskMove855)]⟩,
     ⟨(blockIndex 50), (blockIndex 75), mark50, mark75, template332, [
       (EN.Certificate.SharedKeys.v22245, maskMove210), (EN.Certificate.SharedKeys.v22821,
       maskMove855)]⟩,
     ⟨(blockIndex 50), (blockIndex 76), mark50, mark76, template332, [
       (EN.Certificate.SharedKeys.v22246, maskMove210), (EN.Certificate.SharedKeys.v22822,
       maskMove855)]⟩,
     ⟨(blockIndex 50), (blockIndex 77), mark50, mark77, template333, [
       (EN.Certificate.SharedKeys.v22283, maskMove213), (EN.Certificate.SharedKeys.v22853,
       maskMove858)]⟩,
     ⟨(blockIndex 50), (blockIndex 78), mark50, mark78, template333, [
       (EN.Certificate.SharedKeys.v22298, maskMove213), (EN.Certificate.SharedKeys.v22861,
       maskMove858)]⟩,
     ⟨(blockIndex 50), (blockIndex 79), mark50, mark79, template333, [
       (EN.Certificate.SharedKeys.v22299, maskMove213), (EN.Certificate.SharedKeys.v22862,
       maskMove858)]⟩,
     ⟨(blockIndex 50), (blockIndex 80), mark50, mark80, template333, [
       (EN.Certificate.SharedKeys.v22274, maskMove213), (EN.Certificate.SharedKeys.v22845,
       maskMove858)]⟩,
     ⟨(blockIndex 50), (blockIndex 81), mark50, mark81, template333, [
       (EN.Certificate.SharedKeys.v22303, maskMove213), (EN.Certificate.SharedKeys.v22866,
       maskMove858)]⟩,
     ⟨(blockIndex 50), (blockIndex 82), mark50, mark82, template333, [
       (EN.Certificate.SharedKeys.v22300, maskMove213), (EN.Certificate.SharedKeys.v22863,
       maskMove858)]⟩,
     ⟨(blockIndex 50), (blockIndex 83), mark50, mark83, template333, [
       (EN.Certificate.SharedKeys.v22301, maskMove213), (EN.Certificate.SharedKeys.v22864,
       maskMove858)]⟩,
     ⟨(blockIndex 50), (blockIndex 84), mark50, mark84, template334, [
       (EN.Certificate.SharedKeys.v22328, maskMove244), (EN.Certificate.SharedKeys.v22966,
       maskMove888)]⟩,
     ⟨(blockIndex 50), (blockIndex 85), mark50, mark85, template334, [
       (EN.Certificate.SharedKeys.v22335, maskMove244), (EN.Certificate.SharedKeys.v22974,
       maskMove888)]⟩,
     ⟨(blockIndex 50), (blockIndex 86), mark50, mark86, template334, [
       (EN.Certificate.SharedKeys.v22336, maskMove244), (EN.Certificate.SharedKeys.v22975,
       maskMove888)]⟩,
     ⟨(blockIndex 50), (blockIndex 87), mark50, mark87, template334, [
       (EN.Certificate.SharedKeys.v22339, maskMove244), (EN.Certificate.SharedKeys.v22981,
       maskMove888)]⟩,
     ⟨(blockIndex 50), (blockIndex 88), mark50, mark88, template334, [
       (EN.Certificate.SharedKeys.v22337, maskMove244), (EN.Certificate.SharedKeys.v22977,
       maskMove888)]⟩,
     ⟨(blockIndex 50), (blockIndex 89), mark50, mark89, template334, [
       (EN.Certificate.SharedKeys.v22338, maskMove244), (EN.Certificate.SharedKeys.v22978,
       maskMove888)]⟩,
     ⟨(blockIndex 50), (blockIndex 90), mark50, mark90, template335, [
       (EN.Certificate.SharedKeys.v22367, maskMove247), (EN.Certificate.SharedKeys.v23032,
       maskMove891)]⟩,
     ⟨(blockIndex 50), (blockIndex 91), mark50, mark91, template335, [
       (EN.Certificate.SharedKeys.v22374, maskMove247), (EN.Certificate.SharedKeys.v23040,
       maskMove891)]⟩,
     ⟨(blockIndex 50), (blockIndex 92), mark50, mark92, template335, [
       (EN.Certificate.SharedKeys.v22375, maskMove247), (EN.Certificate.SharedKeys.v23041,
       maskMove891)]⟩,
     ⟨(blockIndex 50), (blockIndex 93), mark50, mark93, template335, [
       (EN.Certificate.SharedKeys.v22359, maskMove247), (EN.Certificate.SharedKeys.v23013,
       maskMove891)]⟩,
     ⟨(blockIndex 50), (blockIndex 94), mark50, mark94, template335, [
       (EN.Certificate.SharedKeys.v22378, maskMove247), (EN.Certificate.SharedKeys.v23047,
       maskMove891)]⟩,
     ⟨(blockIndex 50), (blockIndex 95), mark50, mark95, template335, [
       (EN.Certificate.SharedKeys.v22376, maskMove247), (EN.Certificate.SharedKeys.v23043,
       maskMove891)]⟩,
     ⟨(blockIndex 50), (blockIndex 96), mark50, mark96, template335, [
       (EN.Certificate.SharedKeys.v22377, maskMove247), (EN.Certificate.SharedKeys.v23044,
       maskMove891)]⟩,
     ⟨(blockIndex 50), (blockIndex 97), mark50, mark97, template336, [
       (EN.Certificate.SharedKeys.v22957, maskMove255), (EN.Certificate.SharedKeys.v23330,
       maskMove900)]⟩,
     ⟨(blockIndex 50), (blockIndex 98), mark50, mark98, template336, [
       (EN.Certificate.SharedKeys.v22974, maskMove255), (EN.Certificate.SharedKeys.v23339,
       maskMove900)]⟩,
     ⟨(blockIndex 50), (blockIndex 99), mark50, mark99, template336, [
       (EN.Certificate.SharedKeys.v22975, maskMove255), (EN.Certificate.SharedKeys.v23340,
       maskMove900)]⟩,
     ⟨(blockIndex 50), (blockIndex 100), mark50, mark100, template336, [
       (EN.Certificate.SharedKeys.v22979, maskMove255), (EN.Certificate.SharedKeys.v23345,
       maskMove900)]⟩] (by checked_rfl)

end Representatives5824

namespace Representatives5856


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 101), mark50, mark101, template336, [
      (EN.Certificate.SharedKeys.v22976, maskMove255), (EN.Certificate.SharedKeys.v23341,
      maskMove900)]⟩,
     ⟨(blockIndex 50), (blockIndex 102), mark50, mark102, template336, [
       (EN.Certificate.SharedKeys.v22977, maskMove255), (EN.Certificate.SharedKeys.v23342,
       maskMove900)]⟩,
     ⟨(blockIndex 50), (blockIndex 103), mark50, mark103, template336, [
       (EN.Certificate.SharedKeys.v22978, maskMove255), (EN.Certificate.SharedKeys.v23343,
       maskMove900)]⟩,
     ⟨(blockIndex 50), (blockIndex 104), mark50, mark104, template337, [
       (EN.Certificate.SharedKeys.v23023, maskMove257), (EN.Certificate.SharedKeys.v23381,
       maskMove904)]⟩,
     ⟨(blockIndex 50), (blockIndex 105), mark50, mark105, template337, [
       (EN.Certificate.SharedKeys.v23040, maskMove257), (EN.Certificate.SharedKeys.v23390,
       maskMove904)]⟩,
     ⟨(blockIndex 50), (blockIndex 106), mark50, mark106, template337, [
       (EN.Certificate.SharedKeys.v23041, maskMove257), (EN.Certificate.SharedKeys.v23391,
       maskMove904)]⟩,
     ⟨(blockIndex 50), (blockIndex 107), mark50, mark107, template337, [
       (EN.Certificate.SharedKeys.v23013, maskMove257), (EN.Certificate.SharedKeys.v23372,
       maskMove904)]⟩,
     ⟨(blockIndex 50), (blockIndex 108), mark50, mark108, template337, [
       (EN.Certificate.SharedKeys.v23045, maskMove257), (EN.Certificate.SharedKeys.v23396,
       maskMove904)]⟩,
     ⟨(blockIndex 50), (blockIndex 109), mark50, mark109, template337, [
       (EN.Certificate.SharedKeys.v23042, maskMove257), (EN.Certificate.SharedKeys.v23392,
       maskMove904)]⟩,
     ⟨(blockIndex 50), (blockIndex 110), mark50, mark110, template337, [
       (EN.Certificate.SharedKeys.v23043, maskMove257), (EN.Certificate.SharedKeys.v23393,
       maskMove904)]⟩,
     ⟨(blockIndex 50), (blockIndex 111), mark50, mark111, template337, [
       (EN.Certificate.SharedKeys.v23044, maskMove257), (EN.Certificate.SharedKeys.v23394,
       maskMove904)]⟩,
     ⟨(blockIndex 50), (blockIndex 112), mark50, mark112, template346, [
       (EN.Certificate.SharedKeys.v04572, maskMove28)]⟩,
     ⟨(blockIndex 50), (blockIndex 113), mark50, mark113, template347, [
       (EN.Certificate.SharedKeys.v21651, maskMove336), (EN.Certificate.SharedKeys.v22237,
       maskMove986)]⟩,
     ⟨(blockIndex 50), (blockIndex 114), mark50, mark114, template346, [
       (EN.Certificate.SharedKeys.v04597, maskMove28)]⟩,
     ⟨(blockIndex 50), (blockIndex 115), mark50, mark115, template347, [
       (EN.Certificate.SharedKeys.v21656, maskMove336), (EN.Certificate.SharedKeys.v22250,
       maskMove986)]⟩,
     ⟨(blockIndex 50), (blockIndex 116), mark50, mark116, template346, [
       (EN.Certificate.SharedKeys.v04603, maskMove28)]⟩,
     ⟨(blockIndex 50), (blockIndex 117), mark50, mark117, template347, [
       (EN.Certificate.SharedKeys.v21645, maskMove336), (EN.Certificate.SharedKeys.v22244,
       maskMove986)]⟩,
     ⟨(blockIndex 50), (blockIndex 118), mark50, mark118, template346, [
       (EN.Certificate.SharedKeys.v04614, maskMove28)]⟩,
     ⟨(blockIndex 50), (blockIndex 119), mark50, mark119, template347, [
       (EN.Certificate.SharedKeys.v21659, maskMove336), (EN.Certificate.SharedKeys.v22255,
       maskMove986)]⟩,
     ⟨(blockIndex 50), (blockIndex 120), mark50, mark120, template347, [
       (EN.Certificate.SharedKeys.v21657, maskMove336), (EN.Certificate.SharedKeys.v22252,
       maskMove986)]⟩,
     ⟨(blockIndex 50), (blockIndex 121), mark50, mark121, template348, [
       (EN.Certificate.SharedKeys.v21717, maskMove339), (EN.Certificate.SharedKeys.v22292,
       maskMove988)]⟩,
     ⟨(blockIndex 50), (blockIndex 122), mark50, mark122, template348, [
       (EN.Certificate.SharedKeys.v21722, maskMove339), (EN.Certificate.SharedKeys.v22305,
       maskMove988)]⟩,
     ⟨(blockIndex 50), (blockIndex 123), mark50, mark123, template348, [
       (EN.Certificate.SharedKeys.v21711, maskMove339), (EN.Certificate.SharedKeys.v22299,
       maskMove988)]⟩,
     ⟨(blockIndex 50), (blockIndex 124), mark50, mark124, template348, [
       (EN.Certificate.SharedKeys.v21711, maskMove340), (EN.Certificate.SharedKeys.v22275,
       maskMove988)]⟩,
     ⟨(blockIndex 50), (blockIndex 125), mark50, mark125, template348, [
       (EN.Certificate.SharedKeys.v21725, maskMove339), (EN.Certificate.SharedKeys.v22310,
       maskMove988)]⟩,
     ⟨(blockIndex 50), (blockIndex 126), mark50, mark126, template348, [
       (EN.Certificate.SharedKeys.v21723, maskMove339), (EN.Certificate.SharedKeys.v22307,
       maskMove988)]⟩,
     ⟨(blockIndex 50), (blockIndex 127), mark50, mark127, template349, [
       (EN.Certificate.SharedKeys.v22229, maskMove347), (EN.Certificate.SharedKeys.v22812,
       maskMove994)]⟩,
     ⟨(blockIndex 50), (blockIndex 128), mark50, mark128, template349, [
       (EN.Certificate.SharedKeys.v22250, maskMove347), (EN.Certificate.SharedKeys.v22825,
       maskMove994)]⟩,
     ⟨(blockIndex 50), (blockIndex 129), mark50, mark129, template349, [
       (EN.Certificate.SharedKeys.v22244, maskMove347), (EN.Certificate.SharedKeys.v22820,
       maskMove994)]⟩,
     ⟨(blockIndex 50), (blockIndex 130), mark50, mark130, template349, [
       (EN.Certificate.SharedKeys.v22254, maskMove347), (EN.Certificate.SharedKeys.v22829,
       maskMove994)]⟩,
     ⟨(blockIndex 50), (blockIndex 131), mark50, mark131, template349, [
       (EN.Certificate.SharedKeys.v22251, maskMove347), (EN.Certificate.SharedKeys.v22826,
       maskMove994)]⟩,
     ⟨(blockIndex 50), (blockIndex 132), mark50, mark132, template349, [
       (EN.Certificate.SharedKeys.v22252, maskMove347), (EN.Certificate.SharedKeys.v22827,
       maskMove994)]⟩] (by checked_rfl)

end Representatives5856

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives5888


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 133), mark50, mark133, template350, [
      (EN.Certificate.SharedKeys.v22284, maskMove349), (EN.Certificate.SharedKeys.v22854,
      maskMove996)]⟩,
     ⟨(blockIndex 50), (blockIndex 134), mark50, mark134, template350, [
       (EN.Certificate.SharedKeys.v22305, maskMove349), (EN.Certificate.SharedKeys.v22867,
       maskMove996)]⟩,
     ⟨(blockIndex 50), (blockIndex 135), mark50, mark135, template350, [
       (EN.Certificate.SharedKeys.v22299, maskMove349), (EN.Certificate.SharedKeys.v22862,
       maskMove996)]⟩,
     ⟨(blockIndex 50), (blockIndex 136), mark50, mark136, template350, [
       (EN.Certificate.SharedKeys.v22275, maskMove349), (EN.Certificate.SharedKeys.v22846,
       maskMove996)]⟩,
     ⟨(blockIndex 50), (blockIndex 137), mark50, mark137, template350, [
       (EN.Certificate.SharedKeys.v22309, maskMove349), (EN.Certificate.SharedKeys.v22871,
       maskMove996)]⟩,
     ⟨(blockIndex 50), (blockIndex 138), mark50, mark138, template350, [
       (EN.Certificate.SharedKeys.v22306, maskMove349), (EN.Certificate.SharedKeys.v22868,
       maskMove996)]⟩,
     ⟨(blockIndex 50), (blockIndex 139), mark50, mark139, template350, [
       (EN.Certificate.SharedKeys.v22307, maskMove349), (EN.Certificate.SharedKeys.v22869,
       maskMove996)]⟩,
     ⟨(blockIndex 50), (blockIndex 140), mark50, mark140, template351, [
       (EN.Certificate.SharedKeys.v22329, maskMove373), (EN.Certificate.SharedKeys.v22967,
       maskMove1016)]⟩,
     ⟨(blockIndex 50), (blockIndex 141), mark50, mark141, template351, [
       (EN.Certificate.SharedKeys.v22341, maskMove373), (EN.Certificate.SharedKeys.v22982,
       maskMove1016)]⟩,
     ⟨(blockIndex 50), (blockIndex 142), mark50, mark142, template351, [
       (EN.Certificate.SharedKeys.v22336, maskMove373), (EN.Certificate.SharedKeys.v22975,
       maskMove1016)]⟩,
     ⟨(blockIndex 50), (blockIndex 143), mark50, mark143, template351, [
       (EN.Certificate.SharedKeys.v22344, maskMove373), (EN.Certificate.SharedKeys.v22988,
       maskMove1016)]⟩,
     ⟨(blockIndex 50), (blockIndex 144), mark50, mark144, template351, [
       (EN.Certificate.SharedKeys.v22342, maskMove373), (EN.Certificate.SharedKeys.v22984,
       maskMove1016)]⟩,
     ⟨(blockIndex 50), (blockIndex 145), mark50, mark145, template351, [
       (EN.Certificate.SharedKeys.v22343, maskMove373), (EN.Certificate.SharedKeys.v22985,
       maskMove1016)]⟩,
     ⟨(blockIndex 50), (blockIndex 146), mark50, mark146, template352, [
       (EN.Certificate.SharedKeys.v22368, maskMove375), (EN.Certificate.SharedKeys.v23033,
       maskMove1018)]⟩,
     ⟨(blockIndex 50), (blockIndex 147), mark50, mark147, template352, [
       (EN.Certificate.SharedKeys.v22380, maskMove375), (EN.Certificate.SharedKeys.v23048,
       maskMove1018)]⟩,
     ⟨(blockIndex 50), (blockIndex 148), mark50, mark148, template352, [
       (EN.Certificate.SharedKeys.v22375, maskMove375), (EN.Certificate.SharedKeys.v23041,
       maskMove1018)]⟩,
     ⟨(blockIndex 50), (blockIndex 149), mark50, mark149, template352, [
       (EN.Certificate.SharedKeys.v22360, maskMove375), (EN.Certificate.SharedKeys.v23014,
       maskMove1018)]⟩,
     ⟨(blockIndex 50), (blockIndex 150), mark50, mark150, template352, [
       (EN.Certificate.SharedKeys.v22383, maskMove375), (EN.Certificate.SharedKeys.v23054,
       maskMove1018)]⟩,
     ⟨(blockIndex 50), (blockIndex 151), mark50, mark151, template352, [
       (EN.Certificate.SharedKeys.v22381, maskMove375), (EN.Certificate.SharedKeys.v23050,
       maskMove1018)]⟩,
     ⟨(blockIndex 50), (blockIndex 152), mark50, mark152, template352, [
       (EN.Certificate.SharedKeys.v22382, maskMove375), (EN.Certificate.SharedKeys.v23051,
       maskMove1018)]⟩,
     ⟨(blockIndex 50), (blockIndex 153), mark50, mark153, template353, [
       (EN.Certificate.SharedKeys.v22958, maskMove382), (EN.Certificate.SharedKeys.v23331,
       maskMove1024)]⟩,
     ⟨(blockIndex 50), (blockIndex 154), mark50, mark154, template353, [
       (EN.Certificate.SharedKeys.v22982, maskMove382), (EN.Certificate.SharedKeys.v23346,
       maskMove1024)]⟩,
     ⟨(blockIndex 50), (blockIndex 155), mark50, mark155, template353, [
       (EN.Certificate.SharedKeys.v22975, maskMove382), (EN.Certificate.SharedKeys.v23340,
       maskMove1024)]⟩,
     ⟨(blockIndex 50), (blockIndex 156), mark50, mark156, template353, [
       (EN.Certificate.SharedKeys.v22986, maskMove382), (EN.Certificate.SharedKeys.v23351,
       maskMove1024)]⟩,
     ⟨(blockIndex 50), (blockIndex 157), mark50, mark157, template353, [
       (EN.Certificate.SharedKeys.v22983, maskMove382), (EN.Certificate.SharedKeys.v23347,
       maskMove1024)]⟩,
     ⟨(blockIndex 50), (blockIndex 158), mark50, mark158, template353, [
       (EN.Certificate.SharedKeys.v22984, maskMove382), (EN.Certificate.SharedKeys.v23348,
       maskMove1024)]⟩,
     ⟨(blockIndex 50), (blockIndex 159), mark50, mark159, template353, [
       (EN.Certificate.SharedKeys.v22985, maskMove382), (EN.Certificate.SharedKeys.v23349,
       maskMove1024)]⟩,
     ⟨(blockIndex 50), (blockIndex 160), mark50, mark160, template354, [
       (EN.Certificate.SharedKeys.v23024, maskMove384), (EN.Certificate.SharedKeys.v23382,
       maskMove1026)]⟩,
     ⟨(blockIndex 50), (blockIndex 161), mark50, mark161, template354, [
       (EN.Certificate.SharedKeys.v23048, maskMove384), (EN.Certificate.SharedKeys.v23397,
       maskMove1026)]⟩,
     ⟨(blockIndex 50), (blockIndex 162), mark50, mark162, template354, [
       (EN.Certificate.SharedKeys.v23041, maskMove384), (EN.Certificate.SharedKeys.v23391,
       maskMove1026)]⟩,
     ⟨(blockIndex 50), (blockIndex 163), mark50, mark163, template354, [
       (EN.Certificate.SharedKeys.v23014, maskMove384), (EN.Certificate.SharedKeys.v23373,
       maskMove1026)]⟩,
     ⟨(blockIndex 50), (blockIndex 164), mark50, mark164, template354, [
       (EN.Certificate.SharedKeys.v23052, maskMove384), (EN.Certificate.SharedKeys.v23402,
       maskMove1026)]⟩] (by checked_rfl)

end Representatives5888

namespace Representatives5920


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 165), mark50, mark165, template354, [
      (EN.Certificate.SharedKeys.v23049, maskMove384), (EN.Certificate.SharedKeys.v23398,
      maskMove1026)]⟩,
     ⟨(blockIndex 50), (blockIndex 166), mark50, mark166, template354, [
       (EN.Certificate.SharedKeys.v23050, maskMove384), (EN.Certificate.SharedKeys.v23399,
       maskMove1026)]⟩,
     ⟨(blockIndex 50), (blockIndex 167), mark50, mark167, template354, [
       (EN.Certificate.SharedKeys.v23051, maskMove384), (EN.Certificate.SharedKeys.v23400,
       maskMove1026)]⟩,
     ⟨(blockIndex 50), (blockIndex 168), mark50, mark168, template338, [
       (EN.Certificate.SharedKeys.v23528, maskMove483), (EN.Certificate.SharedKeys.v23698,
       maskMove1127)]⟩,
     ⟨(blockIndex 50), (blockIndex 169), mark50, mark169, template338, [
       (EN.Certificate.SharedKeys.v23533, maskMove483), (EN.Certificate.SharedKeys.v23704,
       maskMove1127)]⟩,
     ⟨(blockIndex 50), (blockIndex 170), mark50, mark170, template338, [
       (EN.Certificate.SharedKeys.v23534, maskMove483), (EN.Certificate.SharedKeys.v23705,
       maskMove1127)]⟩,
     ⟨(blockIndex 50), (blockIndex 171), mark50, mark171, template338, [
       (EN.Certificate.SharedKeys.v23538, maskMove483), (EN.Certificate.SharedKeys.v23711,
       maskMove1127)]⟩,
     ⟨(blockIndex 50), (blockIndex 172), mark50, mark172, template338, [
       (EN.Certificate.SharedKeys.v23535, maskMove483), (EN.Certificate.SharedKeys.v23707,
       maskMove1127)]⟩,
     ⟨(blockIndex 50), (blockIndex 173), mark50, mark173, template338, [
       (EN.Certificate.SharedKeys.v23536, maskMove483), (EN.Certificate.SharedKeys.v23708,
       maskMove1127)]⟩,
     ⟨(blockIndex 50), (blockIndex 174), mark50, mark174, template339, [
       (EN.Certificate.SharedKeys.v23555, maskMove487), (EN.Certificate.SharedKeys.v23746,
       maskMove1130)]⟩,
     ⟨(blockIndex 50), (blockIndex 175), mark50, mark175, template339, [
       (EN.Certificate.SharedKeys.v23560, maskMove487), (EN.Certificate.SharedKeys.v23752,
       maskMove1130)]⟩,
     ⟨(blockIndex 50), (blockIndex 176), mark50, mark176, template339, [
       (EN.Certificate.SharedKeys.v23561, maskMove487), (EN.Certificate.SharedKeys.v23753,
       maskMove1130)]⟩,
     ⟨(blockIndex 50), (blockIndex 177), mark50, mark177, template339, [
       (EN.Certificate.SharedKeys.v23549, maskMove487), (EN.Certificate.SharedKeys.v23731,
       maskMove1130)]⟩,
     ⟨(blockIndex 50), (blockIndex 178), mark50, mark178, template339, [
       (EN.Certificate.SharedKeys.v23565, maskMove487), (EN.Certificate.SharedKeys.v23759,
       maskMove1130)]⟩,
     ⟨(blockIndex 50), (blockIndex 179), mark50, mark179, template339, [
       (EN.Certificate.SharedKeys.v23562, maskMove487), (EN.Certificate.SharedKeys.v23755,
       maskMove1130)]⟩,
     ⟨(blockIndex 50), (blockIndex 180), mark50, mark180, template339, [
       (EN.Certificate.SharedKeys.v23563, maskMove487), (EN.Certificate.SharedKeys.v23756,
       maskMove1130)]⟩,
     ⟨(blockIndex 50), (blockIndex 181), mark50, mark181, template340, [
       (EN.Certificate.SharedKeys.v23691, maskMove499), (EN.Certificate.SharedKeys.v23915,
       maskMove1145)]⟩,
     ⟨(blockIndex 50), (blockIndex 182), mark50, mark182, template340, [
       (EN.Certificate.SharedKeys.v23704, maskMove499), (EN.Certificate.SharedKeys.v23922,
       maskMove1145)]⟩,
     ⟨(blockIndex 50), (blockIndex 183), mark50, mark183, template340, [
       (EN.Certificate.SharedKeys.v23705, maskMove499), (EN.Certificate.SharedKeys.v23923,
       maskMove1145)]⟩,
     ⟨(blockIndex 50), (blockIndex 184), mark50, mark184, template340, [
       (EN.Certificate.SharedKeys.v23710, maskMove499), (EN.Certificate.SharedKeys.v23927,
       maskMove1145)]⟩,
     ⟨(blockIndex 50), (blockIndex 185), mark50, mark185, template340, [
       (EN.Certificate.SharedKeys.v23706, maskMove499), (EN.Certificate.SharedKeys.v23918,
       maskMove1147)]⟩,
     ⟨(blockIndex 50), (blockIndex 186), mark50, mark186, template340, [
       (EN.Certificate.SharedKeys.v23707, maskMove499), (EN.Certificate.SharedKeys.v23924,
       maskMove1145)]⟩,
     ⟨(blockIndex 50), (blockIndex 187), mark50, mark187, template340, [
       (EN.Certificate.SharedKeys.v23708, maskMove499), (EN.Certificate.SharedKeys.v23925,
       maskMove1145)]⟩,
     ⟨(blockIndex 50), (blockIndex 188), mark50, mark188, template341, [
       (EN.Certificate.SharedKeys.v23739, maskMove504), (EN.Certificate.SharedKeys.v23939,
       maskMove1151)]⟩,
     ⟨(blockIndex 50), (blockIndex 189), mark50, mark189, template341, [
       (EN.Certificate.SharedKeys.v23752, maskMove504), (EN.Certificate.SharedKeys.v23946,
       maskMove1151)]⟩,
     ⟨(blockIndex 50), (blockIndex 190), mark50, mark190, template341, [
       (EN.Certificate.SharedKeys.v23753, maskMove504), (EN.Certificate.SharedKeys.v23947,
       maskMove1151)]⟩,
     ⟨(blockIndex 50), (blockIndex 191), mark50, mark191, template341, [
       (EN.Certificate.SharedKeys.v23731, maskMove504), (EN.Certificate.SharedKeys.v23934,
       maskMove1151)]⟩,
     ⟨(blockIndex 50), (blockIndex 192), mark50, mark192, template341, [
       (EN.Certificate.SharedKeys.v23758, maskMove504), (EN.Certificate.SharedKeys.v23951,
       maskMove1151)]⟩,
     ⟨(blockIndex 50), (blockIndex 193), mark50, mark193, template341, [
       (EN.Certificate.SharedKeys.v23754, maskMove504), (EN.Certificate.SharedKeys.v23942,
       maskMove1153)]⟩,
     ⟨(blockIndex 50), (blockIndex 194), mark50, mark194, template341, [
       (EN.Certificate.SharedKeys.v23755, maskMove504), (EN.Certificate.SharedKeys.v23948,
       maskMove1151)]⟩,
     ⟨(blockIndex 50), (blockIndex 195), mark50, mark195, template341, [
       (EN.Certificate.SharedKeys.v23756, maskMove504), (EN.Certificate.SharedKeys.v23949,
       maskMove1151)]⟩,
     ⟨(blockIndex 50), (blockIndex 196), mark50, mark196, template342, [
       (EN.Certificate.SharedKeys.v23778, maskMove533), (EN.Certificate.SharedKeys.v23966,
       maskMove1208)]⟩] (by checked_rfl)

end Representatives5920

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives5952


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 197), mark50, mark197, template342, [
      (EN.Certificate.SharedKeys.v23784, maskMove533), (EN.Certificate.SharedKeys.v23972,
      maskMove1208)]⟩,
     ⟨(blockIndex 50), (blockIndex 198), mark50, mark198, template342, [
       (EN.Certificate.SharedKeys.v23785, maskMove533), (EN.Certificate.SharedKeys.v23973,
       maskMove1208)]⟩,
     ⟨(blockIndex 50), (blockIndex 199), mark50, mark199, template342, [
       (EN.Certificate.SharedKeys.v23789, maskMove533), (EN.Certificate.SharedKeys.v23978,
       maskMove1208)]⟩,
     ⟨(blockIndex 50), (blockIndex 200), mark50, mark200, template342, [
       (EN.Certificate.SharedKeys.v23786, maskMove533), (EN.Certificate.SharedKeys.v23968,
       maskMove1209)]⟩,
     ⟨(blockIndex 50), (blockIndex 201), mark50, mark201, template342, [
       (EN.Certificate.SharedKeys.v23787, maskMove533), (EN.Certificate.SharedKeys.v23974,
       maskMove1208)]⟩,
     ⟨(blockIndex 50), (blockIndex 202), mark50, mark202, template342, [
       (EN.Certificate.SharedKeys.v23788, maskMove533), (EN.Certificate.SharedKeys.v23975,
       maskMove1208)]⟩,
     ⟨(blockIndex 50), (blockIndex 203), mark50, mark203, template343, [
       (EN.Certificate.SharedKeys.v23812, maskMove537), (EN.Certificate.SharedKeys.v23999,
       maskMove1213)]⟩,
     ⟨(blockIndex 50), (blockIndex 204), mark50, mark204, template343, [
       (EN.Certificate.SharedKeys.v23818, maskMove537), (EN.Certificate.SharedKeys.v24005,
       maskMove1213)]⟩,
     ⟨(blockIndex 50), (blockIndex 205), mark50, mark205, template343, [
       (EN.Certificate.SharedKeys.v23819, maskMove537), (EN.Certificate.SharedKeys.v24006,
       maskMove1213)]⟩,
     ⟨(blockIndex 50), (blockIndex 206), mark50, mark206, template343, [
       (EN.Certificate.SharedKeys.v23805, maskMove537), (EN.Certificate.SharedKeys.v23986,
       maskMove1213)]⟩,
     ⟨(blockIndex 50), (blockIndex 207), mark50, mark207, template343, [
       (EN.Certificate.SharedKeys.v23823, maskMove537), (EN.Certificate.SharedKeys.v24011,
       maskMove1213)]⟩,
     ⟨(blockIndex 50), (blockIndex 208), mark50, mark208, template343, [
       (EN.Certificate.SharedKeys.v23820, maskMove537), (EN.Certificate.SharedKeys.v24001,
       maskMove1214)]⟩,
     ⟨(blockIndex 50), (blockIndex 209), mark50, mark209, template343, [
       (EN.Certificate.SharedKeys.v23821, maskMove537), (EN.Certificate.SharedKeys.v24007,
       maskMove1213)]⟩,
     ⟨(blockIndex 50), (blockIndex 210), mark50, mark210, template343, [
       (EN.Certificate.SharedKeys.v23822, maskMove537), (EN.Certificate.SharedKeys.v24008,
       maskMove1213)]⟩,
     ⟨(blockIndex 50), (blockIndex 211), mark50, mark211, template344, [
       (EN.Certificate.SharedKeys.v23958, maskMove547), (EN.Certificate.SharedKeys.v24041,
       maskMove1228)]⟩,
     ⟨(blockIndex 50), (blockIndex 212), mark50, mark212, template344, [
       (EN.Certificate.SharedKeys.v23972, maskMove547), (EN.Certificate.SharedKeys.v24045,
       maskMove1228)]⟩,
     ⟨(blockIndex 50), (blockIndex 213), mark50, mark213, template344, [
       (EN.Certificate.SharedKeys.v23973, maskMove547), (EN.Certificate.SharedKeys.v24046,
       maskMove1228)]⟩,
     ⟨(blockIndex 50), (blockIndex 214), mark50, mark214, template344, [
       (EN.Certificate.SharedKeys.v23976, maskMove547), (EN.Certificate.SharedKeys.v24048,
       maskMove1228)]⟩,
     ⟨(blockIndex 50), (blockIndex 215), mark50, mark215, template344, [
       (EN.Certificate.SharedKeys.v23961, maskMove548), (EN.Certificate.SharedKeys.v24022,
       maskMove1228)]⟩,
     ⟨(blockIndex 50), (blockIndex 216), mark50, mark216, template344, [
       (EN.Certificate.SharedKeys.v23968, maskMove548), (EN.Certificate.SharedKeys.v24029,
       maskMove1228)]⟩,
     ⟨(blockIndex 50), (blockIndex 217), mark50, mark217, template344, [
       (EN.Certificate.SharedKeys.v23974, maskMove547), (EN.Certificate.SharedKeys.v24035,
       maskMove1228)]⟩,
     ⟨(blockIndex 50), (blockIndex 218), mark50, mark218, template344, [
       (EN.Certificate.SharedKeys.v23975, maskMove547), (EN.Certificate.SharedKeys.v24036,
       maskMove1229)]⟩,
     ⟨(blockIndex 50), (blockIndex 219), mark50, mark219, template345, [
       (EN.Certificate.SharedKeys.v23991, maskMove551), (EN.Certificate.SharedKeys.v24086,
       maskMove1234)]⟩,
     ⟨(blockIndex 50), (blockIndex 220), mark50, mark220, template345, [
       (EN.Certificate.SharedKeys.v24005, maskMove551), (EN.Certificate.SharedKeys.v24090,
       maskMove1234)]⟩,
     ⟨(blockIndex 50), (blockIndex 221), mark50, mark221, template345, [
       (EN.Certificate.SharedKeys.v24006, maskMove551), (EN.Certificate.SharedKeys.v24091,
       maskMove1234)]⟩,
     ⟨(blockIndex 50), (blockIndex 222), mark50, mark222, template345, [
       (EN.Certificate.SharedKeys.v23986, maskMove551), (EN.Certificate.SharedKeys.v24058,
       maskMove1234)]⟩,
     ⟨(blockIndex 50), (blockIndex 223), mark50, mark223, template345, [
       (EN.Certificate.SharedKeys.v24009, maskMove551), (EN.Certificate.SharedKeys.v24093,
       maskMove1234)]⟩,
     ⟨(blockIndex 50), (blockIndex 224), mark50, mark224, template345, [
       (EN.Certificate.SharedKeys.v23994, maskMove552), (EN.Certificate.SharedKeys.v24067,
       maskMove1234)]⟩,
     ⟨(blockIndex 50), (blockIndex 225), mark50, mark225, template345, [
       (EN.Certificate.SharedKeys.v24001, maskMove552), (EN.Certificate.SharedKeys.v24074,
       maskMove1234)]⟩,
     ⟨(blockIndex 50), (blockIndex 226), mark50, mark226, template345, [
       (EN.Certificate.SharedKeys.v24007, maskMove551), (EN.Certificate.SharedKeys.v24080,
       maskMove1234)]⟩,
     ⟨(blockIndex 50), (blockIndex 227), mark50, mark227, template345, [
       (EN.Certificate.SharedKeys.v24008, maskMove551), (EN.Certificate.SharedKeys.v24081,
       maskMove1235)]⟩,
     ⟨(blockIndex 52), (blockIndex 52), mark52, mark52, template328, [
       (EN.Certificate.SharedKeys.v17874, maskMove152), (EN.Certificate.SharedKeys.v21594,
       maskMove819)]⟩] (by checked_rfl)

end Representatives5952

namespace Representatives5984


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 53), mark52, mark53, template328, [
      (EN.Certificate.SharedKeys.v17876, maskMove152), (EN.Certificate.SharedKeys.v21599,
      maskMove816)]⟩,
     ⟨(blockIndex 52), (blockIndex 54), mark52, mark54, template328, [
       (EN.Certificate.SharedKeys.v17878, maskMove152), (EN.Certificate.SharedKeys.v21598,
       maskMove816)]⟩,
     ⟨(blockIndex 52), (blockIndex 55), mark52, mark55, template328, [
       (EN.Certificate.SharedKeys.v17880, maskMove152), (EN.Certificate.SharedKeys.v21599,
       maskMove818)]⟩,
     ⟨(blockIndex 52), (blockIndex 56), mark52, mark56, template329, [
       (EN.Certificate.SharedKeys.v04567, maskMove29)]⟩,
     ⟨(blockIndex 52), (blockIndex 57), mark52, mark57, template330, [
       (EN.Certificate.SharedKeys.v21650, maskMove193), (EN.Certificate.SharedKeys.v22227,
       maskMove845)]⟩,
     ⟨(blockIndex 52), (blockIndex 58), mark52, mark58, template329, [
       (EN.Certificate.SharedKeys.v04573, maskMove30)]⟩,
     ⟨(blockIndex 52), (blockIndex 59), mark52, mark59, template330, [
       (EN.Certificate.SharedKeys.v21644, maskMove194), (EN.Certificate.SharedKeys.v22228,
       maskMove845)]⟩,
     ⟨(blockIndex 52), (blockIndex 60), mark52, mark60, template329, [
       (EN.Certificate.SharedKeys.v04572, maskMove31)]⟩,
     ⟨(blockIndex 52), (blockIndex 61), mark52, mark61, template330, [
       (EN.Certificate.SharedKeys.v21651, maskMove194), (EN.Certificate.SharedKeys.v22229,
       maskMove845)]⟩,
     ⟨(blockIndex 52), (blockIndex 62), mark52, mark62, template329, [
       (EN.Certificate.SharedKeys.v04591, maskMove31)]⟩,
     ⟨(blockIndex 52), (blockIndex 63), mark52, mark63, template330, [
       (EN.Certificate.SharedKeys.v21655, maskMove194), (EN.Certificate.SharedKeys.v22234,
       maskMove845)]⟩,
     ⟨(blockIndex 52), (blockIndex 64), mark52, mark64, template330, [
       (EN.Certificate.SharedKeys.v21652, maskMove194), (EN.Certificate.SharedKeys.v22231,
       maskMove845)]⟩,
     ⟨(blockIndex 52), (blockIndex 65), mark52, mark65, template331, [
       (EN.Certificate.SharedKeys.v21716, maskMove199), (EN.Certificate.SharedKeys.v22282,
       maskMove847)]⟩,
     ⟨(blockIndex 52), (blockIndex 66), mark52, mark66, template331, [
       (EN.Certificate.SharedKeys.v21709, maskMove201), (EN.Certificate.SharedKeys.v22283,
       maskMove847)]⟩,
     ⟨(blockIndex 52), (blockIndex 67), mark52, mark67, template331, [
       (EN.Certificate.SharedKeys.v21717, maskMove201), (EN.Certificate.SharedKeys.v22284,
       maskMove847)]⟩,
     ⟨(blockIndex 52), (blockIndex 68), mark52, mark68, template331, [
       (EN.Certificate.SharedKeys.v21709, maskMove202), (EN.Certificate.SharedKeys.v22272,
       maskMove847)]⟩,
     ⟨(blockIndex 52), (blockIndex 69), mark52, mark69, template331, [
       (EN.Certificate.SharedKeys.v21721, maskMove201), (EN.Certificate.SharedKeys.v22289,
       maskMove847)]⟩,
     ⟨(blockIndex 52), (blockIndex 70), mark52, mark70, template331, [
       (EN.Certificate.SharedKeys.v21718, maskMove201), (EN.Certificate.SharedKeys.v22286,
       maskMove847)]⟩,
     ⟨(blockIndex 52), (blockIndex 71), mark52, mark71, template332, [
       (EN.Certificate.SharedKeys.v22227, maskMove210), (EN.Certificate.SharedKeys.v22810,
       maskMove855)]⟩,
     ⟨(blockIndex 52), (blockIndex 72), mark52, mark72, template332, [
       (EN.Certificate.SharedKeys.v22236, maskMove210), (EN.Certificate.SharedKeys.v22811,
       maskMove856)]⟩,
     ⟨(blockIndex 52), (blockIndex 73), mark52, mark73, template332, [
       (EN.Certificate.SharedKeys.v22237, maskMove210), (EN.Certificate.SharedKeys.v22812,
       maskMove856)]⟩,
     ⟨(blockIndex 52), (blockIndex 74), mark52, mark74, template332, [
       (EN.Certificate.SharedKeys.v22241, maskMove210), (EN.Certificate.SharedKeys.v22818,
       maskMove856)]⟩,
     ⟨(blockIndex 52), (blockIndex 75), mark52, mark75, template332, [
       (EN.Certificate.SharedKeys.v22238, maskMove210), (EN.Certificate.SharedKeys.v22814,
       maskMove856)]⟩,
     ⟨(blockIndex 52), (blockIndex 76), mark52, mark76, template332, [
       (EN.Certificate.SharedKeys.v22239, maskMove210), (EN.Certificate.SharedKeys.v22815,
       maskMove856)]⟩,
     ⟨(blockIndex 52), (blockIndex 77), mark52, mark77, template333, [
       (EN.Certificate.SharedKeys.v22282, maskMove213), (EN.Certificate.SharedKeys.v22852,
       maskMove858)]⟩,
     ⟨(blockIndex 52), (blockIndex 78), mark52, mark78, template333, [
       (EN.Certificate.SharedKeys.v22291, maskMove213), (EN.Certificate.SharedKeys.v22853,
       maskMove859)]⟩,
     ⟨(blockIndex 52), (blockIndex 79), mark52, mark79, template333, [
       (EN.Certificate.SharedKeys.v22292, maskMove213), (EN.Certificate.SharedKeys.v22854,
       maskMove859)]⟩,
     ⟨(blockIndex 52), (blockIndex 80), mark52, mark80, template333, [
       (EN.Certificate.SharedKeys.v22273, maskMove213), (EN.Certificate.SharedKeys.v22844,
       maskMove859)]⟩,
     ⟨(blockIndex 52), (blockIndex 81), mark52, mark81, template333, [
       (EN.Certificate.SharedKeys.v22296, maskMove213), (EN.Certificate.SharedKeys.v22860,
       maskMove859)]⟩,
     ⟨(blockIndex 52), (blockIndex 82), mark52, mark82, template333, [
       (EN.Certificate.SharedKeys.v22293, maskMove213), (EN.Certificate.SharedKeys.v22856,
       maskMove859)]⟩,
     ⟨(blockIndex 52), (blockIndex 83), mark52, mark83, template333, [
       (EN.Certificate.SharedKeys.v22294, maskMove213), (EN.Certificate.SharedKeys.v22857,
       maskMove859)]⟩,
     ⟨(blockIndex 52), (blockIndex 84), mark52, mark84, template334, [
       (EN.Certificate.SharedKeys.v22327, maskMove244), (EN.Certificate.SharedKeys.v22956,
       maskMove888)]⟩] (by checked_rfl)

end Representatives5984

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives6016


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 85), mark52, mark85, template334, [
      (EN.Certificate.SharedKeys.v22328, maskMove245), (EN.Certificate.SharedKeys.v22957,
      maskMove888)]⟩,
     ⟨(blockIndex 52), (blockIndex 86), mark52, mark86, template334, [
       (EN.Certificate.SharedKeys.v22329, maskMove245), (EN.Certificate.SharedKeys.v22958,
       maskMove888)]⟩,
     ⟨(blockIndex 52), (blockIndex 87), mark52, mark87, template334, [
       (EN.Certificate.SharedKeys.v22333, maskMove245), (EN.Certificate.SharedKeys.v22964,
       maskMove888)]⟩,
     ⟨(blockIndex 52), (blockIndex 88), mark52, mark88, template334, [
       (EN.Certificate.SharedKeys.v22330, maskMove245), (EN.Certificate.SharedKeys.v22960,
       maskMove888)]⟩,
     ⟨(blockIndex 52), (blockIndex 89), mark52, mark89, template334, [
       (EN.Certificate.SharedKeys.v22331, maskMove245), (EN.Certificate.SharedKeys.v22961,
       maskMove888)]⟩,
     ⟨(blockIndex 52), (blockIndex 90), mark52, mark90, template335, [
       (EN.Certificate.SharedKeys.v22366, maskMove247), (EN.Certificate.SharedKeys.v23022,
       maskMove891)]⟩,
     ⟨(blockIndex 52), (blockIndex 91), mark52, mark91, template335, [
       (EN.Certificate.SharedKeys.v22367, maskMove248), (EN.Certificate.SharedKeys.v23023,
       maskMove891)]⟩,
     ⟨(blockIndex 52), (blockIndex 92), mark52, mark92, template335, [
       (EN.Certificate.SharedKeys.v22368, maskMove248), (EN.Certificate.SharedKeys.v23024,
       maskMove891)]⟩,
     ⟨(blockIndex 52), (blockIndex 93), mark52, mark93, template335, [
       (EN.Certificate.SharedKeys.v22358, maskMove248), (EN.Certificate.SharedKeys.v23011,
       maskMove891)]⟩,
     ⟨(blockIndex 52), (blockIndex 94), mark52, mark94, template335, [
       (EN.Certificate.SharedKeys.v22372, maskMove248), (EN.Certificate.SharedKeys.v23030,
       maskMove891)]⟩,
     ⟨(blockIndex 52), (blockIndex 95), mark52, mark95, template335, [
       (EN.Certificate.SharedKeys.v22369, maskMove248), (EN.Certificate.SharedKeys.v23026,
       maskMove891)]⟩,
     ⟨(blockIndex 52), (blockIndex 96), mark52, mark96, template335, [
       (EN.Certificate.SharedKeys.v22370, maskMove248), (EN.Certificate.SharedKeys.v23027,
       maskMove891)]⟩,
     ⟨(blockIndex 52), (blockIndex 97), mark52, mark97, template336, [
       (EN.Certificate.SharedKeys.v22956, maskMove255), (EN.Certificate.SharedKeys.v23329,
       maskMove900)]⟩,
     ⟨(blockIndex 52), (blockIndex 98), mark52, mark98, template336, [
       (EN.Certificate.SharedKeys.v22966, maskMove255), (EN.Certificate.SharedKeys.v23330,
       maskMove901)]⟩,
     ⟨(blockIndex 52), (blockIndex 99), mark52, mark99, template336, [
       (EN.Certificate.SharedKeys.v22967, maskMove255), (EN.Certificate.SharedKeys.v23331,
       maskMove901)]⟩,
     ⟨(blockIndex 52), (blockIndex 100), mark52, mark100, template336, [
       (EN.Certificate.SharedKeys.v22971, maskMove255), (EN.Certificate.SharedKeys.v23338,
       maskMove901)]⟩,
     ⟨(blockIndex 52), (blockIndex 101), mark52, mark101, template336, [
       (EN.Certificate.SharedKeys.v22968, maskMove255), (EN.Certificate.SharedKeys.v23333,
       maskMove901)]⟩,
     ⟨(blockIndex 52), (blockIndex 102), mark52, mark102, template336, [
       (EN.Certificate.SharedKeys.v22969, maskMove255), (EN.Certificate.SharedKeys.v23334,
       maskMove901)]⟩,
     ⟨(blockIndex 52), (blockIndex 103), mark52, mark103, template336, [
       (EN.Certificate.SharedKeys.v22970, maskMove255), (EN.Certificate.SharedKeys.v23335,
       maskMove901)]⟩,
     ⟨(blockIndex 52), (blockIndex 104), mark52, mark104, template337, [
       (EN.Certificate.SharedKeys.v23022, maskMove257), (EN.Certificate.SharedKeys.v23380,
       maskMove904)]⟩,
     ⟨(blockIndex 52), (blockIndex 105), mark52, mark105, template337, [
       (EN.Certificate.SharedKeys.v23032, maskMove257), (EN.Certificate.SharedKeys.v23381,
       maskMove905)]⟩,
     ⟨(blockIndex 52), (blockIndex 106), mark52, mark106, template337, [
       (EN.Certificate.SharedKeys.v23033, maskMove257), (EN.Certificate.SharedKeys.v23382,
       maskMove905)]⟩,
     ⟨(blockIndex 52), (blockIndex 107), mark52, mark107, template337, [
       (EN.Certificate.SharedKeys.v23012, maskMove257), (EN.Certificate.SharedKeys.v23371,
       maskMove905)]⟩,
     ⟨(blockIndex 52), (blockIndex 108), mark52, mark108, template337, [
       (EN.Certificate.SharedKeys.v23037, maskMove257), (EN.Certificate.SharedKeys.v23389,
       maskMove905)]⟩,
     ⟨(blockIndex 52), (blockIndex 109), mark52, mark109, template337, [
       (EN.Certificate.SharedKeys.v23034, maskMove257), (EN.Certificate.SharedKeys.v23384,
       maskMove905)]⟩,
     ⟨(blockIndex 52), (blockIndex 110), mark52, mark110, template337, [
       (EN.Certificate.SharedKeys.v23035, maskMove257), (EN.Certificate.SharedKeys.v23385,
       maskMove905)]⟩,
     ⟨(blockIndex 52), (blockIndex 111), mark52, mark111, template337, [
       (EN.Certificate.SharedKeys.v23036, maskMove257), (EN.Certificate.SharedKeys.v23386,
       maskMove905)]⟩,
     ⟨(blockIndex 52), (blockIndex 168), mark52, mark168, template338, [
       (EN.Certificate.SharedKeys.v23527, maskMove483), (EN.Certificate.SharedKeys.v23690,
       maskMove1127)]⟩,
     ⟨(blockIndex 52), (blockIndex 169), mark52, mark169, template338, [
       (EN.Certificate.SharedKeys.v23528, maskMove484), (EN.Certificate.SharedKeys.v23691,
       maskMove1127)]⟩,
     ⟨(blockIndex 52), (blockIndex 171), mark52, mark171, template338, [
       (EN.Certificate.SharedKeys.v23532, maskMove484), (EN.Certificate.SharedKeys.v23696,
       maskMove1127)]⟩,
     ⟨(blockIndex 52), (blockIndex 172), mark52, mark172, template338, [
       (EN.Certificate.SharedKeys.v23529, maskMove484), (EN.Certificate.SharedKeys.v23693,
       maskMove1127)]⟩,
     ⟨(blockIndex 52), (blockIndex 174), mark52, mark174, template339, [
       (EN.Certificate.SharedKeys.v23554, maskMove487), (EN.Certificate.SharedKeys.v23738,
       maskMove1130)]⟩] (by checked_rfl)

end Representatives6016

namespace Representatives6048


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 175), mark52, mark175, template339, [
      (EN.Certificate.SharedKeys.v23555, maskMove488), (EN.Certificate.SharedKeys.v23739,
      maskMove1130)]⟩,
     ⟨(blockIndex 52), (blockIndex 177), mark52, mark177, template339, [
       (EN.Certificate.SharedKeys.v23548, maskMove488), (EN.Certificate.SharedKeys.v23729,
       maskMove1130)]⟩,
     ⟨(blockIndex 52), (blockIndex 178), mark52, mark178, template339, [
       (EN.Certificate.SharedKeys.v23559, maskMove488), (EN.Certificate.SharedKeys.v23744,
       maskMove1130)]⟩,
     ⟨(blockIndex 52), (blockIndex 179), mark52, mark179, template339, [
       (EN.Certificate.SharedKeys.v23556, maskMove488), (EN.Certificate.SharedKeys.v23741,
       maskMove1130)]⟩,
     ⟨(blockIndex 52), (blockIndex 181), mark52, mark181, template340, [
       (EN.Certificate.SharedKeys.v23690, maskMove499), (EN.Certificate.SharedKeys.v23914,
       maskMove1145)]⟩,
     ⟨(blockIndex 52), (blockIndex 182), mark52, mark182, template340, [
       (EN.Certificate.SharedKeys.v23698, maskMove499), (EN.Certificate.SharedKeys.v23915,
       maskMove1146)]⟩,
     ⟨(blockIndex 52), (blockIndex 184), mark52, mark184, template340, [
       (EN.Certificate.SharedKeys.v23702, maskMove499), (EN.Certificate.SharedKeys.v23921,
       maskMove1146)]⟩,
     ⟨(blockIndex 52), (blockIndex 185), mark52, mark185, template340, [
       (EN.Certificate.SharedKeys.v23699, maskMove499), (EN.Certificate.SharedKeys.v23917,
       maskMove1146)]⟩,
     ⟨(blockIndex 52), (blockIndex 186), mark52, mark186, template340, [
       (EN.Certificate.SharedKeys.v23700, maskMove499), (EN.Certificate.SharedKeys.v23918,
       maskMove1146)]⟩,
     ⟨(blockIndex 52), (blockIndex 188), mark52, mark188, template341, [
       (EN.Certificate.SharedKeys.v23738, maskMove504), (EN.Certificate.SharedKeys.v23938,
       maskMove1151)]⟩,
     ⟨(blockIndex 52), (blockIndex 189), mark52, mark189, template341, [
       (EN.Certificate.SharedKeys.v23746, maskMove504), (EN.Certificate.SharedKeys.v23939,
       maskMove1152)]⟩,
     ⟨(blockIndex 52), (blockIndex 191), mark52, mark191, template341, [
       (EN.Certificate.SharedKeys.v23730, maskMove504), (EN.Certificate.SharedKeys.v23933,
       maskMove1152)]⟩,
     ⟨(blockIndex 52), (blockIndex 192), mark52, mark192, template341, [
       (EN.Certificate.SharedKeys.v23750, maskMove504), (EN.Certificate.SharedKeys.v23945,
       maskMove1152)]⟩,
     ⟨(blockIndex 52), (blockIndex 193), mark52, mark193, template341, [
       (EN.Certificate.SharedKeys.v23747, maskMove504), (EN.Certificate.SharedKeys.v23941,
       maskMove1152)]⟩,
     ⟨(blockIndex 52), (blockIndex 194), mark52, mark194, template341, [
       (EN.Certificate.SharedKeys.v23748, maskMove504), (EN.Certificate.SharedKeys.v23942,
       maskMove1152)]⟩,
     ⟨(blockIndex 52), (blockIndex 196), mark52, mark196, template342, [
       (EN.Certificate.SharedKeys.v23777, maskMove533), (EN.Certificate.SharedKeys.v23957,
       maskMove1208)]⟩,
     ⟨(blockIndex 52), (blockIndex 197), mark52, mark197, template342, [
       (EN.Certificate.SharedKeys.v23778, maskMove534), (EN.Certificate.SharedKeys.v23958,
       maskMove1208)]⟩,
     ⟨(blockIndex 52), (blockIndex 199), mark52, mark199, template342, [
       (EN.Certificate.SharedKeys.v23782, maskMove534), (EN.Certificate.SharedKeys.v23964,
       maskMove1208)]⟩,
     ⟨(blockIndex 52), (blockIndex 200), mark52, mark200, template342, [
       (EN.Certificate.SharedKeys.v23779, maskMove534), (EN.Certificate.SharedKeys.v23960,
       maskMove1208)]⟩,
     ⟨(blockIndex 52), (blockIndex 201), mark52, mark201, template342, [
       (EN.Certificate.SharedKeys.v23780, maskMove534), (EN.Certificate.SharedKeys.v23961,
       maskMove1208)]⟩,
     ⟨(blockIndex 52), (blockIndex 203), mark52, mark203, template343, [
       (EN.Certificate.SharedKeys.v23811, maskMove537), (EN.Certificate.SharedKeys.v23990,
       maskMove1213)]⟩,
     ⟨(blockIndex 52), (blockIndex 204), mark52, mark204, template343, [
       (EN.Certificate.SharedKeys.v23812, maskMove538), (EN.Certificate.SharedKeys.v23991,
       maskMove1213)]⟩,
     ⟨(blockIndex 52), (blockIndex 206), mark52, mark206, template343, [
       (EN.Certificate.SharedKeys.v23804, maskMove538), (EN.Certificate.SharedKeys.v23984,
       maskMove1213)]⟩,
     ⟨(blockIndex 52), (blockIndex 207), mark52, mark207, template343, [
       (EN.Certificate.SharedKeys.v23816, maskMove538), (EN.Certificate.SharedKeys.v23997,
       maskMove1213)]⟩,
     ⟨(blockIndex 52), (blockIndex 208), mark52, mark208, template343, [
       (EN.Certificate.SharedKeys.v23813, maskMove538), (EN.Certificate.SharedKeys.v23993,
       maskMove1213)]⟩,
     ⟨(blockIndex 52), (blockIndex 209), mark52, mark209, template343, [
       (EN.Certificate.SharedKeys.v23814, maskMove538), (EN.Certificate.SharedKeys.v23994,
       maskMove1213)]⟩,
     ⟨(blockIndex 52), (blockIndex 211), mark52, mark211, template344, [
       (EN.Certificate.SharedKeys.v23957, maskMove547), (EN.Certificate.SharedKeys.v24040,
       maskMove1228)]⟩,
     ⟨(blockIndex 52), (blockIndex 212), mark52, mark212, template344, [
       (EN.Certificate.SharedKeys.v23966, maskMove547), (EN.Certificate.SharedKeys.v24041,
       maskMove1230)]⟩,
     ⟨(blockIndex 52), (blockIndex 214), mark52, mark214, template344, [
       (EN.Certificate.SharedKeys.v23969, maskMove547), (EN.Certificate.SharedKeys.v24044,
       maskMove1230)]⟩,
     ⟨(blockIndex 52), (blockIndex 215), mark52, mark215, template344, [
       (EN.Certificate.SharedKeys.v23960, maskMove548), (EN.Certificate.SharedKeys.v24021,
       maskMove1228)]⟩,
     ⟨(blockIndex 52), (blockIndex 216), mark52, mark216, template344, [
       (EN.Certificate.SharedKeys.v23967, maskMove547), (EN.Certificate.SharedKeys.v24028,
       maskMove1230)]⟩,
     ⟨(blockIndex 52), (blockIndex 217), mark52, mark217, template344, [
       (EN.Certificate.SharedKeys.v23968, maskMove547), (EN.Certificate.SharedKeys.v24034,
       maskMove1230)]⟩] (by checked_rfl)

end Representatives6048

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives6080


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 219), mark52, mark219, template345, [
      (EN.Certificate.SharedKeys.v23990, maskMove551), (EN.Certificate.SharedKeys.v24085,
      maskMove1234)]⟩,
     ⟨(blockIndex 52), (blockIndex 220), mark52, mark220, template345, [
       (EN.Certificate.SharedKeys.v23999, maskMove551), (EN.Certificate.SharedKeys.v24086,
       maskMove1236)]⟩,
     ⟨(blockIndex 52), (blockIndex 222), mark52, mark222, template345, [
       (EN.Certificate.SharedKeys.v23985, maskMove551), (EN.Certificate.SharedKeys.v24057,
       maskMove1236)]⟩,
     ⟨(blockIndex 52), (blockIndex 223), mark52, mark223, template345, [
       (EN.Certificate.SharedKeys.v24002, maskMove551), (EN.Certificate.SharedKeys.v24089,
       maskMove1236)]⟩,
     ⟨(blockIndex 52), (blockIndex 224), mark52, mark224, template345, [
       (EN.Certificate.SharedKeys.v23993, maskMove552), (EN.Certificate.SharedKeys.v24066,
       maskMove1234)]⟩,
     ⟨(blockIndex 52), (blockIndex 225), mark52, mark225, template345, [
       (EN.Certificate.SharedKeys.v24000, maskMove551), (EN.Certificate.SharedKeys.v24073,
       maskMove1236)]⟩,
     ⟨(blockIndex 52), (blockIndex 226), mark52, mark226, template345, [
       (EN.Certificate.SharedKeys.v24001, maskMove551), (EN.Certificate.SharedKeys.v24079,
       maskMove1236)]⟩,
     ⟨(blockIndex 53), (blockIndex 53), mark53, mark53, template328, [
       (EN.Certificate.SharedKeys.v17886, maskMove152), (EN.Certificate.SharedKeys.v21608,
       maskMove814)]⟩,
     ⟨(blockIndex 53), (blockIndex 54), mark53, mark54, template328, [
       (EN.Certificate.SharedKeys.v17887, maskMove153), (EN.Certificate.SharedKeys.v21606,
       maskMove815)]⟩,
     ⟨(blockIndex 53), (blockIndex 55), mark53, mark55, template328, [
       (EN.Certificate.SharedKeys.v17888, maskMove153), (EN.Certificate.SharedKeys.v21609,
       maskMove815)]⟩,
     ⟨(blockIndex 53), (blockIndex 56), mark53, mark56, template329, [
       (EN.Certificate.SharedKeys.v04585, maskMove29)]⟩,
     ⟨(blockIndex 53), (blockIndex 57), mark53, mark57, template330, [
       (EN.Certificate.SharedKeys.v21654, maskMove193), (EN.Certificate.SharedKeys.v22242,
       maskMove845)]⟩,
     ⟨(blockIndex 53), (blockIndex 58), mark53, mark58, template329, [
       (EN.Certificate.SharedKeys.v04615, maskMove28)]⟩,
     ⟨(blockIndex 53), (blockIndex 59), mark53, mark59, template330, [
       (EN.Certificate.SharedKeys.v21648, maskMove193), (EN.Certificate.SharedKeys.v22249,
       maskMove845)]⟩,
     ⟨(blockIndex 53), (blockIndex 60), mark53, mark60, template329, [
       (EN.Certificate.SharedKeys.v04614, maskMove29)]⟩,
     ⟨(blockIndex 53), (blockIndex 61), mark53, mark61, template330, [
       (EN.Certificate.SharedKeys.v21659, maskMove193), (EN.Certificate.SharedKeys.v22255,
       maskMove845)]⟩,
     ⟨(blockIndex 53), (blockIndex 62), mark53, mark62, template329, [
       (EN.Certificate.SharedKeys.v04632, maskMove29)]⟩,
     ⟨(blockIndex 53), (blockIndex 63), mark53, mark63, template330, [
       (EN.Certificate.SharedKeys.v21665, maskMove193), (EN.Certificate.SharedKeys.v22270,
       maskMove845)]⟩,
     ⟨(blockIndex 53), (blockIndex 64), mark53, mark64, template330, [
       (EN.Certificate.SharedKeys.v21662, maskMove193), (EN.Certificate.SharedKeys.v22264,
       maskMove845)]⟩,
     ⟨(blockIndex 53), (blockIndex 65), mark53, mark65, template331, [
       (EN.Certificate.SharedKeys.v21720, maskMove199), (EN.Certificate.SharedKeys.v22297,
       maskMove847)]⟩,
     ⟨(blockIndex 53), (blockIndex 66), mark53, mark66, template331, [
       (EN.Certificate.SharedKeys.v21714, maskMove199), (EN.Certificate.SharedKeys.v22304,
       maskMove847)]⟩,
     ⟨(blockIndex 53), (blockIndex 67), mark53, mark67, template331, [
       (EN.Certificate.SharedKeys.v21725, maskMove199), (EN.Certificate.SharedKeys.v22310,
       maskMove847)]⟩,
     ⟨(blockIndex 53), (blockIndex 68), mark53, mark68, template331, [
       (EN.Certificate.SharedKeys.v21714, maskMove200), (EN.Certificate.SharedKeys.v22280,
       maskMove847)]⟩,
     ⟨(blockIndex 53), (blockIndex 69), mark53, mark69, template331, [
       (EN.Certificate.SharedKeys.v21731, maskMove199), (EN.Certificate.SharedKeys.v22325,
       maskMove847)]⟩,
     ⟨(blockIndex 53), (blockIndex 70), mark53, mark70, template331, [
       (EN.Certificate.SharedKeys.v21728, maskMove199), (EN.Certificate.SharedKeys.v22319,
       maskMove847)]⟩,
     ⟨(blockIndex 53), (blockIndex 71), mark53, mark71, template332, [
       (EN.Certificate.SharedKeys.v22233, maskMove210), (EN.Certificate.SharedKeys.v22817,
       maskMove855)]⟩,
     ⟨(blockIndex 53), (blockIndex 72), mark53, mark72, template332, [
       (EN.Certificate.SharedKeys.v22248, maskMove210), (EN.Certificate.SharedKeys.v22824,
       maskMove855)]⟩,
     ⟨(blockIndex 53), (blockIndex 73), mark53, mark73, template332, [
       (EN.Certificate.SharedKeys.v22254, maskMove210), (EN.Certificate.SharedKeys.v22829,
       maskMove855)]⟩,
     ⟨(blockIndex 53), (blockIndex 74), mark53, mark74, template332, [
       (EN.Certificate.SharedKeys.v22268, maskMove210), (EN.Certificate.SharedKeys.v22841,
       maskMove855)]⟩,
     ⟨(blockIndex 53), (blockIndex 75), mark53, mark75, template332, [
       (EN.Certificate.SharedKeys.v22259, maskMove210), (EN.Certificate.SharedKeys.v22834,
       maskMove855)]⟩,
     ⟨(blockIndex 53), (blockIndex 76), mark53, mark76, template332, [
       (EN.Certificate.SharedKeys.v22263, maskMove210), (EN.Certificate.SharedKeys.v22838,
       maskMove855)]⟩,
     ⟨(blockIndex 53), (blockIndex 77), mark53, mark77, template333, [
       (EN.Certificate.SharedKeys.v22288, maskMove213), (EN.Certificate.SharedKeys.v22859,
       maskMove858)]⟩] (by checked_rfl)

end Representatives6080

namespace Representatives6112


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 78), mark53, mark78, template333, [
      (EN.Certificate.SharedKeys.v22303, maskMove213), (EN.Certificate.SharedKeys.v22866,
      maskMove858)]⟩,
     ⟨(blockIndex 53), (blockIndex 79), mark53, mark79, template333, [
       (EN.Certificate.SharedKeys.v22309, maskMove213), (EN.Certificate.SharedKeys.v22871,
       maskMove858)]⟩,
     ⟨(blockIndex 53), (blockIndex 80), mark53, mark80, template333, [
       (EN.Certificate.SharedKeys.v22279, maskMove213), (EN.Certificate.SharedKeys.v22850,
       maskMove858)]⟩,
     ⟨(blockIndex 53), (blockIndex 81), mark53, mark81, template333, [
       (EN.Certificate.SharedKeys.v22323, maskMove213), (EN.Certificate.SharedKeys.v22883,
       maskMove858)]⟩,
     ⟨(blockIndex 53), (blockIndex 82), mark53, mark82, template333, [
       (EN.Certificate.SharedKeys.v22314, maskMove213), (EN.Certificate.SharedKeys.v22876,
       maskMove858)]⟩,
     ⟨(blockIndex 53), (blockIndex 83), mark53, mark83, template333, [
       (EN.Certificate.SharedKeys.v22318, maskMove213), (EN.Certificate.SharedKeys.v22880,
       maskMove858)]⟩,
     ⟨(blockIndex 53), (blockIndex 84), mark53, mark84, template334, [
       (EN.Certificate.SharedKeys.v22332, maskMove244), (EN.Certificate.SharedKeys.v22973,
       maskMove888)]⟩,
     ⟨(blockIndex 53), (blockIndex 85), mark53, mark85, template334, [
       (EN.Certificate.SharedKeys.v22339, maskMove244), (EN.Certificate.SharedKeys.v22981,
       maskMove888)]⟩,
     ⟨(blockIndex 53), (blockIndex 86), mark53, mark86, template334, [
       (EN.Certificate.SharedKeys.v22344, maskMove244), (EN.Certificate.SharedKeys.v22988,
       maskMove888)]⟩,
     ⟨(blockIndex 53), (blockIndex 87), mark53, mark87, template334, [
       (EN.Certificate.SharedKeys.v22353, maskMove244), (EN.Certificate.SharedKeys.v23009,
       maskMove888)]⟩,
     ⟨(blockIndex 53), (blockIndex 88), mark53, mark88, template334, [
       (EN.Certificate.SharedKeys.v22348, maskMove244), (EN.Certificate.SharedKeys.v22999,
       maskMove888)]⟩,
     ⟨(blockIndex 53), (blockIndex 89), mark53, mark89, template334, [
       (EN.Certificate.SharedKeys.v22351, maskMove244), (EN.Certificate.SharedKeys.v23003,
       maskMove888)]⟩,
     ⟨(blockIndex 53), (blockIndex 90), mark53, mark90, template335, [
       (EN.Certificate.SharedKeys.v22371, maskMove247), (EN.Certificate.SharedKeys.v23039,
       maskMove891)]⟩,
     ⟨(blockIndex 53), (blockIndex 91), mark53, mark91, template335, [
       (EN.Certificate.SharedKeys.v22378, maskMove247), (EN.Certificate.SharedKeys.v23047,
       maskMove891)]⟩,
     ⟨(blockIndex 53), (blockIndex 92), mark53, mark92, template335, [
       (EN.Certificate.SharedKeys.v22383, maskMove247), (EN.Certificate.SharedKeys.v23054,
       maskMove891)]⟩,
     ⟨(blockIndex 53), (blockIndex 93), mark53, mark93, template335, [
       (EN.Certificate.SharedKeys.v22363, maskMove247), (EN.Certificate.SharedKeys.v23020,
       maskMove891)]⟩,
     ⟨(blockIndex 53), (blockIndex 94), mark53, mark94, template335, [
       (EN.Certificate.SharedKeys.v22392, maskMove247), (EN.Certificate.SharedKeys.v23075,
       maskMove891)]⟩,
     ⟨(blockIndex 53), (blockIndex 95), mark53, mark95, template335, [
       (EN.Certificate.SharedKeys.v22387, maskMove247), (EN.Certificate.SharedKeys.v23065,
       maskMove891)]⟩,
     ⟨(blockIndex 53), (blockIndex 96), mark53, mark96, template335, [
       (EN.Certificate.SharedKeys.v22390, maskMove247), (EN.Certificate.SharedKeys.v23069,
       maskMove891)]⟩,
     ⟨(blockIndex 53), (blockIndex 97), mark53, mark97, template336, [
       (EN.Certificate.SharedKeys.v22962, maskMove255), (EN.Certificate.SharedKeys.v23337,
       maskMove900)]⟩,
     ⟨(blockIndex 53), (blockIndex 98), mark53, mark98, template336, [
       (EN.Certificate.SharedKeys.v22979, maskMove255), (EN.Certificate.SharedKeys.v23345,
       maskMove900)]⟩,
     ⟨(blockIndex 53), (blockIndex 99), mark53, mark99, template336, [
       (EN.Certificate.SharedKeys.v22986, maskMove255), (EN.Certificate.SharedKeys.v23351,
       maskMove900)]⟩,
     ⟨(blockIndex 53), (blockIndex 100), mark53, mark100, template336, [
       (EN.Certificate.SharedKeys.v23004, maskMove255), (EN.Certificate.SharedKeys.v23368,
       maskMove900)]⟩,
     ⟨(blockIndex 53), (blockIndex 101), mark53, mark101, template336, [
       (EN.Certificate.SharedKeys.v22992, maskMove255), (EN.Certificate.SharedKeys.v23357,
       maskMove900)]⟩,
     ⟨(blockIndex 53), (blockIndex 102), mark53, mark102, template336, [
       (EN.Certificate.SharedKeys.v22997, maskMove255), (EN.Certificate.SharedKeys.v23362,
       maskMove900)]⟩,
     ⟨(blockIndex 53), (blockIndex 103), mark53, mark103, template336, [
       (EN.Certificate.SharedKeys.v23001, maskMove255), (EN.Certificate.SharedKeys.v23365,
       maskMove900)]⟩,
     ⟨(blockIndex 53), (blockIndex 104), mark53, mark104, template337, [
       (EN.Certificate.SharedKeys.v23028, maskMove257), (EN.Certificate.SharedKeys.v23388,
       maskMove904)]⟩,
     ⟨(blockIndex 53), (blockIndex 105), mark53, mark105, template337, [
       (EN.Certificate.SharedKeys.v23045, maskMove257), (EN.Certificate.SharedKeys.v23396,
       maskMove904)]⟩,
     ⟨(blockIndex 53), (blockIndex 106), mark53, mark106, template337, [
       (EN.Certificate.SharedKeys.v23052, maskMove257), (EN.Certificate.SharedKeys.v23402,
       maskMove904)]⟩,
     ⟨(blockIndex 53), (blockIndex 107), mark53, mark107, template337, [
       (EN.Certificate.SharedKeys.v23018, maskMove257), (EN.Certificate.SharedKeys.v23378,
       maskMove904)]⟩,
     ⟨(blockIndex 53), (blockIndex 108), mark53, mark108, template337, [
       (EN.Certificate.SharedKeys.v23070, maskMove257), (EN.Certificate.SharedKeys.v23419,
       maskMove904)]⟩,
     ⟨(blockIndex 53), (blockIndex 109), mark53, mark109, template337, [
       (EN.Certificate.SharedKeys.v23058, maskMove257), (EN.Certificate.SharedKeys.v23408,
       maskMove904)]⟩] (by checked_rfl)

end Representatives6112

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives6144


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 110), mark53, mark110, template337, [
      (EN.Certificate.SharedKeys.v23063, maskMove257), (EN.Certificate.SharedKeys.v23413,
      maskMove904)]⟩,
     ⟨(blockIndex 53), (blockIndex 111), mark53, mark111, template337, [
       (EN.Certificate.SharedKeys.v23067, maskMove257), (EN.Certificate.SharedKeys.v23416,
       maskMove904)]⟩,
     ⟨(blockIndex 53), (blockIndex 168), mark53, mark168, template338, [
       (EN.Certificate.SharedKeys.v23531, maskMove483), (EN.Certificate.SharedKeys.v23703,
       maskMove1127)]⟩,
     ⟨(blockIndex 53), (blockIndex 169), mark53, mark169, template338, [
       (EN.Certificate.SharedKeys.v23538, maskMove483), (EN.Certificate.SharedKeys.v23711,
       maskMove1127)]⟩,
     ⟨(blockIndex 53), (blockIndex 171), mark53, mark171, template338, [
       (EN.Certificate.SharedKeys.v23545, maskMove483), (EN.Certificate.SharedKeys.v23727,
       maskMove1127)]⟩,
     ⟨(blockIndex 53), (blockIndex 172), mark53, mark172, template338, [
       (EN.Certificate.SharedKeys.v23542, maskMove483), (EN.Certificate.SharedKeys.v23721,
       maskMove1127)]⟩,
     ⟨(blockIndex 53), (blockIndex 174), mark53, mark174, template339, [
       (EN.Certificate.SharedKeys.v23558, maskMove487), (EN.Certificate.SharedKeys.v23751,
       maskMove1130)]⟩,
     ⟨(blockIndex 53), (blockIndex 175), mark53, mark175, template339, [
       (EN.Certificate.SharedKeys.v23565, maskMove487), (EN.Certificate.SharedKeys.v23759,
       maskMove1130)]⟩,
     ⟨(blockIndex 53), (blockIndex 177), mark53, mark177, template339, [
       (EN.Certificate.SharedKeys.v23552, maskMove487), (EN.Certificate.SharedKeys.v23736,
       maskMove1130)]⟩,
     ⟨(blockIndex 53), (blockIndex 178), mark53, mark178, template339, [
       (EN.Certificate.SharedKeys.v23572, maskMove487), (EN.Certificate.SharedKeys.v23775,
       maskMove1130)]⟩,
     ⟨(blockIndex 53), (blockIndex 179), mark53, mark179, template339, [
       (EN.Certificate.SharedKeys.v23569, maskMove487), (EN.Certificate.SharedKeys.v23769,
       maskMove1130)]⟩,
     ⟨(blockIndex 53), (blockIndex 181), mark53, mark181, template340, [
       (EN.Certificate.SharedKeys.v23695, maskMove499), (EN.Certificate.SharedKeys.v23920,
       maskMove1145)]⟩,
     ⟨(blockIndex 53), (blockIndex 182), mark53, mark182, template340, [
       (EN.Certificate.SharedKeys.v23710, maskMove499), (EN.Certificate.SharedKeys.v23927,
       maskMove1145)]⟩,
     ⟨(blockIndex 53), (blockIndex 184), mark53, mark184, template340, [
       (EN.Certificate.SharedKeys.v23725, maskMove499), (EN.Certificate.SharedKeys.v23930,
       maskMove1145)]⟩,
     ⟨(blockIndex 53), (blockIndex 185), mark53, mark185, template340, [
       (EN.Certificate.SharedKeys.v23715, maskMove499), (EN.Certificate.SharedKeys.v23920,
       maskMove1147)]⟩,
     ⟨(blockIndex 53), (blockIndex 186), mark53, mark186, template340, [
       (EN.Certificate.SharedKeys.v23720, maskMove499), (EN.Certificate.SharedKeys.v23927,
       maskMove1147)]⟩,
     ⟨(blockIndex 53), (blockIndex 188), mark53, mark188, template341, [
       (EN.Certificate.SharedKeys.v23743, maskMove504), (EN.Certificate.SharedKeys.v23944,
       maskMove1151)]⟩,
     ⟨(blockIndex 53), (blockIndex 189), mark53, mark189, template341, [
       (EN.Certificate.SharedKeys.v23758, maskMove504), (EN.Certificate.SharedKeys.v23951,
       maskMove1151)]⟩,
     ⟨(blockIndex 53), (blockIndex 191), mark53, mark191, template341, [
       (EN.Certificate.SharedKeys.v23735, maskMove504), (EN.Certificate.SharedKeys.v23936,
       maskMove1151)]⟩,
     ⟨(blockIndex 53), (blockIndex 192), mark53, mark192, template341, [
       (EN.Certificate.SharedKeys.v23773, maskMove504), (EN.Certificate.SharedKeys.v23954,
       maskMove1151)]⟩,
     ⟨(blockIndex 53), (blockIndex 193), mark53, mark193, template341, [
       (EN.Certificate.SharedKeys.v23763, maskMove504), (EN.Certificate.SharedKeys.v23944,
       maskMove1153)]⟩,
     ⟨(blockIndex 53), (blockIndex 194), mark53, mark194, template341, [
       (EN.Certificate.SharedKeys.v23768, maskMove504), (EN.Certificate.SharedKeys.v23951,
       maskMove1153)]⟩,
     ⟨(blockIndex 53), (blockIndex 196), mark53, mark196, template342, [
       (EN.Certificate.SharedKeys.v23781, maskMove533), (EN.Certificate.SharedKeys.v23971,
       maskMove1208)]⟩,
     ⟨(blockIndex 53), (blockIndex 197), mark53, mark197, template342, [
       (EN.Certificate.SharedKeys.v23789, maskMove533), (EN.Certificate.SharedKeys.v23978,
       maskMove1208)]⟩,
     ⟨(blockIndex 53), (blockIndex 199), mark53, mark199, template342, [
       (EN.Certificate.SharedKeys.v23799, maskMove533), (EN.Certificate.SharedKeys.v23982,
       maskMove1208)]⟩,
     ⟨(blockIndex 53), (blockIndex 200), mark53, mark200, template342, [
       (EN.Certificate.SharedKeys.v23793, maskMove533), (EN.Certificate.SharedKeys.v23971,
       maskMove1209)]⟩,
     ⟨(blockIndex 53), (blockIndex 201), mark53, mark201, template342, [
       (EN.Certificate.SharedKeys.v23797, maskMove533), (EN.Certificate.SharedKeys.v23978,
       maskMove1209)]⟩,
     ⟨(blockIndex 53), (blockIndex 203), mark53, mark203, template343, [
       (EN.Certificate.SharedKeys.v23815, maskMove537), (EN.Certificate.SharedKeys.v24004,
       maskMove1213)]⟩,
     ⟨(blockIndex 53), (blockIndex 204), mark53, mark204, template343, [
       (EN.Certificate.SharedKeys.v23823, maskMove537), (EN.Certificate.SharedKeys.v24011,
       maskMove1213)]⟩,
     ⟨(blockIndex 53), (blockIndex 206), mark53, mark206, template343, [
       (EN.Certificate.SharedKeys.v23808, maskMove537), (EN.Certificate.SharedKeys.v23988,
       maskMove1213)]⟩,
     ⟨(blockIndex 53), (blockIndex 207), mark53, mark207, template343, [
       (EN.Certificate.SharedKeys.v23833, maskMove537), (EN.Certificate.SharedKeys.v24015,
       maskMove1213)]⟩,
     ⟨(blockIndex 53), (blockIndex 208), mark53, mark208, template343, [
       (EN.Certificate.SharedKeys.v23827, maskMove537), (EN.Certificate.SharedKeys.v24004,
       maskMove1214)]⟩] (by checked_rfl)

end Representatives6144

namespace Representatives6176


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 209), mark53, mark209, template343, [
      (EN.Certificate.SharedKeys.v23831, maskMove537), (EN.Certificate.SharedKeys.v24011,
      maskMove1214)]⟩,
     ⟨(blockIndex 53), (blockIndex 211), mark53, mark211, template344, [
       (EN.Certificate.SharedKeys.v23962, maskMove547), (EN.Certificate.SharedKeys.v24043,
       maskMove1228)]⟩,
     ⟨(blockIndex 53), (blockIndex 212), mark53, mark212, template344, [
       (EN.Certificate.SharedKeys.v23976, maskMove547), (EN.Certificate.SharedKeys.v24048,
       maskMove1228)]⟩,
     ⟨(blockIndex 53), (blockIndex 214), mark53, mark214, template344, [
       (EN.Certificate.SharedKeys.v23979, maskMove547), (EN.Certificate.SharedKeys.v24051,
       maskMove1228)]⟩,
     ⟨(blockIndex 53), (blockIndex 215), mark53, mark215, template344, [
       (EN.Certificate.SharedKeys.v23963, maskMove548), (EN.Certificate.SharedKeys.v24024,
       maskMove1228)]⟩,
     ⟨(blockIndex 53), (blockIndex 216), mark53, mark216, template344, [
       (EN.Certificate.SharedKeys.v23970, maskMove548), (EN.Certificate.SharedKeys.v24031,
       maskMove1228)]⟩,
     ⟨(blockIndex 53), (blockIndex 217), mark53, mark217, template344, [
       (EN.Certificate.SharedKeys.v23977, maskMove548), (EN.Certificate.SharedKeys.v24038,
       maskMove1228)]⟩,
     ⟨(blockIndex 53), (blockIndex 219), mark53, mark219, template345, [
       (EN.Certificate.SharedKeys.v23995, maskMove551), (EN.Certificate.SharedKeys.v24088,
       maskMove1234)]⟩,
     ⟨(blockIndex 53), (blockIndex 220), mark53, mark220, template345, [
       (EN.Certificate.SharedKeys.v24009, maskMove551), (EN.Certificate.SharedKeys.v24093,
       maskMove1234)]⟩,
     ⟨(blockIndex 53), (blockIndex 222), mark53, mark222, template345, [
       (EN.Certificate.SharedKeys.v23987, maskMove551), (EN.Certificate.SharedKeys.v24060,
       maskMove1234)]⟩,
     ⟨(blockIndex 53), (blockIndex 223), mark53, mark223, template345, [
       (EN.Certificate.SharedKeys.v24012, maskMove551), (EN.Certificate.SharedKeys.v24096,
       maskMove1234)]⟩,
     ⟨(blockIndex 53), (blockIndex 224), mark53, mark224, template345, [
       (EN.Certificate.SharedKeys.v23996, maskMove552), (EN.Certificate.SharedKeys.v24069,
       maskMove1234)]⟩,
     ⟨(blockIndex 53), (blockIndex 225), mark53, mark225, template345, [
       (EN.Certificate.SharedKeys.v24003, maskMove552), (EN.Certificate.SharedKeys.v24076,
       maskMove1234)]⟩,
     ⟨(blockIndex 53), (blockIndex 226), mark53, mark226, template345, [
       (EN.Certificate.SharedKeys.v24010, maskMove552), (EN.Certificate.SharedKeys.v24083,
       maskMove1234)]⟩,
     ⟨(blockIndex 54), (blockIndex 54), mark54, mark54, template328, [
       (EN.Certificate.SharedKeys.v17890, maskMove152), (EN.Certificate.SharedKeys.v21605,
       maskMove814)]⟩,
     ⟨(blockIndex 54), (blockIndex 55), mark54, mark55, template328, [
       (EN.Certificate.SharedKeys.v17892, maskMove152), (EN.Certificate.SharedKeys.v21607,
       maskMove814)]⟩,
     ⟨(blockIndex 54), (blockIndex 56), mark54, mark56, template329, [
       (EN.Certificate.SharedKeys.v04579, maskMove29)]⟩,
     ⟨(blockIndex 54), (blockIndex 57), mark54, mark57, template330, [
       (EN.Certificate.SharedKeys.v21653, maskMove193), (EN.Certificate.SharedKeys.v22240,
       maskMove845)]⟩,
     ⟨(blockIndex 54), (blockIndex 58), mark54, mark58, template329, [
       (EN.Certificate.SharedKeys.v04609, maskMove28)]⟩,
     ⟨(blockIndex 54), (blockIndex 59), mark54, mark59, template330, [
       (EN.Certificate.SharedKeys.v21647, maskMove193), (EN.Certificate.SharedKeys.v22247,
       maskMove845)]⟩,
     ⟨(blockIndex 54), (blockIndex 60), mark54, mark60, template329, [
       (EN.Certificate.SharedKeys.v04608, maskMove29)]⟩,
     ⟨(blockIndex 54), (blockIndex 61), mark54, mark61, template330, [
       (EN.Certificate.SharedKeys.v21658, maskMove193), (EN.Certificate.SharedKeys.v22253,
       maskMove845)]⟩,
     ⟨(blockIndex 54), (blockIndex 62), mark54, mark62, template329, [
       (EN.Certificate.SharedKeys.v04626, maskMove29)]⟩,
     ⟨(blockIndex 54), (blockIndex 63), mark54, mark63, template330, [
       (EN.Certificate.SharedKeys.v21664, maskMove193), (EN.Certificate.SharedKeys.v22267,
       maskMove845)]⟩,
     ⟨(blockIndex 54), (blockIndex 64), mark54, mark64, template330, [
       (EN.Certificate.SharedKeys.v21661, maskMove193), (EN.Certificate.SharedKeys.v22262,
       maskMove845)]⟩,
     ⟨(blockIndex 54), (blockIndex 65), mark54, mark65, template331, [
       (EN.Certificate.SharedKeys.v21719, maskMove199), (EN.Certificate.SharedKeys.v22295,
       maskMove847)]⟩,
     ⟨(blockIndex 54), (blockIndex 66), mark54, mark66, template331, [
       (EN.Certificate.SharedKeys.v21713, maskMove199), (EN.Certificate.SharedKeys.v22302,
       maskMove847)]⟩,
     ⟨(blockIndex 54), (blockIndex 67), mark54, mark67, template331, [
       (EN.Certificate.SharedKeys.v21724, maskMove199), (EN.Certificate.SharedKeys.v22308,
       maskMove847)]⟩,
     ⟨(blockIndex 54), (blockIndex 68), mark54, mark68, template331, [
       (EN.Certificate.SharedKeys.v21713, maskMove200), (EN.Certificate.SharedKeys.v22278,
       maskMove847)]⟩,
     ⟨(blockIndex 54), (blockIndex 69), mark54, mark69, template331, [
       (EN.Certificate.SharedKeys.v21730, maskMove199), (EN.Certificate.SharedKeys.v22322,
       maskMove847)]⟩,
     ⟨(blockIndex 54), (blockIndex 70), mark54, mark70, template331, [
       (EN.Certificate.SharedKeys.v21727, maskMove199), (EN.Certificate.SharedKeys.v22317,
       maskMove847)]⟩,
     ⟨(blockIndex 54), (blockIndex 71), mark54, mark71, template332, [
       (EN.Certificate.SharedKeys.v22232, maskMove210), (EN.Certificate.SharedKeys.v22816,
       maskMove855)]⟩] (by checked_rfl)

end Representatives6176

end EN.Certificate.ReplayFlagActions.Block313
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock313.B0020 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives6208


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 72), mark54, mark72, template332, [
      (EN.Certificate.SharedKeys.v22247, maskMove210), (EN.Certificate.SharedKeys.v22823,
      maskMove855)]⟩,
     ⟨(blockIndex 54), (blockIndex 73), mark54, mark73, template332, [
       (EN.Certificate.SharedKeys.v22253, maskMove210), (EN.Certificate.SharedKeys.v22828,
       maskMove855)]⟩,
     ⟨(blockIndex 54), (blockIndex 74), mark54, mark74, template332, [
       (EN.Certificate.SharedKeys.v22266, maskMove210), (EN.Certificate.SharedKeys.v22840,
       maskMove855)]⟩,
     ⟨(blockIndex 54), (blockIndex 75), mark54, mark75, template332, [
       (EN.Certificate.SharedKeys.v22258, maskMove210), (EN.Certificate.SharedKeys.v22833,
       maskMove855)]⟩,
     ⟨(blockIndex 54), (blockIndex 76), mark54, mark76, template332, [
       (EN.Certificate.SharedKeys.v22262, maskMove210), (EN.Certificate.SharedKeys.v22837,
       maskMove855)]⟩,
     ⟨(blockIndex 54), (blockIndex 77), mark54, mark77, template333, [
       (EN.Certificate.SharedKeys.v22287, maskMove213), (EN.Certificate.SharedKeys.v22858,
       maskMove858)]⟩,
     ⟨(blockIndex 54), (blockIndex 78), mark54, mark78, template333, [
       (EN.Certificate.SharedKeys.v22302, maskMove213), (EN.Certificate.SharedKeys.v22865,
       maskMove858)]⟩,
     ⟨(blockIndex 54), (blockIndex 79), mark54, mark79, template333, [
       (EN.Certificate.SharedKeys.v22308, maskMove213), (EN.Certificate.SharedKeys.v22870,
       maskMove858)]⟩,
     ⟨(blockIndex 54), (blockIndex 80), mark54, mark80, template333, [
       (EN.Certificate.SharedKeys.v22278, maskMove213), (EN.Certificate.SharedKeys.v22849,
       maskMove858)]⟩,
     ⟨(blockIndex 54), (blockIndex 81), mark54, mark81, template333, [
       (EN.Certificate.SharedKeys.v22321, maskMove213), (EN.Certificate.SharedKeys.v22882,
       maskMove858)]⟩,
     ⟨(blockIndex 54), (blockIndex 82), mark54, mark82, template333, [
       (EN.Certificate.SharedKeys.v22313, maskMove213), (EN.Certificate.SharedKeys.v22875,
       maskMove858)]⟩,
     ⟨(blockIndex 54), (blockIndex 83), mark54, mark83, template333, [
       (EN.Certificate.SharedKeys.v22317, maskMove213), (EN.Certificate.SharedKeys.v22879,
       maskMove858)]⟩,
     ⟨(blockIndex 54), (blockIndex 84), mark54, mark84, template334, [
       (EN.Certificate.SharedKeys.v22334, maskMove244), (EN.Certificate.SharedKeys.v22972,
       maskMove888)]⟩,
     ⟨(blockIndex 54), (blockIndex 85), mark54, mark85, template334, [
       (EN.Certificate.SharedKeys.v22340, maskMove244), (EN.Certificate.SharedKeys.v22980,
       maskMove888)]⟩,
     ⟨(blockIndex 54), (blockIndex 86), mark54, mark86, template334, [
       (EN.Certificate.SharedKeys.v22345, maskMove244), (EN.Certificate.SharedKeys.v22987,
       maskMove888)]⟩,
     ⟨(blockIndex 54), (blockIndex 87), mark54, mark87, template334, [
       (EN.Certificate.SharedKeys.v22355, maskMove244), (EN.Certificate.SharedKeys.v23008,
       maskMove888)]⟩,
     ⟨(blockIndex 54), (blockIndex 88), mark54, mark88, template334, [
       (EN.Certificate.SharedKeys.v22349, maskMove244), (EN.Certificate.SharedKeys.v22998,
       maskMove888)]⟩,
     ⟨(blockIndex 54), (blockIndex 89), mark54, mark89, template334, [
       (EN.Certificate.SharedKeys.v22352, maskMove244), (EN.Certificate.SharedKeys.v23002,
       maskMove888)]⟩,
     ⟨(blockIndex 54), (blockIndex 90), mark54, mark90, template335, [
       (EN.Certificate.SharedKeys.v22373, maskMove247), (EN.Certificate.SharedKeys.v23038,
       maskMove891)]⟩,
     ⟨(blockIndex 54), (blockIndex 91), mark54, mark91, template335, [
       (EN.Certificate.SharedKeys.v22379, maskMove247), (EN.Certificate.SharedKeys.v23046,
       maskMove891)]⟩,
     ⟨(blockIndex 54), (blockIndex 92), mark54, mark92, template335, [
       (EN.Certificate.SharedKeys.v22384, maskMove247), (EN.Certificate.SharedKeys.v23053,
       maskMove891)]⟩,
     ⟨(blockIndex 54), (blockIndex 93), mark54, mark93, template335, [
       (EN.Certificate.SharedKeys.v22364, maskMove247), (EN.Certificate.SharedKeys.v23019,
       maskMove891)]⟩,
     ⟨(blockIndex 54), (blockIndex 94), mark54, mark94, template335, [
       (EN.Certificate.SharedKeys.v22394, maskMove247), (EN.Certificate.SharedKeys.v23074,
       maskMove891)]⟩,
     ⟨(blockIndex 54), (blockIndex 95), mark54, mark95, template335, [
       (EN.Certificate.SharedKeys.v22388, maskMove247), (EN.Certificate.SharedKeys.v23064,
       maskMove891)]⟩,
     ⟨(blockIndex 54), (blockIndex 96), mark54, mark96, template335, [
       (EN.Certificate.SharedKeys.v22391, maskMove247), (EN.Certificate.SharedKeys.v23068,
       maskMove891)]⟩,
     ⟨(blockIndex 54), (blockIndex 97), mark54, mark97, template336, [
       (EN.Certificate.SharedKeys.v22963, maskMove255), (EN.Certificate.SharedKeys.v23336,
       maskMove900)]⟩,
     ⟨(blockIndex 54), (blockIndex 98), mark54, mark98, template336, [
       (EN.Certificate.SharedKeys.v22980, maskMove255), (EN.Certificate.SharedKeys.v23344,
       maskMove900)]⟩,
     ⟨(blockIndex 54), (blockIndex 99), mark54, mark99, template336, [
       (EN.Certificate.SharedKeys.v22987, maskMove255), (EN.Certificate.SharedKeys.v23350,
       maskMove900)]⟩,
     ⟨(blockIndex 54), (blockIndex 100), mark54, mark100, template336, [
       (EN.Certificate.SharedKeys.v23005, maskMove255), (EN.Certificate.SharedKeys.v23367,
       maskMove900)]⟩,
     ⟨(blockIndex 54), (blockIndex 101), mark54, mark101, template336, [
       (EN.Certificate.SharedKeys.v22993, maskMove255), (EN.Certificate.SharedKeys.v23356,
       maskMove900)]⟩,
     ⟨(blockIndex 54), (blockIndex 102), mark54, mark102, template336, [
       (EN.Certificate.SharedKeys.v22998, maskMove255), (EN.Certificate.SharedKeys.v23361,
       maskMove900)]⟩,
     ⟨(blockIndex 54), (blockIndex 103), mark54, mark103, template336, [
       (EN.Certificate.SharedKeys.v23002, maskMove255), (EN.Certificate.SharedKeys.v23364,
       maskMove900)]⟩] (by checked_rfl)

end Representatives6208

namespace Representatives6240


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 104), mark54, mark104, template337, [
      (EN.Certificate.SharedKeys.v23029, maskMove257), (EN.Certificate.SharedKeys.v23387,
      maskMove904)]⟩,
     ⟨(blockIndex 54), (blockIndex 105), mark54, mark105, template337, [
       (EN.Certificate.SharedKeys.v23046, maskMove257), (EN.Certificate.SharedKeys.v23395,
       maskMove904)]⟩,
     ⟨(blockIndex 54), (blockIndex 106), mark54, mark106, template337, [
       (EN.Certificate.SharedKeys.v23053, maskMove257), (EN.Certificate.SharedKeys.v23401,
       maskMove904)]⟩,
     ⟨(blockIndex 54), (blockIndex 107), mark54, mark107, template337, [
       (EN.Certificate.SharedKeys.v23019, maskMove257), (EN.Certificate.SharedKeys.v23377,
       maskMove904)]⟩,
     ⟨(blockIndex 54), (blockIndex 108), mark54, mark108, template337, [
       (EN.Certificate.SharedKeys.v23071, maskMove257), (EN.Certificate.SharedKeys.v23418,
       maskMove904)]⟩,
     ⟨(blockIndex 54), (blockIndex 109), mark54, mark109, template337, [
       (EN.Certificate.SharedKeys.v23059, maskMove257), (EN.Certificate.SharedKeys.v23407,
       maskMove904)]⟩,
     ⟨(blockIndex 54), (blockIndex 110), mark54, mark110, template337, [
       (EN.Certificate.SharedKeys.v23064, maskMove257), (EN.Certificate.SharedKeys.v23412,
       maskMove904)]⟩,
     ⟨(blockIndex 54), (blockIndex 111), mark54, mark111, template337, [
       (EN.Certificate.SharedKeys.v23068, maskMove257), (EN.Certificate.SharedKeys.v23415,
       maskMove904)]⟩,
     ⟨(blockIndex 54), (blockIndex 168), mark54, mark168, template338, [
       (EN.Certificate.SharedKeys.v23530, maskMove483), (EN.Certificate.SharedKeys.v23701,
       maskMove1127)]⟩,
     ⟨(blockIndex 54), (blockIndex 169), mark54, mark169, template338, [
       (EN.Certificate.SharedKeys.v23537, maskMove483), (EN.Certificate.SharedKeys.v23709,
       maskMove1127)]⟩,
     ⟨(blockIndex 54), (blockIndex 171), mark54, mark171, template338, [
       (EN.Certificate.SharedKeys.v23544, maskMove483), (EN.Certificate.SharedKeys.v23724,
       maskMove1127)]⟩,
     ⟨(blockIndex 54), (blockIndex 172), mark54, mark172, template338, [
       (EN.Certificate.SharedKeys.v23541, maskMove483), (EN.Certificate.SharedKeys.v23719,
       maskMove1127)]⟩,
     ⟨(blockIndex 54), (blockIndex 174), mark54, mark174, template339, [
       (EN.Certificate.SharedKeys.v23557, maskMove487), (EN.Certificate.SharedKeys.v23749,
       maskMove1130)]⟩,
     ⟨(blockIndex 54), (blockIndex 175), mark54, mark175, template339, [
       (EN.Certificate.SharedKeys.v23564, maskMove487), (EN.Certificate.SharedKeys.v23757,
       maskMove1130)]⟩,
     ⟨(blockIndex 54), (blockIndex 177), mark54, mark177, template339, [
       (EN.Certificate.SharedKeys.v23551, maskMove487), (EN.Certificate.SharedKeys.v23734,
       maskMove1130)]⟩,
     ⟨(blockIndex 54), (blockIndex 178), mark54, mark178, template339, [
       (EN.Certificate.SharedKeys.v23571, maskMove487), (EN.Certificate.SharedKeys.v23772,
       maskMove1130)]⟩,
     ⟨(blockIndex 54), (blockIndex 179), mark54, mark179, template339, [
       (EN.Certificate.SharedKeys.v23568, maskMove487), (EN.Certificate.SharedKeys.v23767,
       maskMove1130)]⟩,
     ⟨(blockIndex 54), (blockIndex 181), mark54, mark181, template340, [
       (EN.Certificate.SharedKeys.v23694, maskMove499), (EN.Certificate.SharedKeys.v23919,
       maskMove1145)]⟩,
     ⟨(blockIndex 54), (blockIndex 182), mark54, mark182, template340, [
       (EN.Certificate.SharedKeys.v23709, maskMove499), (EN.Certificate.SharedKeys.v23926,
       maskMove1145)]⟩,
     ⟨(blockIndex 54), (blockIndex 184), mark54, mark184, template340, [
       (EN.Certificate.SharedKeys.v23723, maskMove499), (EN.Certificate.SharedKeys.v23929,
       maskMove1145)]⟩,
     ⟨(blockIndex 54), (blockIndex 185), mark54, mark185, template340, [
       (EN.Certificate.SharedKeys.v23714, maskMove499), (EN.Certificate.SharedKeys.v23919,
       maskMove1147)]⟩,
     ⟨(blockIndex 54), (blockIndex 186), mark54, mark186, template340, [
       (EN.Certificate.SharedKeys.v23719, maskMove499), (EN.Certificate.SharedKeys.v23926,
       maskMove1147)]⟩,
     ⟨(blockIndex 54), (blockIndex 188), mark54, mark188, template341, [
       (EN.Certificate.SharedKeys.v23742, maskMove504), (EN.Certificate.SharedKeys.v23943,
       maskMove1151)]⟩,
     ⟨(blockIndex 54), (blockIndex 189), mark54, mark189, template341, [
       (EN.Certificate.SharedKeys.v23757, maskMove504), (EN.Certificate.SharedKeys.v23950,
       maskMove1151)]⟩,
     ⟨(blockIndex 54), (blockIndex 191), mark54, mark191, template341, [
       (EN.Certificate.SharedKeys.v23734, maskMove504), (EN.Certificate.SharedKeys.v23935,
       maskMove1151)]⟩,
     ⟨(blockIndex 54), (blockIndex 192), mark54, mark192, template341, [
       (EN.Certificate.SharedKeys.v23771, maskMove504), (EN.Certificate.SharedKeys.v23953,
       maskMove1151)]⟩,
     ⟨(blockIndex 54), (blockIndex 193), mark54, mark193, template341, [
       (EN.Certificate.SharedKeys.v23762, maskMove504), (EN.Certificate.SharedKeys.v23943,
       maskMove1153)]⟩,
     ⟨(blockIndex 54), (blockIndex 194), mark54, mark194, template341, [
       (EN.Certificate.SharedKeys.v23767, maskMove504), (EN.Certificate.SharedKeys.v23950,
       maskMove1153)]⟩,
     ⟨(blockIndex 54), (blockIndex 196), mark54, mark196, template342, [
       (EN.Certificate.SharedKeys.v23783, maskMove533), (EN.Certificate.SharedKeys.v23970,
       maskMove1208)]⟩,
     ⟨(blockIndex 54), (blockIndex 197), mark54, mark197, template342, [
       (EN.Certificate.SharedKeys.v23790, maskMove533), (EN.Certificate.SharedKeys.v23977,
       maskMove1208)]⟩,
     ⟨(blockIndex 54), (blockIndex 199), mark54, mark199, template342, [
       (EN.Certificate.SharedKeys.v23801, maskMove533), (EN.Certificate.SharedKeys.v23981,
       maskMove1209)]⟩,
     ⟨(blockIndex 54), (blockIndex 200), mark54, mark200, template342, [
       (EN.Certificate.SharedKeys.v23794, maskMove533), (EN.Certificate.SharedKeys.v23969,
       maskMove1209)]⟩] (by checked_rfl)

end Representatives6240

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives6272


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 201), mark54, mark201, template342, [
      (EN.Certificate.SharedKeys.v23798, maskMove533), (EN.Certificate.SharedKeys.v23976,
      maskMove1209)]⟩,
     ⟨(blockIndex 54), (blockIndex 203), mark54, mark203, template343, [
       (EN.Certificate.SharedKeys.v23817, maskMove537), (EN.Certificate.SharedKeys.v24003,
       maskMove1213)]⟩,
     ⟨(blockIndex 54), (blockIndex 204), mark54, mark204, template343, [
       (EN.Certificate.SharedKeys.v23824, maskMove537), (EN.Certificate.SharedKeys.v24010,
       maskMove1213)]⟩,
     ⟨(blockIndex 54), (blockIndex 206), mark54, mark206, template343, [
       (EN.Certificate.SharedKeys.v23809, maskMove537), (EN.Certificate.SharedKeys.v23987,
       maskMove1214)]⟩,
     ⟨(blockIndex 54), (blockIndex 207), mark54, mark207, template343, [
       (EN.Certificate.SharedKeys.v23835, maskMove537), (EN.Certificate.SharedKeys.v24014,
       maskMove1214)]⟩,
     ⟨(blockIndex 54), (blockIndex 208), mark54, mark208, template343, [
       (EN.Certificate.SharedKeys.v23828, maskMove537), (EN.Certificate.SharedKeys.v24002,
       maskMove1214)]⟩,
     ⟨(blockIndex 54), (blockIndex 209), mark54, mark209, template343, [
       (EN.Certificate.SharedKeys.v23832, maskMove537), (EN.Certificate.SharedKeys.v24009,
       maskMove1214)]⟩,
     ⟨(blockIndex 54), (blockIndex 211), mark54, mark211, template344, [
       (EN.Certificate.SharedKeys.v23963, maskMove547), (EN.Certificate.SharedKeys.v24042,
       maskMove1228)]⟩,
     ⟨(blockIndex 54), (blockIndex 212), mark54, mark212, template344, [
       (EN.Certificate.SharedKeys.v23977, maskMove547), (EN.Certificate.SharedKeys.v24047,
       maskMove1228)]⟩,
     ⟨(blockIndex 54), (blockIndex 214), mark54, mark214, template344, [
       (EN.Certificate.SharedKeys.v23980, maskMove547), (EN.Certificate.SharedKeys.v24050,
       maskMove1228)]⟩,
     ⟨(blockIndex 54), (blockIndex 215), mark54, mark215, template344, [
       (EN.Certificate.SharedKeys.v23962, maskMove548), (EN.Certificate.SharedKeys.v24023,
       maskMove1228)]⟩,
     ⟨(blockIndex 54), (blockIndex 216), mark54, mark216, template344, [
       (EN.Certificate.SharedKeys.v23969, maskMove548), (EN.Certificate.SharedKeys.v24030,
       maskMove1228)]⟩,
     ⟨(blockIndex 54), (blockIndex 217), mark54, mark217, template344, [
       (EN.Certificate.SharedKeys.v23976, maskMove548), (EN.Certificate.SharedKeys.v24037,
       maskMove1228)]⟩,
     ⟨(blockIndex 54), (blockIndex 219), mark54, mark219, template345, [
       (EN.Certificate.SharedKeys.v23996, maskMove551), (EN.Certificate.SharedKeys.v24087,
       maskMove1234)]⟩,
     ⟨(blockIndex 54), (blockIndex 220), mark54, mark220, template345, [
       (EN.Certificate.SharedKeys.v24010, maskMove551), (EN.Certificate.SharedKeys.v24092,
       maskMove1234)]⟩,
     ⟨(blockIndex 54), (blockIndex 222), mark54, mark222, template345, [
       (EN.Certificate.SharedKeys.v23987, maskMove552), (EN.Certificate.SharedKeys.v24059,
       maskMove1234)]⟩,
     ⟨(blockIndex 54), (blockIndex 223), mark54, mark223, template345, [
       (EN.Certificate.SharedKeys.v24013, maskMove551), (EN.Certificate.SharedKeys.v24095,
       maskMove1234)]⟩,
     ⟨(blockIndex 54), (blockIndex 224), mark54, mark224, template345, [
       (EN.Certificate.SharedKeys.v23995, maskMove552), (EN.Certificate.SharedKeys.v24068,
       maskMove1234)]⟩,
     ⟨(blockIndex 54), (blockIndex 225), mark54, mark225, template345, [
       (EN.Certificate.SharedKeys.v24002, maskMove552), (EN.Certificate.SharedKeys.v24075,
       maskMove1234)]⟩,
     ⟨(blockIndex 54), (blockIndex 226), mark54, mark226, template345, [
       (EN.Certificate.SharedKeys.v24009, maskMove552), (EN.Certificate.SharedKeys.v24082,
       maskMove1234)]⟩,
     ⟨(blockIndex 55), (blockIndex 55), mark55, mark55, template328, [
       (EN.Certificate.SharedKeys.v17894, maskMove152), (EN.Certificate.SharedKeys.v21609,
       maskMove819)]⟩,
     ⟨(blockIndex 55), (blockIndex 56), mark55, mark56, template329, [
       (EN.Certificate.SharedKeys.v04591, maskMove29)]⟩,
     ⟨(blockIndex 55), (blockIndex 57), mark55, mark57, template330, [
       (EN.Certificate.SharedKeys.v21655, maskMove193), (EN.Certificate.SharedKeys.v22241,
       maskMove845)]⟩,
     ⟨(blockIndex 55), (blockIndex 58), mark55, mark58, template329, [
       (EN.Certificate.SharedKeys.v04615, maskMove30)]⟩,
     ⟨(blockIndex 55), (blockIndex 59), mark55, mark59, template330, [
       (EN.Certificate.SharedKeys.v21648, maskMove194), (EN.Certificate.SharedKeys.v22248,
       maskMove845)]⟩,
     ⟨(blockIndex 55), (blockIndex 60), mark55, mark60, template329, [
       (EN.Certificate.SharedKeys.v04614, maskMove31)]⟩,
     ⟨(blockIndex 55), (blockIndex 61), mark55, mark61, template330, [
       (EN.Certificate.SharedKeys.v21659, maskMove194), (EN.Certificate.SharedKeys.v22254,
       maskMove845)]⟩,
     ⟨(blockIndex 55), (blockIndex 62), mark55, mark62, template329, [
       (EN.Certificate.SharedKeys.v04638, maskMove29)]⟩,
     ⟨(blockIndex 55), (blockIndex 63), mark55, mark63, template330, [
       (EN.Certificate.SharedKeys.v21666, maskMove193), (EN.Certificate.SharedKeys.v22269,
       maskMove845)]⟩,
     ⟨(blockIndex 55), (blockIndex 64), mark55, mark64, template330, [
       (EN.Certificate.SharedKeys.v21662, maskMove194), (EN.Certificate.SharedKeys.v22263,
       maskMove845)]⟩,
     ⟨(blockIndex 55), (blockIndex 65), mark55, mark65, template331, [
       (EN.Certificate.SharedKeys.v21721, maskMove199), (EN.Certificate.SharedKeys.v22296,
       maskMove847)]⟩,
     ⟨(blockIndex 55), (blockIndex 66), mark55, mark66, template331, [
       (EN.Certificate.SharedKeys.v21714, maskMove201), (EN.Certificate.SharedKeys.v22303,
       maskMove847)]⟩] (by checked_rfl)

end Representatives6272

namespace Representatives6304


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 67), mark55, mark67, template331, [
      (EN.Certificate.SharedKeys.v21725, maskMove201), (EN.Certificate.SharedKeys.v22309,
      maskMove847)]⟩,
     ⟨(blockIndex 55), (blockIndex 68), mark55, mark68, template331, [
       (EN.Certificate.SharedKeys.v21714, maskMove202), (EN.Certificate.SharedKeys.v22279,
       maskMove847)]⟩,
     ⟨(blockIndex 55), (blockIndex 69), mark55, mark69, template331, [
       (EN.Certificate.SharedKeys.v21732, maskMove199), (EN.Certificate.SharedKeys.v22324,
       maskMove847)]⟩,
     ⟨(blockIndex 55), (blockIndex 70), mark55, mark70, template331, [
       (EN.Certificate.SharedKeys.v21728, maskMove201), (EN.Certificate.SharedKeys.v22318,
       maskMove847)]⟩,
     ⟨(blockIndex 55), (blockIndex 71), mark55, mark71, template332, [
       (EN.Certificate.SharedKeys.v22234, maskMove210), (EN.Certificate.SharedKeys.v22818,
       maskMove855)]⟩,
     ⟨(blockIndex 55), (blockIndex 72), mark55, mark72, template332, [
       (EN.Certificate.SharedKeys.v22249, maskMove210), (EN.Certificate.SharedKeys.v22824,
       maskMove856)]⟩,
     ⟨(blockIndex 55), (blockIndex 73), mark55, mark73, template332, [
       (EN.Certificate.SharedKeys.v22255, maskMove210), (EN.Certificate.SharedKeys.v22829,
       maskMove856)]⟩,
     ⟨(blockIndex 55), (blockIndex 74), mark55, mark74, template332, [
       (EN.Certificate.SharedKeys.v22269, maskMove210), (EN.Certificate.SharedKeys.v22842,
       maskMove855)]⟩,
     ⟨(blockIndex 55), (blockIndex 75), mark55, mark75, template332, [
       (EN.Certificate.SharedKeys.v22260, maskMove210), (EN.Certificate.SharedKeys.v22835,
       maskMove855)]⟩,
     ⟨(blockIndex 55), (blockIndex 76), mark55, mark76, template332, [
       (EN.Certificate.SharedKeys.v22264, maskMove210), (EN.Certificate.SharedKeys.v22838,
       maskMove856)]⟩,
     ⟨(blockIndex 55), (blockIndex 77), mark55, mark77, template333, [
       (EN.Certificate.SharedKeys.v22289, maskMove213), (EN.Certificate.SharedKeys.v22860,
       maskMove858)]⟩,
     ⟨(blockIndex 55), (blockIndex 78), mark55, mark78, template333, [
       (EN.Certificate.SharedKeys.v22304, maskMove213), (EN.Certificate.SharedKeys.v22866,
       maskMove859)]⟩,
     ⟨(blockIndex 55), (blockIndex 79), mark55, mark79, template333, [
       (EN.Certificate.SharedKeys.v22310, maskMove213), (EN.Certificate.SharedKeys.v22871,
       maskMove859)]⟩,
     ⟨(blockIndex 55), (blockIndex 80), mark55, mark80, template333, [
       (EN.Certificate.SharedKeys.v22280, maskMove213), (EN.Certificate.SharedKeys.v22850,
       maskMove859)]⟩,
     ⟨(blockIndex 55), (blockIndex 81), mark55, mark81, template333, [
       (EN.Certificate.SharedKeys.v22324, maskMove213), (EN.Certificate.SharedKeys.v22884,
       maskMove858)]⟩,
     ⟨(blockIndex 55), (blockIndex 82), mark55, mark82, template333, [
       (EN.Certificate.SharedKeys.v22315, maskMove213), (EN.Certificate.SharedKeys.v22877,
       maskMove858)]⟩,
     ⟨(blockIndex 55), (blockIndex 83), mark55, mark83, template333, [
       (EN.Certificate.SharedKeys.v22319, maskMove213), (EN.Certificate.SharedKeys.v22880,
       maskMove859)]⟩,
     ⟨(blockIndex 55), (blockIndex 84), mark55, mark84, template334, [
       (EN.Certificate.SharedKeys.v22333, maskMove244), (EN.Certificate.SharedKeys.v22971,
       maskMove888)]⟩,
     ⟨(blockIndex 55), (blockIndex 85), mark55, mark85, template334, [
       (EN.Certificate.SharedKeys.v22339, maskMove245), (EN.Certificate.SharedKeys.v22979,
       maskMove888)]⟩,
     ⟨(blockIndex 55), (blockIndex 86), mark55, mark86, template334, [
       (EN.Certificate.SharedKeys.v22344, maskMove245), (EN.Certificate.SharedKeys.v22986,
       maskMove888)]⟩,
     ⟨(blockIndex 55), (blockIndex 87), mark55, mark87, template334, [
       (EN.Certificate.SharedKeys.v22354, maskMove244), (EN.Certificate.SharedKeys.v23006,
       maskMove888)]⟩,
     ⟨(blockIndex 55), (blockIndex 88), mark55, mark88, template334, [
       (EN.Certificate.SharedKeys.v22348, maskMove245), (EN.Certificate.SharedKeys.v22997,
       maskMove888)]⟩,
     ⟨(blockIndex 55), (blockIndex 89), mark55, mark89, template334, [
       (EN.Certificate.SharedKeys.v22351, maskMove245), (EN.Certificate.SharedKeys.v23001,
       maskMove888)]⟩,
     ⟨(blockIndex 55), (blockIndex 90), mark55, mark90, template335, [
       (EN.Certificate.SharedKeys.v22372, maskMove247), (EN.Certificate.SharedKeys.v23037,
       maskMove891)]⟩,
     ⟨(blockIndex 55), (blockIndex 91), mark55, mark91, template335, [
       (EN.Certificate.SharedKeys.v22378, maskMove248), (EN.Certificate.SharedKeys.v23045,
       maskMove891)]⟩,
     ⟨(blockIndex 55), (blockIndex 92), mark55, mark92, template335, [
       (EN.Certificate.SharedKeys.v22383, maskMove248), (EN.Certificate.SharedKeys.v23052,
       maskMove891)]⟩,
     ⟨(blockIndex 55), (blockIndex 93), mark55, mark93, template335, [
       (EN.Certificate.SharedKeys.v22363, maskMove248), (EN.Certificate.SharedKeys.v23018,
       maskMove891)]⟩,
     ⟨(blockIndex 55), (blockIndex 94), mark55, mark94, template335, [
       (EN.Certificate.SharedKeys.v22393, maskMove247), (EN.Certificate.SharedKeys.v23072,
       maskMove891)]⟩,
     ⟨(blockIndex 55), (blockIndex 95), mark55, mark95, template335, [
       (EN.Certificate.SharedKeys.v22387, maskMove248), (EN.Certificate.SharedKeys.v23063,
       maskMove891)]⟩,
     ⟨(blockIndex 55), (blockIndex 96), mark55, mark96, template335, [
       (EN.Certificate.SharedKeys.v22390, maskMove248), (EN.Certificate.SharedKeys.v23067,
       maskMove891)]⟩,
     ⟨(blockIndex 55), (blockIndex 97), mark55, mark97, template336, [
       (EN.Certificate.SharedKeys.v22964, maskMove255), (EN.Certificate.SharedKeys.v23338,
       maskMove900)]⟩,
     ⟨(blockIndex 55), (blockIndex 98), mark55, mark98, template336, [
       (EN.Certificate.SharedKeys.v22981, maskMove255), (EN.Certificate.SharedKeys.v23345,
       maskMove901)]⟩] (by checked_rfl)

end Representatives6304

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives6336


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 99), mark55, mark99, template336, [
      (EN.Certificate.SharedKeys.v22988, maskMove255), (EN.Certificate.SharedKeys.v23351,
      maskMove901)]⟩,
     ⟨(blockIndex 55), (blockIndex 100), mark55, mark100, template336, [
       (EN.Certificate.SharedKeys.v23006, maskMove255), (EN.Certificate.SharedKeys.v23369,
       maskMove900)]⟩,
     ⟨(blockIndex 55), (blockIndex 101), mark55, mark101, template336, [
       (EN.Certificate.SharedKeys.v22994, maskMove255), (EN.Certificate.SharedKeys.v23358,
       maskMove900)]⟩,
     ⟨(blockIndex 55), (blockIndex 102), mark55, mark102, template336, [
       (EN.Certificate.SharedKeys.v22999, maskMove255), (EN.Certificate.SharedKeys.v23362,
       maskMove901)]⟩,
     ⟨(blockIndex 55), (blockIndex 103), mark55, mark103, template336, [
       (EN.Certificate.SharedKeys.v23003, maskMove255), (EN.Certificate.SharedKeys.v23365,
       maskMove901)]⟩,
     ⟨(blockIndex 55), (blockIndex 104), mark55, mark104, template337, [
       (EN.Certificate.SharedKeys.v23030, maskMove257), (EN.Certificate.SharedKeys.v23389,
       maskMove904)]⟩,
     ⟨(blockIndex 55), (blockIndex 105), mark55, mark105, template337, [
       (EN.Certificate.SharedKeys.v23047, maskMove257), (EN.Certificate.SharedKeys.v23396,
       maskMove905)]⟩,
     ⟨(blockIndex 55), (blockIndex 106), mark55, mark106, template337, [
       (EN.Certificate.SharedKeys.v23054, maskMove257), (EN.Certificate.SharedKeys.v23402,
       maskMove905)]⟩,
     ⟨(blockIndex 55), (blockIndex 107), mark55, mark107, template337, [
       (EN.Certificate.SharedKeys.v23020, maskMove257), (EN.Certificate.SharedKeys.v23378,
       maskMove905)]⟩,
     ⟨(blockIndex 55), (blockIndex 108), mark55, mark108, template337, [
       (EN.Certificate.SharedKeys.v23072, maskMove257), (EN.Certificate.SharedKeys.v23420,
       maskMove904)]⟩,
     ⟨(blockIndex 55), (blockIndex 109), mark55, mark109, template337, [
       (EN.Certificate.SharedKeys.v23060, maskMove257), (EN.Certificate.SharedKeys.v23409,
       maskMove904)]⟩,
     ⟨(blockIndex 55), (blockIndex 110), mark55, mark110, template337, [
       (EN.Certificate.SharedKeys.v23065, maskMove257), (EN.Certificate.SharedKeys.v23413,
       maskMove905)]⟩,
     ⟨(blockIndex 55), (blockIndex 111), mark55, mark111, template337, [
       (EN.Certificate.SharedKeys.v23069, maskMove257), (EN.Certificate.SharedKeys.v23416,
       maskMove905)]⟩,
     ⟨(blockIndex 55), (blockIndex 168), mark55, mark168, template338, [
       (EN.Certificate.SharedKeys.v23532, maskMove483), (EN.Certificate.SharedKeys.v23702,
       maskMove1127)]⟩,
     ⟨(blockIndex 55), (blockIndex 169), mark55, mark169, template338, [
       (EN.Certificate.SharedKeys.v23538, maskMove484), (EN.Certificate.SharedKeys.v23710,
       maskMove1127)]⟩,
     ⟨(blockIndex 55), (blockIndex 171), mark55, mark171, template338, [
       (EN.Certificate.SharedKeys.v23546, maskMove483), (EN.Certificate.SharedKeys.v23726,
       maskMove1127)]⟩,
     ⟨(blockIndex 55), (blockIndex 172), mark55, mark172, template338, [
       (EN.Certificate.SharedKeys.v23542, maskMove484), (EN.Certificate.SharedKeys.v23720,
       maskMove1127)]⟩,
     ⟨(blockIndex 55), (blockIndex 174), mark55, mark174, template339, [
       (EN.Certificate.SharedKeys.v23559, maskMove487), (EN.Certificate.SharedKeys.v23750,
       maskMove1130)]⟩,
     ⟨(blockIndex 55), (blockIndex 175), mark55, mark175, template339, [
       (EN.Certificate.SharedKeys.v23565, maskMove488), (EN.Certificate.SharedKeys.v23758,
       maskMove1130)]⟩,
     ⟨(blockIndex 55), (blockIndex 177), mark55, mark177, template339, [
       (EN.Certificate.SharedKeys.v23552, maskMove488), (EN.Certificate.SharedKeys.v23735,
       maskMove1130)]⟩,
     ⟨(blockIndex 55), (blockIndex 178), mark55, mark178, template339, [
       (EN.Certificate.SharedKeys.v23573, maskMove487), (EN.Certificate.SharedKeys.v23774,
       maskMove1130)]⟩,
     ⟨(blockIndex 55), (blockIndex 179), mark55, mark179, template339, [
       (EN.Certificate.SharedKeys.v23569, maskMove488), (EN.Certificate.SharedKeys.v23768,
       maskMove1130)]⟩,
     ⟨(blockIndex 55), (blockIndex 181), mark55, mark181, template340, [
       (EN.Certificate.SharedKeys.v23696, maskMove499), (EN.Certificate.SharedKeys.v23921,
       maskMove1145)]⟩,
     ⟨(blockIndex 55), (blockIndex 182), mark55, mark182, template340, [
       (EN.Certificate.SharedKeys.v23711, maskMove499), (EN.Certificate.SharedKeys.v23927,
       maskMove1146)]⟩,
     ⟨(blockIndex 55), (blockIndex 184), mark55, mark184, template340, [
       (EN.Certificate.SharedKeys.v23726, maskMove499), (EN.Certificate.SharedKeys.v23931,
       maskMove1145)]⟩,
     ⟨(blockIndex 55), (blockIndex 185), mark55, mark185, template340, [
       (EN.Certificate.SharedKeys.v23716, maskMove499), (EN.Certificate.SharedKeys.v23921,
       maskMove1147)]⟩,
     ⟨(blockIndex 55), (blockIndex 186), mark55, mark186, template340, [
       (EN.Certificate.SharedKeys.v23721, maskMove499), (EN.Certificate.SharedKeys.v23927,
       maskMove1148)]⟩,
     ⟨(blockIndex 55), (blockIndex 188), mark55, mark188, template341, [
       (EN.Certificate.SharedKeys.v23744, maskMove504), (EN.Certificate.SharedKeys.v23945,
       maskMove1151)]⟩,
     ⟨(blockIndex 55), (blockIndex 189), mark55, mark189, template341, [
       (EN.Certificate.SharedKeys.v23759, maskMove504), (EN.Certificate.SharedKeys.v23951,
       maskMove1152)]⟩,
     ⟨(blockIndex 55), (blockIndex 191), mark55, mark191, template341, [
       (EN.Certificate.SharedKeys.v23736, maskMove504), (EN.Certificate.SharedKeys.v23936,
       maskMove1152)]⟩,
     ⟨(blockIndex 55), (blockIndex 192), mark55, mark192, template341, [
       (EN.Certificate.SharedKeys.v23774, maskMove504), (EN.Certificate.SharedKeys.v23955,
       maskMove1151)]⟩,
     ⟨(blockIndex 55), (blockIndex 193), mark55, mark193, template341, [
       (EN.Certificate.SharedKeys.v23764, maskMove504), (EN.Certificate.SharedKeys.v23945,
       maskMove1153)]⟩] (by checked_rfl)

end Representatives6336

namespace Representatives6368


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 194), mark55, mark194, template341, [
      (EN.Certificate.SharedKeys.v23769, maskMove504), (EN.Certificate.SharedKeys.v23951,
      maskMove1154)]⟩,
     ⟨(blockIndex 55), (blockIndex 196), mark55, mark196, template342, [
       (EN.Certificate.SharedKeys.v23782, maskMove533), (EN.Certificate.SharedKeys.v23969,
       maskMove1208)]⟩,
     ⟨(blockIndex 55), (blockIndex 197), mark55, mark197, template342, [
       (EN.Certificate.SharedKeys.v23789, maskMove534), (EN.Certificate.SharedKeys.v23976,
       maskMove1208)]⟩,
     ⟨(blockIndex 55), (blockIndex 199), mark55, mark199, template342, [
       (EN.Certificate.SharedKeys.v23800, maskMove533), (EN.Certificate.SharedKeys.v23981,
       maskMove1208)]⟩,
     ⟨(blockIndex 55), (blockIndex 200), mark55, mark200, template342, [
       (EN.Certificate.SharedKeys.v23793, maskMove534), (EN.Certificate.SharedKeys.v23970,
       maskMove1209)]⟩,
     ⟨(blockIndex 55), (blockIndex 201), mark55, mark201, template342, [
       (EN.Certificate.SharedKeys.v23797, maskMove534), (EN.Certificate.SharedKeys.v23977,
       maskMove1209)]⟩,
     ⟨(blockIndex 55), (blockIndex 203), mark55, mark203, template343, [
       (EN.Certificate.SharedKeys.v23816, maskMove537), (EN.Certificate.SharedKeys.v24002,
       maskMove1213)]⟩,
     ⟨(blockIndex 55), (blockIndex 204), mark55, mark204, template343, [
       (EN.Certificate.SharedKeys.v23823, maskMove538), (EN.Certificate.SharedKeys.v24009,
       maskMove1213)]⟩,
     ⟨(blockIndex 55), (blockIndex 206), mark55, mark206, template343, [
       (EN.Certificate.SharedKeys.v23808, maskMove538), (EN.Certificate.SharedKeys.v23987,
       maskMove1213)]⟩,
     ⟨(blockIndex 55), (blockIndex 207), mark55, mark207, template343, [
       (EN.Certificate.SharedKeys.v23834, maskMove537), (EN.Certificate.SharedKeys.v24014,
       maskMove1213)]⟩,
     ⟨(blockIndex 55), (blockIndex 208), mark55, mark208, template343, [
       (EN.Certificate.SharedKeys.v23827, maskMove538), (EN.Certificate.SharedKeys.v24003,
       maskMove1214)]⟩,
     ⟨(blockIndex 55), (blockIndex 209), mark55, mark209, template343, [
       (EN.Certificate.SharedKeys.v23831, maskMove538), (EN.Certificate.SharedKeys.v24010,
       maskMove1214)]⟩,
     ⟨(blockIndex 55), (blockIndex 211), mark55, mark211, template344, [
       (EN.Certificate.SharedKeys.v23964, maskMove547), (EN.Certificate.SharedKeys.v24044,
       maskMove1228)]⟩,
     ⟨(blockIndex 55), (blockIndex 212), mark55, mark212, template344, [
       (EN.Certificate.SharedKeys.v23978, maskMove547), (EN.Certificate.SharedKeys.v24048,
       maskMove1230)]⟩,
     ⟨(blockIndex 55), (blockIndex 214), mark55, mark214, template344, [
       (EN.Certificate.SharedKeys.v23981, maskMove547), (EN.Certificate.SharedKeys.v24052,
       maskMove1228)]⟩,
     ⟨(blockIndex 55), (blockIndex 215), mark55, mark215, template344, [
       (EN.Certificate.SharedKeys.v23964, maskMove548), (EN.Certificate.SharedKeys.v24025,
       maskMove1228)]⟩,
     ⟨(blockIndex 55), (blockIndex 216), mark55, mark216, template344, [
       (EN.Certificate.SharedKeys.v23971, maskMove548), (EN.Certificate.SharedKeys.v24031,
       maskMove1230)]⟩,
     ⟨(blockIndex 55), (blockIndex 217), mark55, mark217, template344, [
       (EN.Certificate.SharedKeys.v23978, maskMove548), (EN.Certificate.SharedKeys.v24038,
       maskMove1230)]⟩,
     ⟨(blockIndex 55), (blockIndex 219), mark55, mark219, template345, [
       (EN.Certificate.SharedKeys.v23997, maskMove551), (EN.Certificate.SharedKeys.v24089,
       maskMove1234)]⟩,
     ⟨(blockIndex 55), (blockIndex 220), mark55, mark220, template345, [
       (EN.Certificate.SharedKeys.v24011, maskMove551), (EN.Certificate.SharedKeys.v24093,
       maskMove1236)]⟩,
     ⟨(blockIndex 55), (blockIndex 222), mark55, mark222, template345, [
       (EN.Certificate.SharedKeys.v23988, maskMove551), (EN.Certificate.SharedKeys.v24060,
       maskMove1236)]⟩,
     ⟨(blockIndex 55), (blockIndex 223), mark55, mark223, template345, [
       (EN.Certificate.SharedKeys.v24014, maskMove551), (EN.Certificate.SharedKeys.v24097,
       maskMove1234)]⟩,
     ⟨(blockIndex 55), (blockIndex 224), mark55, mark224, template345, [
       (EN.Certificate.SharedKeys.v23997, maskMove552), (EN.Certificate.SharedKeys.v24070,
       maskMove1234)]⟩,
     ⟨(blockIndex 55), (blockIndex 225), mark55, mark225, template345, [
       (EN.Certificate.SharedKeys.v24004, maskMove552), (EN.Certificate.SharedKeys.v24076,
       maskMove1236)]⟩,
     ⟨(blockIndex 55), (blockIndex 226), mark55, mark226, template345, [
       (EN.Certificate.SharedKeys.v24011, maskMove552), (EN.Certificate.SharedKeys.v24083,
       maskMove1236)]⟩,
     ⟨(blockIndex 56), (blockIndex 56), mark56, mark56, template355, [
       (EN.Certificate.SharedKeys.v00751, maskMove1)]⟩,
     ⟨(blockIndex 56), (blockIndex 57), mark56, mark57, template356, [
       (EN.Certificate.SharedKeys.v04698, maskMove32)]⟩,
     ⟨(blockIndex 56), (blockIndex 58), mark56, mark58, template355, [
       (EN.Certificate.SharedKeys.v00770, maskMove0)]⟩,
     ⟨(blockIndex 56), (blockIndex 59), mark56, mark59, template356, [
       (EN.Certificate.SharedKeys.v04704, maskMove32)]⟩,
     ⟨(blockIndex 56), (blockIndex 60), mark56, mark60, template355, [
       (EN.Certificate.SharedKeys.v00767, maskMove1)]⟩,
     ⟨(blockIndex 56), (blockIndex 61), mark56, mark61, template356, [
       (EN.Certificate.SharedKeys.v04710, maskMove32)]⟩,
     ⟨(blockIndex 56), (blockIndex 62), mark56, mark62, template355, [
       (EN.Certificate.SharedKeys.v00788, maskMove1)]⟩] (by checked_rfl)

end Representatives6368

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives6400


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 63), mark56, mark63, template356, [
      (EN.Certificate.SharedKeys.v04717, maskMove32)]⟩,
     ⟨(blockIndex 56), (blockIndex 64), mark56, mark64, template356, [
       (EN.Certificate.SharedKeys.v04724, maskMove32)]⟩,
     ⟨(blockIndex 56), (blockIndex 65), mark56, mark65, template357, [
       (EN.Certificate.SharedKeys.v04754, maskMove35)]⟩,
     ⟨(blockIndex 56), (blockIndex 66), mark56, mark66, template357, [
       (EN.Certificate.SharedKeys.v04761, maskMove34)]⟩,
     ⟨(blockIndex 56), (blockIndex 67), mark56, mark67, template357, [
       (EN.Certificate.SharedKeys.v04767, maskMove35)]⟩,
     ⟨(blockIndex 56), (blockIndex 68), mark56, mark68, template357, [
       (EN.Certificate.SharedKeys.v04760, maskMove35)]⟩,
     ⟨(blockIndex 56), (blockIndex 69), mark56, mark69, template357, [
       (EN.Certificate.SharedKeys.v04773, maskMove35)]⟩,
     ⟨(blockIndex 56), (blockIndex 70), mark56, mark70, template357, [
       (EN.Certificate.SharedKeys.v04779, maskMove35)]⟩,
     ⟨(blockIndex 56), (blockIndex 71), mark56, mark71, template358, [
       (EN.Certificate.SharedKeys.v04992, maskMove36)]⟩,
     ⟨(blockIndex 56), (blockIndex 72), mark56, mark72, template358, [
       (EN.Certificate.SharedKeys.v04997, maskMove36)]⟩,
     ⟨(blockIndex 56), (blockIndex 73), mark56, mark73, template358, [
       (EN.Certificate.SharedKeys.v05004, maskMove36)]⟩,
     ⟨(blockIndex 56), (blockIndex 74), mark56, mark74, template358, [
       (EN.Certificate.SharedKeys.v05005, maskMove37)]⟩,
     ⟨(blockIndex 56), (blockIndex 75), mark56, mark75, template358, [
       (EN.Certificate.SharedKeys.v04998, maskMove37)]⟩,
     ⟨(blockIndex 56), (blockIndex 76), mark56, mark76, template358, [
       (EN.Certificate.SharedKeys.v05010, maskMove36)]⟩,
     ⟨(blockIndex 56), (blockIndex 77), mark56, mark77, template359, [
       (EN.Certificate.SharedKeys.v05216, maskMove38)]⟩,
     ⟨(blockIndex 56), (blockIndex 78), mark56, mark78, template359, [
       (EN.Certificate.SharedKeys.v05230, maskMove38)]⟩,
     ⟨(blockIndex 56), (blockIndex 79), mark56, mark79, template359, [
       (EN.Certificate.SharedKeys.v05237, maskMove38)]⟩,
     ⟨(blockIndex 56), (blockIndex 80), mark56, mark80, template359, [
       (EN.Certificate.SharedKeys.v05223, maskMove38)]⟩,
     ⟨(blockIndex 56), (blockIndex 81), mark56, mark81, template359, [
       (EN.Certificate.SharedKeys.v05251, maskMove38)]⟩,
     ⟨(blockIndex 56), (blockIndex 82), mark56, mark82, template359, [
       (EN.Certificate.SharedKeys.v05244, maskMove38)]⟩,
     ⟨(blockIndex 56), (blockIndex 83), mark56, mark83, template359, [
       (EN.Certificate.SharedKeys.v05258, maskMove38)]⟩,
     ⟨(blockIndex 56), (blockIndex 84), mark56, mark84, template360, [
       (EN.Certificate.SharedKeys.v05411, maskMove39)]⟩,
     ⟨(blockIndex 56), (blockIndex 85), mark56, mark85, template360, [
       (EN.Certificate.SharedKeys.v05418, maskMove39)]⟩,
     ⟨(blockIndex 56), (blockIndex 86), mark56, mark86, template360, [
       (EN.Certificate.SharedKeys.v05423, maskMove39)]⟩,
     ⟨(blockIndex 56), (blockIndex 87), mark56, mark87, template360, [
       (EN.Certificate.SharedKeys.v05444, maskMove39)]⟩,
     ⟨(blockIndex 56), (blockIndex 88), mark56, mark88, template360, [
       (EN.Certificate.SharedKeys.v05430, maskMove39)]⟩,
     ⟨(blockIndex 56), (blockIndex 89), mark56, mark89, template360, [
       (EN.Certificate.SharedKeys.v05437, maskMove39)]⟩,
     ⟨(blockIndex 56), (blockIndex 90), mark56, mark90, template361, [
       (EN.Certificate.SharedKeys.v05541, maskMove41)]⟩,
     ⟨(blockIndex 56), (blockIndex 91), mark56, mark91, template361, [
       (EN.Certificate.SharedKeys.v05548, maskMove41)]⟩,
     ⟨(blockIndex 56), (blockIndex 92), mark56, mark92, template361, [
       (EN.Certificate.SharedKeys.v05555, maskMove41)]⟩,
     ⟨(blockIndex 56), (blockIndex 93), mark56, mark93, template361, [
       (EN.Certificate.SharedKeys.v05499, maskMove41)]⟩,
     ⟨(blockIndex 56), (blockIndex 94), mark56, mark94, template361, [
       (EN.Certificate.SharedKeys.v05576, maskMove41)]⟩] (by checked_rfl)

end Representatives6400

namespace Representatives6432


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 95), mark56, mark95, template361, [
      (EN.Certificate.SharedKeys.v05562, maskMove41)]⟩,
     ⟨(blockIndex 56), (blockIndex 96), mark56, mark96, template361, [
       (EN.Certificate.SharedKeys.v05569, maskMove41)]⟩,
     ⟨(blockIndex 56), (blockIndex 97), mark56, mark97, template362, [
       (EN.Certificate.SharedKeys.v06209, maskMove42)]⟩,
     ⟨(blockIndex 56), (blockIndex 98), mark56, mark98, template362, [
       (EN.Certificate.SharedKeys.v06216, maskMove42)]⟩,
     ⟨(blockIndex 56), (blockIndex 99), mark56, mark99, template362, [
       (EN.Certificate.SharedKeys.v06223, maskMove42)]⟩,
     ⟨(blockIndex 56), (blockIndex 100), mark56, mark100, template362, [
       (EN.Certificate.SharedKeys.v06251, maskMove42)]⟩,
     ⟨(blockIndex 56), (blockIndex 101), mark56, mark101, template362, [
       (EN.Certificate.SharedKeys.v06230, maskMove42)]⟩,
     ⟨(blockIndex 56), (blockIndex 102), mark56, mark102, template362, [
       (EN.Certificate.SharedKeys.v06237, maskMove42)]⟩,
     ⟨(blockIndex 56), (blockIndex 103), mark56, mark103, template362, [
       (EN.Certificate.SharedKeys.v06244, maskMove42)]⟩,
     ⟨(blockIndex 56), (blockIndex 104), mark56, mark104, template363, [
       (EN.Certificate.SharedKeys.v06461, maskMove43)]⟩,
     ⟨(blockIndex 56), (blockIndex 105), mark56, mark105, template363, [
       (EN.Certificate.SharedKeys.v06468, maskMove43)]⟩,
     ⟨(blockIndex 56), (blockIndex 106), mark56, mark106, template363, [
       (EN.Certificate.SharedKeys.v06475, maskMove43)]⟩,
     ⟨(blockIndex 56), (blockIndex 107), mark56, mark107, template363, [
       (EN.Certificate.SharedKeys.v06412, maskMove43)]⟩,
     ⟨(blockIndex 56), (blockIndex 108), mark56, mark108, template363, [
       (EN.Certificate.SharedKeys.v06503, maskMove43)]⟩,
     ⟨(blockIndex 56), (blockIndex 109), mark56, mark109, template363, [
       (EN.Certificate.SharedKeys.v06482, maskMove43)]⟩,
     ⟨(blockIndex 56), (blockIndex 110), mark56, mark110, template363, [
       (EN.Certificate.SharedKeys.v06489, maskMove43)]⟩,
     ⟨(blockIndex 56), (blockIndex 111), mark56, mark111, template363, [
       (EN.Certificate.SharedKeys.v06496, maskMove43)]⟩,
     ⟨(blockIndex 56), (blockIndex 112), mark56, mark112, template364, [
       (EN.Certificate.SharedKeys.v00752, maskMove0)]⟩,
     ⟨(blockIndex 56), (blockIndex 113), mark56, mark113, template365, [
       (EN.Certificate.SharedKeys.v04695, maskMove44)]⟩,
     ⟨(blockIndex 56), (blockIndex 114), mark56, mark114, template364, [
       (EN.Certificate.SharedKeys.v00769, maskMove0)]⟩,
     ⟨(blockIndex 56), (blockIndex 115), mark56, mark115, template365, [
       (EN.Certificate.SharedKeys.v04707, maskMove44)]⟩,
     ⟨(blockIndex 56), (blockIndex 116), mark56, mark116, template364, [
       (EN.Certificate.SharedKeys.v00769, maskMove1)]⟩,
     ⟨(blockIndex 56), (blockIndex 117), mark56, mark117, template365, [
       (EN.Certificate.SharedKeys.v04702, maskMove44)]⟩,
     ⟨(blockIndex 56), (blockIndex 118), mark56, mark118, template364, [
       (EN.Certificate.SharedKeys.v00789, maskMove0)]⟩,
     ⟨(blockIndex 56), (blockIndex 119), mark56, mark119, template365, [
       (EN.Certificate.SharedKeys.v04714, maskMove44)]⟩,
     ⟨(blockIndex 56), (blockIndex 120), mark56, mark120, template365, [
       (EN.Certificate.SharedKeys.v04721, maskMove44)]⟩,
     ⟨(blockIndex 56), (blockIndex 121), mark56, mark121, template366, [
       (EN.Certificate.SharedKeys.v04752, maskMove46)]⟩,
     ⟨(blockIndex 56), (blockIndex 122), mark56, mark122, template366, [
       (EN.Certificate.SharedKeys.v04765, maskMove46)]⟩,
     ⟨(blockIndex 56), (blockIndex 123), mark56, mark123, template366, [
       (EN.Certificate.SharedKeys.v04758, maskMove46)]⟩,
     ⟨(blockIndex 56), (blockIndex 124), mark56, mark124, template366, [
       (EN.Certificate.SharedKeys.v04758, maskMove47)]⟩,
     ⟨(blockIndex 56), (blockIndex 125), mark56, mark125, template366, [
       (EN.Certificate.SharedKeys.v04771, maskMove46)]⟩,
     ⟨(blockIndex 56), (blockIndex 126), mark56, mark126, template366, [
       (EN.Certificate.SharedKeys.v04777, maskMove46)]⟩] (by checked_rfl)

end Representatives6432

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives6464


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 127), mark56, mark127, template367, [
      (EN.Certificate.SharedKeys.v04991, maskMove48)]⟩,
     ⟨(blockIndex 56), (blockIndex 128), mark56, mark128, template367, [
       (EN.Certificate.SharedKeys.v05002, maskMove48)]⟩,
     ⟨(blockIndex 56), (blockIndex 129), mark56, mark129, template367, [
       (EN.Certificate.SharedKeys.v04995, maskMove48)]⟩,
     ⟨(blockIndex 56), (blockIndex 130), mark56, mark130, template367, [
       (EN.Certificate.SharedKeys.v05003, maskMove49)]⟩,
     ⟨(blockIndex 56), (blockIndex 131), mark56, mark131, template367, [
       (EN.Certificate.SharedKeys.v04996, maskMove49)]⟩,
     ⟨(blockIndex 56), (blockIndex 132), mark56, mark132, template367, [
       (EN.Certificate.SharedKeys.v05009, maskMove48)]⟩,
     ⟨(blockIndex 56), (blockIndex 133), mark56, mark133, template368, [
       (EN.Certificate.SharedKeys.v05214, maskMove50)]⟩,
     ⟨(blockIndex 56), (blockIndex 134), mark56, mark134, template368, [
       (EN.Certificate.SharedKeys.v05235, maskMove50)]⟩,
     ⟨(blockIndex 56), (blockIndex 135), mark56, mark135, template368, [
       (EN.Certificate.SharedKeys.v05228, maskMove50)]⟩,
     ⟨(blockIndex 56), (blockIndex 136), mark56, mark136, template368, [
       (EN.Certificate.SharedKeys.v05221, maskMove50)]⟩,
     ⟨(blockIndex 56), (blockIndex 137), mark56, mark137, template368, [
       (EN.Certificate.SharedKeys.v05249, maskMove50)]⟩,
     ⟨(blockIndex 56), (blockIndex 138), mark56, mark138, template368, [
       (EN.Certificate.SharedKeys.v05242, maskMove50)]⟩,
     ⟨(blockIndex 56), (blockIndex 139), mark56, mark139, template368, [
       (EN.Certificate.SharedKeys.v05256, maskMove50)]⟩,
     ⟨(blockIndex 56), (blockIndex 140), mark56, mark140, template369, [
       (EN.Certificate.SharedKeys.v05410, maskMove51)]⟩,
     ⟨(blockIndex 56), (blockIndex 141), mark56, mark141, template369, [
       (EN.Certificate.SharedKeys.v05422, maskMove51)]⟩,
     ⟨(blockIndex 56), (blockIndex 142), mark56, mark142, template369, [
       (EN.Certificate.SharedKeys.v05417, maskMove52)]⟩,
     ⟨(blockIndex 56), (blockIndex 143), mark56, mark143, template369, [
       (EN.Certificate.SharedKeys.v05443, maskMove51)]⟩,
     ⟨(blockIndex 56), (blockIndex 144), mark56, mark144, template369, [
       (EN.Certificate.SharedKeys.v05429, maskMove51)]⟩,
     ⟨(blockIndex 56), (blockIndex 145), mark56, mark145, template369, [
       (EN.Certificate.SharedKeys.v05436, maskMove51)]⟩,
     ⟨(blockIndex 56), (blockIndex 146), mark56, mark146, template370, [
       (EN.Certificate.SharedKeys.v05540, maskMove53)]⟩,
     ⟨(blockIndex 56), (blockIndex 147), mark56, mark147, template370, [
       (EN.Certificate.SharedKeys.v05554, maskMove53)]⟩,
     ⟨(blockIndex 56), (blockIndex 148), mark56, mark148, template370, [
       (EN.Certificate.SharedKeys.v05547, maskMove53)]⟩,
     ⟨(blockIndex 56), (blockIndex 149), mark56, mark149, template370, [
       (EN.Certificate.SharedKeys.v05498, maskMove53)]⟩,
     ⟨(blockIndex 56), (blockIndex 150), mark56, mark150, template370, [
       (EN.Certificate.SharedKeys.v05575, maskMove53)]⟩,
     ⟨(blockIndex 56), (blockIndex 151), mark56, mark151, template370, [
       (EN.Certificate.SharedKeys.v05561, maskMove53)]⟩,
     ⟨(blockIndex 56), (blockIndex 152), mark56, mark152, template370, [
       (EN.Certificate.SharedKeys.v05568, maskMove53)]⟩,
     ⟨(blockIndex 56), (blockIndex 153), mark56, mark153, template371, [
       (EN.Certificate.SharedKeys.v06208, maskMove54)]⟩,
     ⟨(blockIndex 56), (blockIndex 154), mark56, mark154, template371, [
       (EN.Certificate.SharedKeys.v06222, maskMove54)]⟩,
     ⟨(blockIndex 56), (blockIndex 155), mark56, mark155, template371, [
       (EN.Certificate.SharedKeys.v06215, maskMove54)]⟩,
     ⟨(blockIndex 56), (blockIndex 156), mark56, mark156, template371, [
       (EN.Certificate.SharedKeys.v06250, maskMove54)]⟩,
     ⟨(blockIndex 56), (blockIndex 157), mark56, mark157, template371, [
       (EN.Certificate.SharedKeys.v06229, maskMove54)]⟩,
     ⟨(blockIndex 56), (blockIndex 158), mark56, mark158, template371, [
       (EN.Certificate.SharedKeys.v06236, maskMove54)]⟩] (by checked_rfl)

end Representatives6464

namespace Representatives6496


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 159), mark56, mark159, template371, [
      (EN.Certificate.SharedKeys.v06243, maskMove54)]⟩,
     ⟨(blockIndex 56), (blockIndex 160), mark56, mark160, template372, [
       (EN.Certificate.SharedKeys.v06460, maskMove55)]⟩,
     ⟨(blockIndex 56), (blockIndex 161), mark56, mark161, template372, [
       (EN.Certificate.SharedKeys.v06474, maskMove55)]⟩,
     ⟨(blockIndex 56), (blockIndex 162), mark56, mark162, template372, [
       (EN.Certificate.SharedKeys.v06467, maskMove55)]⟩,
     ⟨(blockIndex 56), (blockIndex 163), mark56, mark163, template372, [
       (EN.Certificate.SharedKeys.v06411, maskMove55)]⟩,
     ⟨(blockIndex 56), (blockIndex 164), mark56, mark164, template372, [
       (EN.Certificate.SharedKeys.v06502, maskMove55)]⟩,
     ⟨(blockIndex 56), (blockIndex 165), mark56, mark165, template372, [
       (EN.Certificate.SharedKeys.v06481, maskMove55)]⟩,
     ⟨(blockIndex 56), (blockIndex 166), mark56, mark166, template372, [
       (EN.Certificate.SharedKeys.v06488, maskMove55)]⟩,
     ⟨(blockIndex 56), (blockIndex 167), mark56, mark167, template372, [
       (EN.Certificate.SharedKeys.v06495, maskMove55)]⟩,
     ⟨(blockIndex 56), (blockIndex 168), mark56, mark168, template373, [
       (EN.Certificate.SharedKeys.v07012, maskMove57)]⟩,
     ⟨(blockIndex 56), (blockIndex 169), mark56, mark169, template373, [
       (EN.Certificate.SharedKeys.v07019, maskMove56)]⟩,
     ⟨(blockIndex 56), (blockIndex 170), mark56, mark170, template373, [
       (EN.Certificate.SharedKeys.v07018, maskMove57)]⟩,
     ⟨(blockIndex 56), (blockIndex 171), mark56, mark171, template373, [
       (EN.Certificate.SharedKeys.v07032, maskMove57)]⟩,
     ⟨(blockIndex 56), (blockIndex 172), mark56, mark172, template373, [
       (EN.Certificate.SharedKeys.v07026, maskMove56)]⟩,
     ⟨(blockIndex 56), (blockIndex 173), mark56, mark173, template373, [
       (EN.Certificate.SharedKeys.v07025, maskMove57)]⟩,
     ⟨(blockIndex 56), (blockIndex 174), mark56, mark174, template374, [
       (EN.Certificate.SharedKeys.v07130, maskMove59)]⟩,
     ⟨(blockIndex 56), (blockIndex 175), mark56, mark175, template374, [
       (EN.Certificate.SharedKeys.v07137, maskMove58)]⟩,
     ⟨(blockIndex 56), (blockIndex 176), mark56, mark176, template374, [
       (EN.Certificate.SharedKeys.v07136, maskMove59)]⟩,
     ⟨(blockIndex 56), (blockIndex 177), mark56, mark177, template374, [
       (EN.Certificate.SharedKeys.v07104, maskMove59)]⟩,
     ⟨(blockIndex 56), (blockIndex 178), mark56, mark178, template374, [
       (EN.Certificate.SharedKeys.v07150, maskMove59)]⟩,
     ⟨(blockIndex 56), (blockIndex 179), mark56, mark179, template374, [
       (EN.Certificate.SharedKeys.v07144, maskMove58)]⟩,
     ⟨(blockIndex 56), (blockIndex 180), mark56, mark180, template374, [
       (EN.Certificate.SharedKeys.v07143, maskMove59)]⟩,
     ⟨(blockIndex 56), (blockIndex 181), mark56, mark181, template375, [
       (EN.Certificate.SharedKeys.v07408, maskMove61)]⟩,
     ⟨(blockIndex 56), (blockIndex 182), mark56, mark182, template375, [
       (EN.Certificate.SharedKeys.v07415, maskMove60)]⟩,
     ⟨(blockIndex 56), (blockIndex 183), mark56, mark183, template375, [
       (EN.Certificate.SharedKeys.v07414, maskMove61)]⟩,
     ⟨(blockIndex 56), (blockIndex 184), mark56, mark184, template375, [
       (EN.Certificate.SharedKeys.v07433, maskMove61)]⟩,
     ⟨(blockIndex 56), (blockIndex 185), mark56, mark185, template375, [
       (EN.Certificate.SharedKeys.v07421, maskMove61)]⟩,
     ⟨(blockIndex 56), (blockIndex 186), mark56, mark186, template375, [
       (EN.Certificate.SharedKeys.v07427, maskMove60)]⟩,
     ⟨(blockIndex 56), (blockIndex 187), mark56, mark187, template375, [
       (EN.Certificate.SharedKeys.v07426, maskMove61)]⟩,
     ⟨(blockIndex 56), (blockIndex 188), mark56, mark188, template376, [
       (EN.Certificate.SharedKeys.v07498, maskMove65)]⟩,
     ⟨(blockIndex 56), (blockIndex 189), mark56, mark189, template376, [
       (EN.Certificate.SharedKeys.v07505, maskMove64)]⟩,
     ⟨(blockIndex 56), (blockIndex 190), mark56, mark190, template376, [
       (EN.Certificate.SharedKeys.v07504, maskMove65)]⟩] (by checked_rfl)

end Representatives6496

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives6528


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 191), mark56, mark191, template376, [
      (EN.Certificate.SharedKeys.v07480, maskMove65)]⟩,
     ⟨(blockIndex 56), (blockIndex 192), mark56, mark192, template376, [
       (EN.Certificate.SharedKeys.v07523, maskMove65)]⟩,
     ⟨(blockIndex 56), (blockIndex 193), mark56, mark193, template376, [
       (EN.Certificate.SharedKeys.v07511, maskMove65)]⟩,
     ⟨(blockIndex 56), (blockIndex 194), mark56, mark194, template376, [
       (EN.Certificate.SharedKeys.v07517, maskMove64)]⟩,
     ⟨(blockIndex 56), (blockIndex 195), mark56, mark195, template376, [
       (EN.Certificate.SharedKeys.v07516, maskMove65)]⟩,
     ⟨(blockIndex 56), (blockIndex 196), mark56, mark196, template377, [
       (EN.Certificate.SharedKeys.v07565, maskMove69)]⟩,
     ⟨(blockIndex 56), (blockIndex 197), mark56, mark197, template377, [
       (EN.Certificate.SharedKeys.v07572, maskMove68)]⟩,
     ⟨(blockIndex 56), (blockIndex 198), mark56, mark198, template377, [
       (EN.Certificate.SharedKeys.v07571, maskMove69)]⟩,
     ⟨(blockIndex 56), (blockIndex 199), mark56, mark199, template377, [
       (EN.Certificate.SharedKeys.v07589, maskMove69)]⟩,
     ⟨(blockIndex 56), (blockIndex 200), mark56, mark200, template377, [
       (EN.Certificate.SharedKeys.v07578, maskMove69)]⟩,
     ⟨(blockIndex 56), (blockIndex 201), mark56, mark201, template377, [
       (EN.Certificate.SharedKeys.v07583, maskMove68)]⟩,
     ⟨(blockIndex 56), (blockIndex 202), mark56, mark202, template377, [
       (EN.Certificate.SharedKeys.v07582, maskMove69)]⟩,
     ⟨(blockIndex 56), (blockIndex 203), mark56, mark203, template378, [
       (EN.Certificate.SharedKeys.v07649, maskMove73)]⟩,
     ⟨(blockIndex 56), (blockIndex 204), mark56, mark204, template378, [
       (EN.Certificate.SharedKeys.v07656, maskMove72)]⟩,
     ⟨(blockIndex 56), (blockIndex 205), mark56, mark205, template378, [
       (EN.Certificate.SharedKeys.v07655, maskMove73)]⟩,
     ⟨(blockIndex 56), (blockIndex 206), mark56, mark206, template378, [
       (EN.Certificate.SharedKeys.v07632, maskMove73)]⟩,
     ⟨(blockIndex 56), (blockIndex 207), mark56, mark207, template378, [
       (EN.Certificate.SharedKeys.v07673, maskMove73)]⟩,
     ⟨(blockIndex 56), (blockIndex 208), mark56, mark208, template378, [
       (EN.Certificate.SharedKeys.v07662, maskMove73)]⟩,
     ⟨(blockIndex 56), (blockIndex 209), mark56, mark209, template378, [
       (EN.Certificate.SharedKeys.v07667, maskMove72)]⟩,
     ⟨(blockIndex 56), (blockIndex 210), mark56, mark210, template378, [
       (EN.Certificate.SharedKeys.v07666, maskMove73)]⟩,
     ⟨(blockIndex 56), (blockIndex 211), mark56, mark211, template379, [
       (EN.Certificate.SharedKeys.v07823, maskMove77)]⟩,
     ⟨(blockIndex 56), (blockIndex 212), mark56, mark212, template379, [
       (EN.Certificate.SharedKeys.v07830, maskMove76)]⟩,
     ⟨(blockIndex 56), (blockIndex 213), mark56, mark213, template379, [
       (EN.Certificate.SharedKeys.v07829, maskMove77)]⟩,
     ⟨(blockIndex 56), (blockIndex 214), mark56, mark214, template379, [
       (EN.Certificate.SharedKeys.v07836, maskMove77)]⟩,
     ⟨(blockIndex 56), (blockIndex 215), mark56, mark215, template379, [
       (EN.Certificate.SharedKeys.v07731, maskMove77)]⟩,
     ⟨(blockIndex 56), (blockIndex 216), mark56, mark216, template379, [
       (EN.Certificate.SharedKeys.v07763, maskMove77)]⟩,
     ⟨(blockIndex 56), (blockIndex 217), mark56, mark217, template379, [
       (EN.Certificate.SharedKeys.v07796, maskMove76)]⟩,
     ⟨(blockIndex 56), (blockIndex 218), mark56, mark218, template379, [
       (EN.Certificate.SharedKeys.v07795, maskMove77)]⟩,
     ⟨(blockIndex 56), (blockIndex 219), mark56, mark219, template380, [
       (EN.Certificate.SharedKeys.v08023, maskMove79)]⟩,
     ⟨(blockIndex 56), (blockIndex 220), mark56, mark220, template380, [
       (EN.Certificate.SharedKeys.v08030, maskMove78)]⟩,
     ⟨(blockIndex 56), (blockIndex 221), mark56, mark221, template380, [
       (EN.Certificate.SharedKeys.v08029, maskMove79)]⟩,
     ⟨(blockIndex 56), (blockIndex 222), mark56, mark222, template380, [
       (EN.Certificate.SharedKeys.v07893, maskMove79)]⟩] (by checked_rfl)

end Representatives6528

namespace Representatives6560


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 223), mark56, mark223, template380, [
      (EN.Certificate.SharedKeys.v08036, maskMove79)]⟩,
     ⟨(blockIndex 56), (blockIndex 224), mark56, mark224, template380, [
       (EN.Certificate.SharedKeys.v07931, maskMove79)]⟩,
     ⟨(blockIndex 56), (blockIndex 225), mark56, mark225, template380, [
       (EN.Certificate.SharedKeys.v07963, maskMove79)]⟩,
     ⟨(blockIndex 56), (blockIndex 226), mark56, mark226, template380, [
       (EN.Certificate.SharedKeys.v07996, maskMove78)]⟩,
     ⟨(blockIndex 56), (blockIndex 227), mark56, mark227, template380, [
       (EN.Certificate.SharedKeys.v07995, maskMove79)]⟩,
     ⟨(blockIndex 57), (blockIndex 57), mark57, mark57, template381, [
       (EN.Certificate.SharedKeys.v16224, maskMove258), (EN.Certificate.SharedKeys.v21621,
       maskMove906)]⟩,
     ⟨(blockIndex 57), (blockIndex 58), mark57, mark58, template382, [
       (EN.Certificate.SharedKeys.v04704, maskMove32)]⟩,
     ⟨(blockIndex 57), (blockIndex 59), mark57, mark59, template381, [
       (EN.Certificate.SharedKeys.v16216, maskMove258), (EN.Certificate.SharedKeys.v21622,
       maskMove906)]⟩,
     ⟨(blockIndex 57), (blockIndex 60), mark57, mark60, template382, [
       (EN.Certificate.SharedKeys.v04710, maskMove32)]⟩,
     ⟨(blockIndex 57), (blockIndex 61), mark57, mark61, template381, [
       (EN.Certificate.SharedKeys.v16225, maskMove258), (EN.Certificate.SharedKeys.v21623,
       maskMove906)]⟩,
     ⟨(blockIndex 57), (blockIndex 62), mark57, mark62, template382, [
       (EN.Certificate.SharedKeys.v04717, maskMove32)]⟩,
     ⟨(blockIndex 57), (blockIndex 63), mark57, mark63, template381, [
       (EN.Certificate.SharedKeys.v16226, maskMove258), (EN.Certificate.SharedKeys.v21624,
       maskMove906)]⟩,
     ⟨(blockIndex 57), (blockIndex 64), mark57, mark64, template381, [
       (EN.Certificate.SharedKeys.v16221, maskMove259), (EN.Certificate.SharedKeys.v21625,
       maskMove907)]⟩,
     ⟨(blockIndex 57), (blockIndex 65), mark57, mark65, template383, [
       (EN.Certificate.SharedKeys.v16701, maskMove260), (EN.Certificate.SharedKeys.v21643,
       maskMove908)]⟩,
     ⟨(blockIndex 57), (blockIndex 66), mark57, mark66, template383, [
       (EN.Certificate.SharedKeys.v16695, maskMove260), (EN.Certificate.SharedKeys.v21644,
       maskMove908)]⟩,
     ⟨(blockIndex 57), (blockIndex 67), mark57, mark67, template383, [
       (EN.Certificate.SharedKeys.v16703, maskMove260), (EN.Certificate.SharedKeys.v21645,
       maskMove908)]⟩,
     ⟨(blockIndex 57), (blockIndex 68), mark57, mark68, template383, [
       (EN.Certificate.SharedKeys.v16702, maskMove260), (EN.Certificate.SharedKeys.v21644,
       maskMove909)]⟩,
     ⟨(blockIndex 57), (blockIndex 69), mark57, mark69, template383, [
       (EN.Certificate.SharedKeys.v16706, maskMove260), (EN.Certificate.SharedKeys.v21646,
       maskMove908)]⟩,
     ⟨(blockIndex 57), (blockIndex 70), mark57, mark70, template383, [
       (EN.Certificate.SharedKeys.v16704, maskMove260), (EN.Certificate.SharedKeys.v21647,
       maskMove908)]⟩,
     ⟨(blockIndex 57), (blockIndex 71), mark57, mark71, template384, [
       (EN.Certificate.SharedKeys.v16859, maskMove263), (EN.Certificate.SharedKeys.v21801,
       maskMove915)]⟩,
     ⟨(blockIndex 57), (blockIndex 72), mark57, mark72, template384, [
       (EN.Certificate.SharedKeys.v16862, maskMove263), (EN.Certificate.SharedKeys.v21802,
       maskMove915)]⟩,
     ⟨(blockIndex 57), (blockIndex 73), mark57, mark73, template384, [
       (EN.Certificate.SharedKeys.v16865, maskMove263), (EN.Certificate.SharedKeys.v21803,
       maskMove915)]⟩,
     ⟨(blockIndex 57), (blockIndex 74), mark57, mark74, template384, [
       (EN.Certificate.SharedKeys.v16861, maskMove263), (EN.Certificate.SharedKeys.v21803,
       maskMove916)]⟩,
     ⟨(blockIndex 57), (blockIndex 75), mark57, mark75, template384, [
       (EN.Certificate.SharedKeys.v16860, maskMove263), (EN.Certificate.SharedKeys.v21802,
       maskMove916)]⟩,
     ⟨(blockIndex 57), (blockIndex 76), mark57, mark76, template384, [
       (EN.Certificate.SharedKeys.v16863, maskMove263), (EN.Certificate.SharedKeys.v21804,
       maskMove915)]⟩,
     ⟨(blockIndex 57), (blockIndex 77), mark57, mark77, template385, [
       (EN.Certificate.SharedKeys.v17942, maskMove266), (EN.Certificate.SharedKeys.v21858,
       maskMove919)]⟩,
     ⟨(blockIndex 57), (blockIndex 78), mark57, mark78, template385, [
       (EN.Certificate.SharedKeys.v17943, maskMove266), (EN.Certificate.SharedKeys.v21860,
       maskMove919)]⟩,
     ⟨(blockIndex 57), (blockIndex 79), mark57, mark79, template385, [
       (EN.Certificate.SharedKeys.v17945, maskMove266), (EN.Certificate.SharedKeys.v21861,
       maskMove919)]⟩,
     ⟨(blockIndex 57), (blockIndex 80), mark57, mark80, template385, [
       (EN.Certificate.SharedKeys.v17944, maskMove266), (EN.Certificate.SharedKeys.v21859,
       maskMove919)]⟩,
     ⟨(blockIndex 57), (blockIndex 81), mark57, mark81, template385, [
       (EN.Certificate.SharedKeys.v17947, maskMove266), (EN.Certificate.SharedKeys.v21863,
       maskMove919)]⟩,
     ⟨(blockIndex 57), (blockIndex 82), mark57, mark82, template385, [
       (EN.Certificate.SharedKeys.v17946, maskMove266), (EN.Certificate.SharedKeys.v21862,
       maskMove919)]⟩,
     ⟨(blockIndex 57), (blockIndex 83), mark57, mark83, template385, [
       (EN.Certificate.SharedKeys.v17948, maskMove266), (EN.Certificate.SharedKeys.v21864,
       maskMove919)]⟩] (by checked_rfl)

end Representatives6560

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives6592


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 84), mark57, mark84, template386, [
      (EN.Certificate.SharedKeys.v17979, maskMove274), (EN.Certificate.SharedKeys.v22153,
      maskMove928)]⟩,
     ⟨(blockIndex 57), (blockIndex 85), mark57, mark85, template386, [
       (EN.Certificate.SharedKeys.v17976, maskMove274), (EN.Certificate.SharedKeys.v22146,
       maskMove928)]⟩,
     ⟨(blockIndex 57), (blockIndex 86), mark57, mark86, template386, [
       (EN.Certificate.SharedKeys.v17980, maskMove274), (EN.Certificate.SharedKeys.v22154,
       maskMove928)]⟩,
     ⟨(blockIndex 57), (blockIndex 87), mark57, mark87, template386, [
       (EN.Certificate.SharedKeys.v17984, maskMove274), (EN.Certificate.SharedKeys.v22156,
       maskMove928)]⟩,
     ⟨(blockIndex 57), (blockIndex 88), mark57, mark88, template386, [
       (EN.Certificate.SharedKeys.v17983, maskMove274), (EN.Certificate.SharedKeys.v22155,
       maskMove928)]⟩,
     ⟨(blockIndex 57), (blockIndex 89), mark57, mark89, template386, [
       (EN.Certificate.SharedKeys.v17981, maskMove274), (EN.Certificate.SharedKeys.v22157,
       maskMove928)]⟩,
     ⟨(blockIndex 57), (blockIndex 90), mark57, mark90, template387, [
       (EN.Certificate.SharedKeys.v18098, maskMove277), (EN.Certificate.SharedKeys.v22243,
       maskMove931)]⟩,
     ⟨(blockIndex 57), (blockIndex 91), mark57, mark91, template387, [
       (EN.Certificate.SharedKeys.v18085, maskMove277), (EN.Certificate.SharedKeys.v22236,
       maskMove931)]⟩,
     ⟨(blockIndex 57), (blockIndex 92), mark57, mark92, template387, [
       (EN.Certificate.SharedKeys.v18099, maskMove277), (EN.Certificate.SharedKeys.v22244,
       maskMove931)]⟩,
     ⟨(blockIndex 57), (blockIndex 93), mark57, mark93, template387, [
       (EN.Certificate.SharedKeys.v18092, maskMove277), (EN.Certificate.SharedKeys.v22228,
       maskMove931)]⟩,
     ⟨(blockIndex 57), (blockIndex 94), mark57, mark94, template387, [
       (EN.Certificate.SharedKeys.v18103, maskMove277), (EN.Certificate.SharedKeys.v22246,
       maskMove931)]⟩,
     ⟨(blockIndex 57), (blockIndex 95), mark57, mark95, template387, [
       (EN.Certificate.SharedKeys.v18102, maskMove277), (EN.Certificate.SharedKeys.v22245,
       maskMove931)]⟩,
     ⟨(blockIndex 57), (blockIndex 96), mark57, mark96, template387, [
       (EN.Certificate.SharedKeys.v18100, maskMove277), (EN.Certificate.SharedKeys.v22247,
       maskMove931)]⟩,
     ⟨(blockIndex 57), (blockIndex 97), mark57, mark97, template388, [
       (EN.Certificate.SharedKeys.v21806, maskMove287), (EN.Certificate.SharedKeys.v24212,
       maskMove938)]⟩,
     ⟨(blockIndex 57), (blockIndex 98), mark57, mark98, template388, [
       (EN.Certificate.SharedKeys.v21802, maskMove287), (EN.Certificate.SharedKeys.v24213,
       maskMove938)]⟩,
     ⟨(blockIndex 57), (blockIndex 99), mark57, mark99, template388, [
       (EN.Certificate.SharedKeys.v21807, maskMove287), (EN.Certificate.SharedKeys.v24214,
       maskMove938)]⟩,
     ⟨(blockIndex 57), (blockIndex 100), mark57, mark100, template388, [
       (EN.Certificate.SharedKeys.v21812, maskMove287), (EN.Certificate.SharedKeys.v24219,
       maskMove938)]⟩,
     ⟨(blockIndex 57), (blockIndex 101), mark57, mark101, template388, [
       (EN.Certificate.SharedKeys.v21810, maskMove287), (EN.Certificate.SharedKeys.v24215,
       maskMove938)]⟩,
     ⟨(blockIndex 57), (blockIndex 102), mark57, mark102, template388, [
       (EN.Certificate.SharedKeys.v21811, maskMove287), (EN.Certificate.SharedKeys.v24218,
       maskMove938)]⟩,
     ⟨(blockIndex 57), (blockIndex 103), mark57, mark103, template388, [
       (EN.Certificate.SharedKeys.v21808, maskMove287), (EN.Certificate.SharedKeys.v24216,
       maskMove938)]⟩,
     ⟨(blockIndex 57), (blockIndex 104), mark57, mark104, template389, [
       (EN.Certificate.SharedKeys.v21875, maskMove290), (EN.Certificate.SharedKeys.v24243,
       maskMove942)]⟩,
     ⟨(blockIndex 57), (blockIndex 105), mark57, mark105, template389, [
       (EN.Certificate.SharedKeys.v21860, maskMove290), (EN.Certificate.SharedKeys.v24244,
       maskMove942)]⟩,
     ⟨(blockIndex 57), (blockIndex 106), mark57, mark106, template389, [
       (EN.Certificate.SharedKeys.v21876, maskMove290), (EN.Certificate.SharedKeys.v24245,
       maskMove942)]⟩,
     ⟨(blockIndex 57), (blockIndex 107), mark57, mark107, template389, [
       (EN.Certificate.SharedKeys.v21868, maskMove290), (EN.Certificate.SharedKeys.v24238,
       maskMove942)]⟩,
     ⟨(blockIndex 57), (blockIndex 108), mark57, mark108, template389, [
       (EN.Certificate.SharedKeys.v21881, maskMove290), (EN.Certificate.SharedKeys.v24250,
       maskMove942)]⟩,
     ⟨(blockIndex 57), (blockIndex 109), mark57, mark109, template389, [
       (EN.Certificate.SharedKeys.v21879, maskMove290), (EN.Certificate.SharedKeys.v24246,
       maskMove942)]⟩,
     ⟨(blockIndex 57), (blockIndex 110), mark57, mark110, template389, [
       (EN.Certificate.SharedKeys.v21880, maskMove290), (EN.Certificate.SharedKeys.v24249,
       maskMove942)]⟩,
     ⟨(blockIndex 57), (blockIndex 111), mark57, mark111, template389, [
       (EN.Certificate.SharedKeys.v21877, maskMove290), (EN.Certificate.SharedKeys.v24247,
       maskMove942)]⟩,
     ⟨(blockIndex 57), (blockIndex 113), mark57, mark113, template390, [
       (EN.Certificate.SharedKeys.v17918, maskMove385), (EN.Certificate.SharedKeys.v24462,
       maskMove1028)]⟩,
     ⟨(blockIndex 57), (blockIndex 114), mark57, mark114, template391, [
       (EN.Certificate.SharedKeys.v04702, maskMove32)]⟩,
     ⟨(blockIndex 57), (blockIndex 115), mark57, mark115, template390, [
       (EN.Certificate.SharedKeys.v17920, maskMove385), (EN.Certificate.SharedKeys.v24463,
       maskMove1027)]⟩,
     ⟨(blockIndex 57), (blockIndex 116), mark57, mark116, template391, [
       (EN.Certificate.SharedKeys.v04707, maskMove32)]⟩] (by checked_rfl)

end Representatives6592

namespace Representatives6624


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 117), mark57, mark117, template390, [
      (EN.Certificate.SharedKeys.v17920, maskMove386), (EN.Certificate.SharedKeys.v24463,
      maskMove1028)]⟩,
     ⟨(blockIndex 57), (blockIndex 118), mark57, mark118, template391, [
       (EN.Certificate.SharedKeys.v04714, maskMove32)]⟩,
     ⟨(blockIndex 57), (blockIndex 119), mark57, mark119, template390, [
       (EN.Certificate.SharedKeys.v17919, maskMove385), (EN.Certificate.SharedKeys.v24466,
       maskMove1028)]⟩,
     ⟨(blockIndex 57), (blockIndex 120), mark57, mark120, template390, [
       (EN.Certificate.SharedKeys.v17921, maskMove386), (EN.Certificate.SharedKeys.v24465,
       maskMove1027)]⟩,
     ⟨(blockIndex 57), (blockIndex 121), mark57, mark121, template392, [
       (EN.Certificate.SharedKeys.v21752, maskMove391), (EN.Certificate.SharedKeys.v24488,
       maskMove1029)]⟩,
     ⟨(blockIndex 57), (blockIndex 122), mark57, mark122, template392, [
       (EN.Certificate.SharedKeys.v21754, maskMove391), (EN.Certificate.SharedKeys.v24489,
       maskMove1029)]⟩,
     ⟨(blockIndex 57), (blockIndex 123), mark57, mark123, template392, [
       (EN.Certificate.SharedKeys.v21756, maskMove391), (EN.Certificate.SharedKeys.v24490,
       maskMove1029)]⟩,
     ⟨(blockIndex 57), (blockIndex 124), mark57, mark124, template392, [
       (EN.Certificate.SharedKeys.v21756, maskMove392), (EN.Certificate.SharedKeys.v24481,
       maskMove1029)]⟩,
     ⟨(blockIndex 57), (blockIndex 125), mark57, mark125, template392, [
       (EN.Certificate.SharedKeys.v21753, maskMove391), (EN.Certificate.SharedKeys.v24494,
       maskMove1029)]⟩,
     ⟨(blockIndex 57), (blockIndex 126), mark57, mark126, template392, [
       (EN.Certificate.SharedKeys.v21757, maskMove391), (EN.Certificate.SharedKeys.v24492,
       maskMove1029)]⟩,
     ⟨(blockIndex 57), (blockIndex 127), mark57, mark127, template393, [
       (EN.Certificate.SharedKeys.v18055, maskMove401), (EN.Certificate.SharedKeys.v24627,
       maskMove1032)]⟩,
     ⟨(blockIndex 57), (blockIndex 128), mark57, mark128, template393, [
       (EN.Certificate.SharedKeys.v18058, maskMove401), (EN.Certificate.SharedKeys.v24628,
       maskMove1032)]⟩,
     ⟨(blockIndex 57), (blockIndex 129), mark57, mark129, template393, [
       (EN.Certificate.SharedKeys.v18060, maskMove401), (EN.Certificate.SharedKeys.v24629,
       maskMove1032)]⟩,
     ⟨(blockIndex 57), (blockIndex 130), mark57, mark130, template393, [
       (EN.Certificate.SharedKeys.v18057, maskMove401), (EN.Certificate.SharedKeys.v24633,
       maskMove1032)]⟩,
     ⟨(blockIndex 57), (blockIndex 131), mark57, mark131, template393, [
       (EN.Certificate.SharedKeys.v18056, maskMove401), (EN.Certificate.SharedKeys.v24630,
       maskMove1032)]⟩,
     ⟨(blockIndex 57), (blockIndex 132), mark57, mark132, template393, [
       (EN.Certificate.SharedKeys.v18061, maskMove401), (EN.Certificate.SharedKeys.v24632,
       maskMove1032)]⟩,
     ⟨(blockIndex 57), (blockIndex 133), mark57, mark133, template394, [
       (EN.Certificate.SharedKeys.v21822, maskMove404), (EN.Certificate.SharedKeys.v24654,
       maskMove1035)]⟩,
     ⟨(blockIndex 57), (blockIndex 134), mark57, mark134, template394, [
       (EN.Certificate.SharedKeys.v21825, maskMove404), (EN.Certificate.SharedKeys.v24655,
       maskMove1035)]⟩,
     ⟨(blockIndex 57), (blockIndex 135), mark57, mark135, template394, [
       (EN.Certificate.SharedKeys.v21828, maskMove404), (EN.Certificate.SharedKeys.v24656,
       maskMove1035)]⟩,
     ⟨(blockIndex 57), (blockIndex 136), mark57, mark136, template394, [
       (EN.Certificate.SharedKeys.v21827, maskMove404), (EN.Certificate.SharedKeys.v24649,
       maskMove1035)]⟩,
     ⟨(blockIndex 57), (blockIndex 137), mark57, mark137, template394, [
       (EN.Certificate.SharedKeys.v21824, maskMove404), (EN.Certificate.SharedKeys.v24660,
       maskMove1035)]⟩,
     ⟨(blockIndex 57), (blockIndex 138), mark57, mark138, template394, [
       (EN.Certificate.SharedKeys.v21823, maskMove404), (EN.Certificate.SharedKeys.v24657,
       maskMove1035)]⟩,
     ⟨(blockIndex 57), (blockIndex 139), mark57, mark139, template394, [
       (EN.Certificate.SharedKeys.v21829, maskMove404), (EN.Certificate.SharedKeys.v24659,
       maskMove1035)]⟩,
     ⟨(blockIndex 57), (blockIndex 140), mark57, mark140, template395, [
       (EN.Certificate.SharedKeys.v24467, maskMove412), (EN.Certificate.SharedKeys.v24856,
       maskMove1043)]⟩,
     ⟨(blockIndex 57), (blockIndex 141), mark57, mark141, template395, [
       (EN.Certificate.SharedKeys.v24463, maskMove412), (EN.Certificate.SharedKeys.v24857,
       maskMove1043)]⟩,
     ⟨(blockIndex 57), (blockIndex 142), mark57, mark142, template395, [
       (EN.Certificate.SharedKeys.v24468, maskMove413), (EN.Certificate.SharedKeys.v24858,
       maskMove1043)]⟩,
     ⟨(blockIndex 57), (blockIndex 143), mark57, mark143, template395, [
       (EN.Certificate.SharedKeys.v24471, maskMove412), (EN.Certificate.SharedKeys.v24863,
       maskMove1043)]⟩,
     ⟨(blockIndex 57), (blockIndex 144), mark57, mark144, template395, [
       (EN.Certificate.SharedKeys.v24469, maskMove412), (EN.Certificate.SharedKeys.v24860,
       maskMove1043)]⟩,
     ⟨(blockIndex 57), (blockIndex 145), mark57, mark145, template395, [
       (EN.Certificate.SharedKeys.v24470, maskMove412), (EN.Certificate.SharedKeys.v24861,
       maskMove1043)]⟩,
     ⟨(blockIndex 57), (blockIndex 146), mark57, mark146, template396, [
       (EN.Certificate.SharedKeys.v24495, maskMove418), (EN.Certificate.SharedKeys.v24873,
       maskMove1048)]⟩,
     ⟨(blockIndex 57), (blockIndex 147), mark57, mark147, template396, [
       (EN.Certificate.SharedKeys.v24489, maskMove418), (EN.Certificate.SharedKeys.v24874,
       maskMove1048)]⟩,
     ⟨(blockIndex 57), (blockIndex 148), mark57, mark148, template396, [
       (EN.Certificate.SharedKeys.v24496, maskMove418), (EN.Certificate.SharedKeys.v24875,
       maskMove1048)]⟩] (by checked_rfl)

end Representatives6624

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives6656


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 149), mark57, mark149, template396, [
      (EN.Certificate.SharedKeys.v24482, maskMove418), (EN.Certificate.SharedKeys.v24870,
      maskMove1048)]⟩,
     ⟨(blockIndex 57), (blockIndex 150), mark57, mark150, template396, [
       (EN.Certificate.SharedKeys.v24499, maskMove418), (EN.Certificate.SharedKeys.v24880,
       maskMove1048)]⟩,
     ⟨(blockIndex 57), (blockIndex 151), mark57, mark151, template396, [
       (EN.Certificate.SharedKeys.v24497, maskMove418), (EN.Certificate.SharedKeys.v24877,
       maskMove1048)]⟩,
     ⟨(blockIndex 57), (blockIndex 152), mark57, mark152, template396, [
       (EN.Certificate.SharedKeys.v24498, maskMove418), (EN.Certificate.SharedKeys.v24878,
       maskMove1048)]⟩,
     ⟨(blockIndex 57), (blockIndex 153), mark57, mark153, template397, [
       (EN.Certificate.SharedKeys.v24701, maskMove426), (EN.Certificate.SharedKeys.v24916,
       maskMove1059)]⟩,
     ⟨(blockIndex 57), (blockIndex 154), mark57, mark154, template397, [
       (EN.Certificate.SharedKeys.v24697, maskMove426), (EN.Certificate.SharedKeys.v24917,
       maskMove1059)]⟩,
     ⟨(blockIndex 57), (blockIndex 155), mark57, mark155, template397, [
       (EN.Certificate.SharedKeys.v24702, maskMove426), (EN.Certificate.SharedKeys.v24918,
       maskMove1059)]⟩,
     ⟨(blockIndex 57), (blockIndex 156), mark57, mark156, template397, [
       (EN.Certificate.SharedKeys.v24704, maskMove426), (EN.Certificate.SharedKeys.v24919,
       maskMove1059)]⟩,
     ⟨(blockIndex 57), (blockIndex 157), mark57, mark157, template397, [
       (EN.Certificate.SharedKeys.v24679, maskMove426), (EN.Certificate.SharedKeys.v24890,
       maskMove1059)]⟩,
     ⟨(blockIndex 57), (blockIndex 158), mark57, mark158, template397, [
       (EN.Certificate.SharedKeys.v24686, maskMove426), (EN.Certificate.SharedKeys.v24905,
       maskMove1059)]⟩,
     ⟨(blockIndex 57), (blockIndex 159), mark57, mark159, template397, [
       (EN.Certificate.SharedKeys.v24692, maskMove426), (EN.Certificate.SharedKeys.v24911,
       maskMove1059)]⟩,
     ⟨(blockIndex 57), (blockIndex 160), mark57, mark160, template398, [
       (EN.Certificate.SharedKeys.v24746, maskMove429), (EN.Certificate.SharedKeys.v24971,
       maskMove1062)]⟩,
     ⟨(blockIndex 57), (blockIndex 161), mark57, mark161, template398, [
       (EN.Certificate.SharedKeys.v24742, maskMove429), (EN.Certificate.SharedKeys.v24972,
       maskMove1062)]⟩,
     ⟨(blockIndex 57), (blockIndex 162), mark57, mark162, template398, [
       (EN.Certificate.SharedKeys.v24747, maskMove429), (EN.Certificate.SharedKeys.v24973,
       maskMove1062)]⟩,
     ⟨(blockIndex 57), (blockIndex 163), mark57, mark163, template398, [
       (EN.Certificate.SharedKeys.v24716, maskMove429), (EN.Certificate.SharedKeys.v24936,
       maskMove1062)]⟩,
     ⟨(blockIndex 57), (blockIndex 164), mark57, mark164, template398, [
       (EN.Certificate.SharedKeys.v24749, maskMove429), (EN.Certificate.SharedKeys.v24974,
       maskMove1062)]⟩,
     ⟨(blockIndex 57), (blockIndex 165), mark57, mark165, template398, [
       (EN.Certificate.SharedKeys.v24724, maskMove429), (EN.Certificate.SharedKeys.v24945,
       maskMove1062)]⟩,
     ⟨(blockIndex 57), (blockIndex 166), mark57, mark166, template398, [
       (EN.Certificate.SharedKeys.v24731, maskMove429), (EN.Certificate.SharedKeys.v24960,
       maskMove1062)]⟩,
     ⟨(blockIndex 57), (blockIndex 167), mark57, mark167, template398, [
       (EN.Certificate.SharedKeys.v24737, maskMove429), (EN.Certificate.SharedKeys.v24966,
       maskMove1062)]⟩,
     ⟨(blockIndex 57), (blockIndex 168), mark57, mark168, template399, [
       (EN.Certificate.SharedKeys.v18073, maskMove553), (EN.Certificate.SharedKeys.v24696,
       maskMove1237)]⟩,
     ⟨(blockIndex 57), (blockIndex 169), mark57, mark169, template399, [
       (EN.Certificate.SharedKeys.v18058, maskMove553), (EN.Certificate.SharedKeys.v24697,
       maskMove1237)]⟩,
     ⟨(blockIndex 57), (blockIndex 170), mark57, mark170, template399, [
       (EN.Certificate.SharedKeys.v18075, maskMove553), (EN.Certificate.SharedKeys.v24698,
       maskMove1237)]⟩,
     ⟨(blockIndex 57), (blockIndex 171), mark57, mark171, template399, [
       (EN.Certificate.SharedKeys.v18074, maskMove553), (EN.Certificate.SharedKeys.v24699,
       maskMove1237)]⟩,
     ⟨(blockIndex 57), (blockIndex 172), mark57, mark172, template399, [
       (EN.Certificate.SharedKeys.v18064, maskMove553), (EN.Certificate.SharedKeys.v24678,
       maskMove1237)]⟩,
     ⟨(blockIndex 57), (blockIndex 173), mark57, mark173, template399, [
       (EN.Certificate.SharedKeys.v18076, maskMove553), (EN.Certificate.SharedKeys.v24691,
       maskMove1237)]⟩,
     ⟨(blockIndex 57), (blockIndex 174), mark57, mark174, template400, [
       (EN.Certificate.SharedKeys.v21843, maskMove555), (EN.Certificate.SharedKeys.v24741,
       maskMove1240)]⟩,
     ⟨(blockIndex 57), (blockIndex 175), mark57, mark175, template400, [
       (EN.Certificate.SharedKeys.v21825, maskMove555), (EN.Certificate.SharedKeys.v24742,
       maskMove1240)]⟩,
     ⟨(blockIndex 57), (blockIndex 176), mark57, mark176, template400, [
       (EN.Certificate.SharedKeys.v21846, maskMove555), (EN.Certificate.SharedKeys.v24743,
       maskMove1240)]⟩,
     ⟨(blockIndex 57), (blockIndex 177), mark57, mark177, template400, [
       (EN.Certificate.SharedKeys.v21845, maskMove555), (EN.Certificate.SharedKeys.v24715,
       maskMove1240)]⟩,
     ⟨(blockIndex 57), (blockIndex 178), mark57, mark178, template400, [
       (EN.Certificate.SharedKeys.v21844, maskMove555), (EN.Certificate.SharedKeys.v24744,
       maskMove1240)]⟩,
     ⟨(blockIndex 57), (blockIndex 179), mark57, mark179, template400, [
       (EN.Certificate.SharedKeys.v21832, maskMove555), (EN.Certificate.SharedKeys.v24723,
       maskMove1240)]⟩,
     ⟨(blockIndex 57), (blockIndex 180), mark57, mark180, template400, [
       (EN.Certificate.SharedKeys.v21847, maskMove555), (EN.Certificate.SharedKeys.v24736,
       maskMove1240)]⟩] (by checked_rfl)

end Representatives6656

namespace Representatives6688


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 181), mark57, mark181, template401, [
      (EN.Certificate.SharedKeys.v18829, maskMove562), (EN.Certificate.SharedKeys.v24786,
      maskMove1247)]⟩,
     ⟨(blockIndex 57), (blockIndex 182), mark57, mark182, template401, [
       (EN.Certificate.SharedKeys.v18832, maskMove562), (EN.Certificate.SharedKeys.v24787,
       maskMove1247)]⟩,
     ⟨(blockIndex 57), (blockIndex 183), mark57, mark183, template401, [
       (EN.Certificate.SharedKeys.v18835, maskMove562), (EN.Certificate.SharedKeys.v24788,
       maskMove1247)]⟩,
     ⟨(blockIndex 57), (blockIndex 184), mark57, mark184, template401, [
       (EN.Certificate.SharedKeys.v18831, maskMove562), (EN.Certificate.SharedKeys.v24789,
       maskMove1247)]⟩,
     ⟨(blockIndex 57), (blockIndex 185), mark57, mark185, template401, [
       (EN.Certificate.SharedKeys.v18830, maskMove562), (EN.Certificate.SharedKeys.v24760,
       maskMove1247)]⟩,
     ⟨(blockIndex 57), (blockIndex 186), mark57, mark186, template401, [
       (EN.Certificate.SharedKeys.v18833, maskMove562), (EN.Certificate.SharedKeys.v24768,
       maskMove1247)]⟩,
     ⟨(blockIndex 57), (blockIndex 187), mark57, mark187, template401, [
       (EN.Certificate.SharedKeys.v18836, maskMove562), (EN.Certificate.SharedKeys.v24781,
       maskMove1247)]⟩,
     ⟨(blockIndex 57), (blockIndex 188), mark57, mark188, template402, [
       (EN.Certificate.SharedKeys.v22483, maskMove567), (EN.Certificate.SharedKeys.v24841,
       maskMove1252)]⟩,
     ⟨(blockIndex 57), (blockIndex 189), mark57, mark189, template402, [
       (EN.Certificate.SharedKeys.v22486, maskMove567), (EN.Certificate.SharedKeys.v24842,
       maskMove1252)]⟩,
     ⟨(blockIndex 57), (blockIndex 190), mark57, mark190, template402, [
       (EN.Certificate.SharedKeys.v22490, maskMove567), (EN.Certificate.SharedKeys.v24843,
       maskMove1252)]⟩,
     ⟨(blockIndex 57), (blockIndex 191), mark57, mark191, template402, [
       (EN.Certificate.SharedKeys.v22489, maskMove567), (EN.Certificate.SharedKeys.v24806,
       maskMove1252)]⟩,
     ⟨(blockIndex 57), (blockIndex 192), mark57, mark192, template402, [
       (EN.Certificate.SharedKeys.v22485, maskMove567), (EN.Certificate.SharedKeys.v24844,
       maskMove1252)]⟩,
     ⟨(blockIndex 57), (blockIndex 193), mark57, mark193, template402, [
       (EN.Certificate.SharedKeys.v22484, maskMove567), (EN.Certificate.SharedKeys.v24815,
       maskMove1252)]⟩,
     ⟨(blockIndex 57), (blockIndex 194), mark57, mark194, template402, [
       (EN.Certificate.SharedKeys.v22487, maskMove567), (EN.Certificate.SharedKeys.v24823,
       maskMove1252)]⟩,
     ⟨(blockIndex 57), (blockIndex 195), mark57, mark195, template402, [
       (EN.Certificate.SharedKeys.v22491, maskMove567), (EN.Certificate.SharedKeys.v24836,
       maskMove1252)]⟩,
     ⟨(blockIndex 57), (blockIndex 196), mark57, mark196, template403, [
       (EN.Certificate.SharedKeys.v24635, maskMove605), (EN.Certificate.SharedKeys.v24921,
       maskMove1283)]⟩,
     ⟨(blockIndex 57), (blockIndex 197), mark57, mark197, template403, [
       (EN.Certificate.SharedKeys.v24628, maskMove605), (EN.Certificate.SharedKeys.v24917,
       maskMove1283)]⟩,
     ⟨(blockIndex 57), (blockIndex 198), mark57, mark198, template403, [
       (EN.Certificate.SharedKeys.v24636, maskMove605), (EN.Certificate.SharedKeys.v24922,
       maskMove1283)]⟩,
     ⟨(blockIndex 57), (blockIndex 199), mark57, mark199, template403, [
       (EN.Certificate.SharedKeys.v24640, maskMove605), (EN.Certificate.SharedKeys.v24924,
       maskMove1283)]⟩,
     ⟨(blockIndex 57), (blockIndex 200), mark57, mark200, template403, [
       (EN.Certificate.SharedKeys.v24637, maskMove605), (EN.Certificate.SharedKeys.v24899,
       maskMove1283)]⟩,
     ⟨(blockIndex 57), (blockIndex 201), mark57, mark201, template403, [
       (EN.Certificate.SharedKeys.v24631, maskMove606), (EN.Certificate.SharedKeys.v24891,
       maskMove1283)]⟩,
     ⟨(blockIndex 57), (blockIndex 202), mark57, mark202, template403, [
       (EN.Certificate.SharedKeys.v24638, maskMove605), (EN.Certificate.SharedKeys.v24912,
       maskMove1283)]⟩,
     ⟨(blockIndex 57), (blockIndex 203), mark57, mark203, template404, [
       (EN.Certificate.SharedKeys.v24662, maskMove608), (EN.Certificate.SharedKeys.v24976,
       maskMove1287)]⟩,
     ⟨(blockIndex 57), (blockIndex 204), mark57, mark204, template404, [
       (EN.Certificate.SharedKeys.v24655, maskMove608), (EN.Certificate.SharedKeys.v24972,
       maskMove1287)]⟩,
     ⟨(blockIndex 57), (blockIndex 205), mark57, mark205, template404, [
       (EN.Certificate.SharedKeys.v24663, maskMove608), (EN.Certificate.SharedKeys.v24977,
       maskMove1287)]⟩,
     ⟨(blockIndex 57), (blockIndex 206), mark57, mark206, template404, [
       (EN.Certificate.SharedKeys.v24650, maskMove608), (EN.Certificate.SharedKeys.v24937,
       maskMove1287)]⟩,
     ⟨(blockIndex 57), (blockIndex 207), mark57, mark207, template404, [
       (EN.Certificate.SharedKeys.v24667, maskMove608), (EN.Certificate.SharedKeys.v24979,
       maskMove1287)]⟩,
     ⟨(blockIndex 57), (blockIndex 208), mark57, mark208, template404, [
       (EN.Certificate.SharedKeys.v24664, maskMove608), (EN.Certificate.SharedKeys.v24954,
       maskMove1287)]⟩,
     ⟨(blockIndex 57), (blockIndex 209), mark57, mark209, template404, [
       (EN.Certificate.SharedKeys.v24658, maskMove609), (EN.Certificate.SharedKeys.v24946,
       maskMove1287)]⟩,
     ⟨(blockIndex 57), (blockIndex 210), mark57, mark210, template404, [
       (EN.Certificate.SharedKeys.v24665, maskMove608), (EN.Certificate.SharedKeys.v24967,
       maskMove1287)]⟩,
     ⟨(blockIndex 57), (blockIndex 211), mark57, mark211, template405, [
       (EN.Certificate.SharedKeys.v24791, maskMove616), (EN.Certificate.SharedKeys.v25008,
       maskMove1296)]⟩,
     ⟨(blockIndex 57), (blockIndex 212), mark57, mark212, template405, [
       (EN.Certificate.SharedKeys.v24787, maskMove616), (EN.Certificate.SharedKeys.v25009,
       maskMove1296)]⟩] (by checked_rfl)

end Representatives6688

end EN.Certificate.ReplayFlagActions.Block313
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives6720


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 213), mark57, mark213, template405, [
      (EN.Certificate.SharedKeys.v24792, maskMove616), (EN.Certificate.SharedKeys.v25010,
      maskMove1296)]⟩,
     ⟨(blockIndex 57), (blockIndex 214), mark57, mark214, template405, [
       (EN.Certificate.SharedKeys.v24794, maskMove616), (EN.Certificate.SharedKeys.v25011,
       maskMove1296)]⟩,
     ⟨(blockIndex 57), (blockIndex 215), mark57, mark215, template405, [
       (EN.Certificate.SharedKeys.v24769, maskMove616), (EN.Certificate.SharedKeys.v24991,
       maskMove1296)]⟩,
     ⟨(blockIndex 57), (blockIndex 216), mark57, mark216, template405, [
       (EN.Certificate.SharedKeys.v24776, maskMove616), (EN.Certificate.SharedKeys.v25000,
       maskMove1297)]⟩,
     ⟨(blockIndex 57), (blockIndex 217), mark57, mark217, template405, [
       (EN.Certificate.SharedKeys.v24761, maskMove616), (EN.Certificate.SharedKeys.v24992,
       maskMove1297)]⟩,
     ⟨(blockIndex 57), (blockIndex 218), mark57, mark218, template405, [
       (EN.Certificate.SharedKeys.v24782, maskMove616), (EN.Certificate.SharedKeys.v25005,
       maskMove1296)]⟩,
     ⟨(blockIndex 57), (blockIndex 219), mark57, mark219, template406, [
       (EN.Certificate.SharedKeys.v24846, maskMove619), (EN.Certificate.SharedKeys.v25046,
       maskMove1300)]⟩,
     ⟨(blockIndex 57), (blockIndex 220), mark57, mark220, template406, [
       (EN.Certificate.SharedKeys.v24842, maskMove619), (EN.Certificate.SharedKeys.v25047,
       maskMove1300)]⟩,
     ⟨(blockIndex 57), (blockIndex 221), mark57, mark221, template406, [
       (EN.Certificate.SharedKeys.v24847, maskMove619), (EN.Certificate.SharedKeys.v25048,
       maskMove1300)]⟩,
     ⟨(blockIndex 57), (blockIndex 222), mark57, mark222, template406, [
       (EN.Certificate.SharedKeys.v24807, maskMove619), (EN.Certificate.SharedKeys.v25021,
       maskMove1300)]⟩,
     ⟨(blockIndex 57), (blockIndex 223), mark57, mark223, template406, [
       (EN.Certificate.SharedKeys.v24849, maskMove619), (EN.Certificate.SharedKeys.v25049,
       maskMove1300)]⟩,
     ⟨(blockIndex 57), (blockIndex 224), mark57, mark224, template406, [
       (EN.Certificate.SharedKeys.v24824, maskMove619), (EN.Certificate.SharedKeys.v25029,
       maskMove1300)]⟩,
     ⟨(blockIndex 57), (blockIndex 225), mark57, mark225, template406, [
       (EN.Certificate.SharedKeys.v24831, maskMove619), (EN.Certificate.SharedKeys.v25038,
       maskMove1301)]⟩,
     ⟨(blockIndex 57), (blockIndex 226), mark57, mark226, template406, [
       (EN.Certificate.SharedKeys.v24816, maskMove619), (EN.Certificate.SharedKeys.v25030,
       maskMove1301)]⟩,
     ⟨(blockIndex 57), (blockIndex 227), mark57, mark227, template406, [
       (EN.Certificate.SharedKeys.v24837, maskMove619), (EN.Certificate.SharedKeys.v25043,
       maskMove1300)]⟩,
     ⟨(blockIndex 58), (blockIndex 58), mark58, mark58, template355, [
       (EN.Certificate.SharedKeys.v00807, maskMove0)]⟩,
     ⟨(blockIndex 58), (blockIndex 59), mark58, mark59, template356, [
       (EN.Certificate.SharedKeys.v04699, maskMove33)]⟩,
     ⟨(blockIndex 58), (blockIndex 60), mark58, mark60, template355, [
       (EN.Certificate.SharedKeys.v00825, maskMove1)]⟩,
     ⟨(blockIndex 58), (blockIndex 61), mark58, mark61, template356, [
       (EN.Certificate.SharedKeys.v04711, maskMove33)]⟩,
     ⟨(blockIndex 58), (blockIndex 62), mark58, mark62, template355, [
       (EN.Certificate.SharedKeys.v00844, maskMove0)]⟩,
     ⟨(blockIndex 58), (blockIndex 63), mark58, mark63, template356, [
       (EN.Certificate.SharedKeys.v04725, maskMove33)]⟩,
     ⟨(blockIndex 58), (blockIndex 64), mark58, mark64, template356, [
       (EN.Certificate.SharedKeys.v04718, maskMove33)]⟩,
     ⟨(blockIndex 58), (blockIndex 65), mark58, mark65, template357, [
       (EN.Certificate.SharedKeys.v04761, maskMove34)]⟩,
     ⟨(blockIndex 58), (blockIndex 66), mark58, mark66, template357, [
       (EN.Certificate.SharedKeys.v04786, maskMove34)]⟩,
     ⟨(blockIndex 58), (blockIndex 67), mark58, mark67, template357, [
       (EN.Certificate.SharedKeys.v04799, maskMove34)]⟩,
     ⟨(blockIndex 58), (blockIndex 68), mark58, mark68, template357, [
       (EN.Certificate.SharedKeys.v04792, maskMove35)]⟩,
     ⟨(blockIndex 58), (blockIndex 69), mark58, mark69, template357, [
       (EN.Certificate.SharedKeys.v04806, maskMove34)]⟩,
     ⟨(blockIndex 58), (blockIndex 70), mark58, mark70, template357, [
       (EN.Certificate.SharedKeys.v04813, maskMove34)]⟩,
     ⟨(blockIndex 58), (blockIndex 71), mark58, mark71, template358, [
       (EN.Certificate.SharedKeys.v04997, maskMove36)]⟩,
     ⟨(blockIndex 58), (blockIndex 72), mark58, mark72, template358, [
       (EN.Certificate.SharedKeys.v05015, maskMove36)]⟩,
     ⟨(blockIndex 58), (blockIndex 73), mark58, mark73, template358, [
       (EN.Certificate.SharedKeys.v05022, maskMove36)]⟩,
     ⟨(blockIndex 58), (blockIndex 74), mark58, mark74, template358, [
       (EN.Certificate.SharedKeys.v05033, maskMove36)]⟩] (by checked_rfl)

end Representatives6720

namespace Representatives6752


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 75), mark58, mark75, template358, [
      (EN.Certificate.SharedKeys.v05028, maskMove36)]⟩,
     ⟨(blockIndex 58), (blockIndex 76), mark58, mark76, template358, [
       (EN.Certificate.SharedKeys.v05040, maskMove36)]⟩,
     ⟨(blockIndex 58), (blockIndex 77), mark58, mark77, template359, [
       (EN.Certificate.SharedKeys.v05230, maskMove38)]⟩,
     ⟨(blockIndex 58), (blockIndex 78), mark58, mark78, template359, [
       (EN.Certificate.SharedKeys.v05307, maskMove38)]⟩,
     ⟨(blockIndex 58), (blockIndex 79), mark58, mark79, template359, [
       (EN.Certificate.SharedKeys.v05314, maskMove38)]⟩,
     ⟨(blockIndex 58), (blockIndex 80), mark58, mark80, template359, [
       (EN.Certificate.SharedKeys.v05272, maskMove38)]⟩,
     ⟨(blockIndex 58), (blockIndex 81), mark58, mark81, template359, [
       (EN.Certificate.SharedKeys.v05328, maskMove38)]⟩,
     ⟨(blockIndex 58), (blockIndex 82), mark58, mark82, template359, [
       (EN.Certificate.SharedKeys.v05321, maskMove38)]⟩,
     ⟨(blockIndex 58), (blockIndex 83), mark58, mark83, template359, [
       (EN.Certificate.SharedKeys.v05335, maskMove38)]⟩,
     ⟨(blockIndex 58), (blockIndex 84), mark58, mark84, template360, [
       (EN.Certificate.SharedKeys.v05418, maskMove39)]⟩,
     ⟨(blockIndex 58), (blockIndex 85), mark58, mark85, template360, [
       (EN.Certificate.SharedKeys.v05412, maskMove40)]⟩,
     ⟨(blockIndex 58), (blockIndex 86), mark58, mark86, template360, [
       (EN.Certificate.SharedKeys.v05424, maskMove40)]⟩,
     ⟨(blockIndex 58), (blockIndex 87), mark58, mark87, template360, [
       (EN.Certificate.SharedKeys.v05438, maskMove40)]⟩,
     ⟨(blockIndex 58), (blockIndex 88), mark58, mark88, template360, [
       (EN.Certificate.SharedKeys.v05431, maskMove40)]⟩,
     ⟨(blockIndex 58), (blockIndex 89), mark58, mark89, template360, [
       (EN.Certificate.SharedKeys.v05445, maskMove40)]⟩,
     ⟨(blockIndex 58), (blockIndex 90), mark58, mark90, template361, [
       (EN.Certificate.SharedKeys.v05548, maskMove41)]⟩,
     ⟨(blockIndex 58), (blockIndex 91), mark58, mark91, template361, [
       (EN.Certificate.SharedKeys.v05583, maskMove41)]⟩,
     ⟨(blockIndex 58), (blockIndex 92), mark58, mark92, template361, [
       (EN.Certificate.SharedKeys.v05590, maskMove41)]⟩,
     ⟨(blockIndex 58), (blockIndex 93), mark58, mark93, template361, [
       (EN.Certificate.SharedKeys.v05506, maskMove41)]⟩,
     ⟨(blockIndex 58), (blockIndex 94), mark58, mark94, template361, [
       (EN.Certificate.SharedKeys.v05611, maskMove41)]⟩,
     ⟨(blockIndex 58), (blockIndex 95), mark58, mark95, template361, [
       (EN.Certificate.SharedKeys.v05597, maskMove41)]⟩,
     ⟨(blockIndex 58), (blockIndex 96), mark58, mark96, template361, [
       (EN.Certificate.SharedKeys.v05604, maskMove41)]⟩,
     ⟨(blockIndex 58), (blockIndex 97), mark58, mark97, template362, [
       (EN.Certificate.SharedKeys.v06216, maskMove42)]⟩,
     ⟨(blockIndex 58), (blockIndex 98), mark58, mark98, template362, [
       (EN.Certificate.SharedKeys.v06258, maskMove42)]⟩,
     ⟨(blockIndex 58), (blockIndex 99), mark58, mark99, template362, [
       (EN.Certificate.SharedKeys.v06265, maskMove42)]⟩,
     ⟨(blockIndex 58), (blockIndex 100), mark58, mark100, template362, [
       (EN.Certificate.SharedKeys.v06293, maskMove42)]⟩,
     ⟨(blockIndex 58), (blockIndex 101), mark58, mark101, template362, [
       (EN.Certificate.SharedKeys.v06272, maskMove42)]⟩,
     ⟨(blockIndex 58), (blockIndex 102), mark58, mark102, template362, [
       (EN.Certificate.SharedKeys.v06279, maskMove42)]⟩,
     ⟨(blockIndex 58), (blockIndex 103), mark58, mark103, template362, [
       (EN.Certificate.SharedKeys.v06286, maskMove42)]⟩,
     ⟨(blockIndex 58), (blockIndex 104), mark58, mark104, template363, [
       (EN.Certificate.SharedKeys.v06468, maskMove43)]⟩,
     ⟨(blockIndex 58), (blockIndex 105), mark58, mark105, template363, [
       (EN.Certificate.SharedKeys.v06510, maskMove43)]⟩,
     ⟨(blockIndex 58), (blockIndex 106), mark58, mark106, template363, [
       (EN.Certificate.SharedKeys.v06517, maskMove43)]⟩] (by checked_rfl)

end Representatives6752

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives6784


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 107), mark58, mark107, template363, [
      (EN.Certificate.SharedKeys.v06419, maskMove43)]⟩,
     ⟨(blockIndex 58), (blockIndex 108), mark58, mark108, template363, [
       (EN.Certificate.SharedKeys.v06545, maskMove43)]⟩,
     ⟨(blockIndex 58), (blockIndex 109), mark58, mark109, template363, [
       (EN.Certificate.SharedKeys.v06524, maskMove43)]⟩,
     ⟨(blockIndex 58), (blockIndex 110), mark58, mark110, template363, [
       (EN.Certificate.SharedKeys.v06531, maskMove43)]⟩,
     ⟨(blockIndex 58), (blockIndex 111), mark58, mark111, template363, [
       (EN.Certificate.SharedKeys.v06538, maskMove43)]⟩,
     ⟨(blockIndex 58), (blockIndex 114), mark58, mark114, template364, [
       (EN.Certificate.SharedKeys.v00806, maskMove0)]⟩,
     ⟨(blockIndex 58), (blockIndex 115), mark58, mark115, template365, [
       (EN.Certificate.SharedKeys.v04728, maskMove44)]⟩,
     ⟨(blockIndex 58), (blockIndex 116), mark58, mark116, template364, [
       (EN.Certificate.SharedKeys.v00826, maskMove0)]⟩,
     ⟨(blockIndex 58), (blockIndex 117), mark58, mark117, template365, [
       (EN.Certificate.SharedKeys.v04707, maskMove45)]⟩,
     ⟨(blockIndex 58), (blockIndex 118), mark58, mark118, template364, [
       (EN.Certificate.SharedKeys.v00843, maskMove0)]⟩,
     ⟨(blockIndex 58), (blockIndex 119), mark58, mark119, template365, [
       (EN.Certificate.SharedKeys.v04733, maskMove44)]⟩,
     ⟨(blockIndex 58), (blockIndex 120), mark58, mark120, template365, [
       (EN.Certificate.SharedKeys.v04733, maskMove45)]⟩,
     ⟨(blockIndex 58), (blockIndex 121), mark58, mark121, template366, [
       (EN.Certificate.SharedKeys.v04765, maskMove46)]⟩,
     ⟨(blockIndex 58), (blockIndex 122), mark58, mark122, template366, [
       (EN.Certificate.SharedKeys.v04817, maskMove46)]⟩,
     ⟨(blockIndex 58), (blockIndex 123), mark58, mark123, template366, [
       (EN.Certificate.SharedKeys.v04796, maskMove46)]⟩,
     ⟨(blockIndex 58), (blockIndex 124), mark58, mark124, template366, [
       (EN.Certificate.SharedKeys.v04796, maskMove47)]⟩,
     ⟨(blockIndex 58), (blockIndex 125), mark58, mark125, template366, [
       (EN.Certificate.SharedKeys.v04823, maskMove46)]⟩,
     ⟨(blockIndex 58), (blockIndex 126), mark58, mark126, template366, [
       (EN.Certificate.SharedKeys.v04829, maskMove46)]⟩,
     ⟨(blockIndex 58), (blockIndex 127), mark58, mark127, template367, [
       (EN.Certificate.SharedKeys.v05002, maskMove48)]⟩,
     ⟨(blockIndex 58), (blockIndex 128), mark58, mark128, template367, [
       (EN.Certificate.SharedKeys.v05045, maskMove48)]⟩,
     ⟨(blockIndex 58), (blockIndex 129), mark58, mark129, template367, [
       (EN.Certificate.SharedKeys.v05020, maskMove48)]⟩,
     ⟨(blockIndex 58), (blockIndex 130), mark58, mark130, template367, [
       (EN.Certificate.SharedKeys.v05052, maskMove48)]⟩,
     ⟨(blockIndex 58), (blockIndex 131), mark58, mark131, template367, [
       (EN.Certificate.SharedKeys.v05032, maskMove49)]⟩,
     ⟨(blockIndex 58), (blockIndex 132), mark58, mark132, template367, [
       (EN.Certificate.SharedKeys.v05056, maskMove48)]⟩,
     ⟨(blockIndex 58), (blockIndex 133), mark58, mark133, template368, [
       (EN.Certificate.SharedKeys.v05235, maskMove50)]⟩,
     ⟨(blockIndex 58), (blockIndex 134), mark58, mark134, template368, [
       (EN.Certificate.SharedKeys.v05340, maskMove50)]⟩,
     ⟨(blockIndex 58), (blockIndex 135), mark58, mark135, template368, [
       (EN.Certificate.SharedKeys.v05312, maskMove50)]⟩,
     ⟨(blockIndex 58), (blockIndex 136), mark58, mark136, template368, [
       (EN.Certificate.SharedKeys.v05277, maskMove50)]⟩,
     ⟨(blockIndex 58), (blockIndex 137), mark58, mark137, template368, [
       (EN.Certificate.SharedKeys.v05354, maskMove50)]⟩,
     ⟨(blockIndex 58), (blockIndex 138), mark58, mark138, template368, [
       (EN.Certificate.SharedKeys.v05347, maskMove50)]⟩,
     ⟨(blockIndex 58), (blockIndex 139), mark58, mark139, template368, [
       (EN.Certificate.SharedKeys.v05361, maskMove50)]⟩,
     ⟨(blockIndex 58), (blockIndex 140), mark58, mark140, template369, [
       (EN.Certificate.SharedKeys.v05422, maskMove51)]⟩] (by checked_rfl)

end Representatives6784

namespace Representatives6816


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 141), mark58, mark141, template369, [
      (EN.Certificate.SharedKeys.v05450, maskMove52)]⟩,
     ⟨(blockIndex 58), (blockIndex 142), mark58, mark142, template369, [
       (EN.Certificate.SharedKeys.v05422, maskMove52)]⟩,
     ⟨(blockIndex 58), (blockIndex 143), mark58, mark143, template369, [
       (EN.Certificate.SharedKeys.v05460, maskMove52)]⟩,
     ⟨(blockIndex 58), (blockIndex 144), mark58, mark144, template369, [
       (EN.Certificate.SharedKeys.v05455, maskMove52)]⟩,
     ⟨(blockIndex 58), (blockIndex 145), mark58, mark145, template369, [
       (EN.Certificate.SharedKeys.v05460, maskMove51)]⟩,
     ⟨(blockIndex 58), (blockIndex 146), mark58, mark146, template370, [
       (EN.Certificate.SharedKeys.v05554, maskMove53)]⟩,
     ⟨(blockIndex 58), (blockIndex 147), mark58, mark147, template370, [
       (EN.Certificate.SharedKeys.v05617, maskMove53)]⟩,
     ⟨(blockIndex 58), (blockIndex 148), mark58, mark148, template370, [
       (EN.Certificate.SharedKeys.v05589, maskMove53)]⟩,
     ⟨(blockIndex 58), (blockIndex 149), mark58, mark149, template370, [
       (EN.Certificate.SharedKeys.v05512, maskMove53)]⟩,
     ⟨(blockIndex 58), (blockIndex 150), mark58, mark150, template370, [
       (EN.Certificate.SharedKeys.v05638, maskMove53)]⟩,
     ⟨(blockIndex 58), (blockIndex 151), mark58, mark151, template370, [
       (EN.Certificate.SharedKeys.v05624, maskMove53)]⟩,
     ⟨(blockIndex 58), (blockIndex 152), mark58, mark152, template370, [
       (EN.Certificate.SharedKeys.v05631, maskMove53)]⟩,
     ⟨(blockIndex 58), (blockIndex 153), mark58, mark153, template371, [
       (EN.Certificate.SharedKeys.v06222, maskMove54)]⟩,
     ⟨(blockIndex 58), (blockIndex 154), mark58, mark154, template371, [
       (EN.Certificate.SharedKeys.v06299, maskMove54)]⟩,
     ⟨(blockIndex 58), (blockIndex 155), mark58, mark155, template371, [
       (EN.Certificate.SharedKeys.v06264, maskMove54)]⟩,
     ⟨(blockIndex 58), (blockIndex 156), mark58, mark156, template371, [
       (EN.Certificate.SharedKeys.v06327, maskMove54)]⟩,
     ⟨(blockIndex 58), (blockIndex 157), mark58, mark157, template371, [
       (EN.Certificate.SharedKeys.v06306, maskMove54)]⟩,
     ⟨(blockIndex 58), (blockIndex 158), mark58, mark158, template371, [
       (EN.Certificate.SharedKeys.v06313, maskMove54)]⟩,
     ⟨(blockIndex 58), (blockIndex 159), mark58, mark159, template371, [
       (EN.Certificate.SharedKeys.v06320, maskMove54)]⟩,
     ⟨(blockIndex 58), (blockIndex 160), mark58, mark160, template372, [
       (EN.Certificate.SharedKeys.v06474, maskMove55)]⟩,
     ⟨(blockIndex 58), (blockIndex 161), mark58, mark161, template372, [
       (EN.Certificate.SharedKeys.v06551, maskMove55)]⟩,
     ⟨(blockIndex 58), (blockIndex 162), mark58, mark162, template372, [
       (EN.Certificate.SharedKeys.v06516, maskMove55)]⟩,
     ⟨(blockIndex 58), (blockIndex 163), mark58, mark163, template372, [
       (EN.Certificate.SharedKeys.v06425, maskMove55)]⟩,
     ⟨(blockIndex 58), (blockIndex 164), mark58, mark164, template372, [
       (EN.Certificate.SharedKeys.v06579, maskMove55)]⟩,
     ⟨(blockIndex 58), (blockIndex 165), mark58, mark165, template372, [
       (EN.Certificate.SharedKeys.v06558, maskMove55)]⟩,
     ⟨(blockIndex 58), (blockIndex 166), mark58, mark166, template372, [
       (EN.Certificate.SharedKeys.v06565, maskMove55)]⟩,
     ⟨(blockIndex 58), (blockIndex 167), mark58, mark167, template372, [
       (EN.Certificate.SharedKeys.v06572, maskMove55)]⟩,
     ⟨(blockIndex 58), (blockIndex 168), mark58, mark168, template373, [
       (EN.Certificate.SharedKeys.v07019, maskMove56)]⟩,
     ⟨(blockIndex 58), (blockIndex 169), mark58, mark169, template373, [
       (EN.Certificate.SharedKeys.v07039, maskMove56)]⟩,
     ⟨(blockIndex 58), (blockIndex 170), mark58, mark170, template373, [
       (EN.Certificate.SharedKeys.v07045, maskMove57)]⟩,
     ⟨(blockIndex 58), (blockIndex 171), mark58, mark171, template373, [
       (EN.Certificate.SharedKeys.v07066, maskMove56)]⟩,
     ⟨(blockIndex 58), (blockIndex 172), mark58, mark172, template373, [
       (EN.Certificate.SharedKeys.v07052, maskMove56)]⟩] (by checked_rfl)

end Representatives6816

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives6848


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 173), mark58, mark173, template373, [
      (EN.Certificate.SharedKeys.v07059, maskMove56)]⟩,
     ⟨(blockIndex 58), (blockIndex 174), mark58, mark174, template374, [
       (EN.Certificate.SharedKeys.v07137, maskMove58)]⟩,
     ⟨(blockIndex 58), (blockIndex 175), mark58, mark175, template374, [
       (EN.Certificate.SharedKeys.v07157, maskMove58)]⟩,
     ⟨(blockIndex 58), (blockIndex 176), mark58, mark176, template374, [
       (EN.Certificate.SharedKeys.v07163, maskMove59)]⟩,
     ⟨(blockIndex 58), (blockIndex 177), mark58, mark177, template374, [
       (EN.Certificate.SharedKeys.v07111, maskMove58)]⟩,
     ⟨(blockIndex 58), (blockIndex 178), mark58, mark178, template374, [
       (EN.Certificate.SharedKeys.v07184, maskMove58)]⟩,
     ⟨(blockIndex 58), (blockIndex 179), mark58, mark179, template374, [
       (EN.Certificate.SharedKeys.v07170, maskMove58)]⟩,
     ⟨(blockIndex 58), (blockIndex 180), mark58, mark180, template374, [
       (EN.Certificate.SharedKeys.v07177, maskMove58)]⟩,
     ⟨(blockIndex 58), (blockIndex 181), mark58, mark181, template375, [
       (EN.Certificate.SharedKeys.v07415, maskMove60)]⟩,
     ⟨(blockIndex 58), (blockIndex 182), mark58, mark182, template375, [
       (EN.Certificate.SharedKeys.v07440, maskMove60)]⟩,
     ⟨(blockIndex 58), (blockIndex 183), mark58, mark183, template375, [
       (EN.Certificate.SharedKeys.v07446, maskMove61)]⟩,
     ⟨(blockIndex 58), (blockIndex 184), mark58, mark184, template375, [
       (EN.Certificate.SharedKeys.v07464, maskMove60)]⟩,
     ⟨(blockIndex 58), (blockIndex 185), mark58, mark185, template375, [
       (EN.Certificate.SharedKeys.v07427, maskMove62)]⟩,
     ⟨(blockIndex 58), (blockIndex 186), mark58, mark186, template375, [
       (EN.Certificate.SharedKeys.v07453, maskMove60)]⟩,
     ⟨(blockIndex 58), (blockIndex 187), mark58, mark187, template375, [
       (EN.Certificate.SharedKeys.v07458, maskMove63)]⟩,
     ⟨(blockIndex 58), (blockIndex 188), mark58, mark188, template376, [
       (EN.Certificate.SharedKeys.v07505, maskMove64)]⟩,
     ⟨(blockIndex 58), (blockIndex 189), mark58, mark189, template376, [
       (EN.Certificate.SharedKeys.v07530, maskMove64)]⟩,
     ⟨(blockIndex 58), (blockIndex 190), mark58, mark190, template376, [
       (EN.Certificate.SharedKeys.v07536, maskMove65)]⟩,
     ⟨(blockIndex 58), (blockIndex 191), mark58, mark191, template376, [
       (EN.Certificate.SharedKeys.v07487, maskMove64)]⟩,
     ⟨(blockIndex 58), (blockIndex 192), mark58, mark192, template376, [
       (EN.Certificate.SharedKeys.v07554, maskMove64)]⟩,
     ⟨(blockIndex 58), (blockIndex 193), mark58, mark193, template376, [
       (EN.Certificate.SharedKeys.v07517, maskMove66)]⟩,
     ⟨(blockIndex 58), (blockIndex 194), mark58, mark194, template376, [
       (EN.Certificate.SharedKeys.v07543, maskMove64)]⟩,
     ⟨(blockIndex 58), (blockIndex 195), mark58, mark195, template376, [
       (EN.Certificate.SharedKeys.v07548, maskMove67)]⟩,
     ⟨(blockIndex 58), (blockIndex 196), mark58, mark196, template377, [
       (EN.Certificate.SharedKeys.v07572, maskMove68)]⟩,
     ⟨(blockIndex 58), (blockIndex 197), mark58, mark197, template377, [
       (EN.Certificate.SharedKeys.v07596, maskMove68)]⟩,
     ⟨(blockIndex 58), (blockIndex 198), mark58, mark198, template377, [
       (EN.Certificate.SharedKeys.v07602, maskMove69)]⟩,
     ⟨(blockIndex 58), (blockIndex 199), mark58, mark199, template377, [
       (EN.Certificate.SharedKeys.v07618, maskMove68)]⟩,
     ⟨(blockIndex 58), (blockIndex 200), mark58, mark200, template377, [
       (EN.Certificate.SharedKeys.v07583, maskMove70)]⟩,
     ⟨(blockIndex 58), (blockIndex 201), mark58, mark201, template377, [
       (EN.Certificate.SharedKeys.v07609, maskMove68)]⟩,
     ⟨(blockIndex 58), (blockIndex 202), mark58, mark202, template377, [
       (EN.Certificate.SharedKeys.v07613, maskMove71)]⟩,
     ⟨(blockIndex 58), (blockIndex 203), mark58, mark203, template378, [
       (EN.Certificate.SharedKeys.v07656, maskMove72)]⟩,
     ⟨(blockIndex 58), (blockIndex 204), mark58, mark204, template378, [
       (EN.Certificate.SharedKeys.v07680, maskMove72)]⟩] (by checked_rfl)

end Representatives6848

namespace Representatives6880


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 205), mark58, mark205, template378, [
      (EN.Certificate.SharedKeys.v07686, maskMove73)]⟩,
     ⟨(blockIndex 58), (blockIndex 206), mark58, mark206, template378, [
       (EN.Certificate.SharedKeys.v07639, maskMove72)]⟩,
     ⟨(blockIndex 58), (blockIndex 207), mark58, mark207, template378, [
       (EN.Certificate.SharedKeys.v07702, maskMove72)]⟩,
     ⟨(blockIndex 58), (blockIndex 208), mark58, mark208, template378, [
       (EN.Certificate.SharedKeys.v07667, maskMove74)]⟩,
     ⟨(blockIndex 58), (blockIndex 209), mark58, mark209, template378, [
       (EN.Certificate.SharedKeys.v07693, maskMove72)]⟩,
     ⟨(blockIndex 58), (blockIndex 210), mark58, mark210, template378, [
       (EN.Certificate.SharedKeys.v07697, maskMove75)]⟩,
     ⟨(blockIndex 58), (blockIndex 211), mark58, mark211, template379, [
       (EN.Certificate.SharedKeys.v07830, maskMove76)]⟩,
     ⟨(blockIndex 58), (blockIndex 212), mark58, mark212, template379, [
       (EN.Certificate.SharedKeys.v07843, maskMove76)]⟩,
     ⟨(blockIndex 58), (blockIndex 213), mark58, mark213, template379, [
       (EN.Certificate.SharedKeys.v07849, maskMove77)]⟩,
     ⟨(blockIndex 58), (blockIndex 214), mark58, mark214, template379, [
       (EN.Certificate.SharedKeys.v07856, maskMove76)]⟩,
     ⟨(blockIndex 58), (blockIndex 215), mark58, mark215, template379, [
       (EN.Certificate.SharedKeys.v07738, maskMove76)]⟩,
     ⟨(blockIndex 58), (blockIndex 216), mark58, mark216, template379, [
       (EN.Certificate.SharedKeys.v07770, maskMove76)]⟩,
     ⟨(blockIndex 58), (blockIndex 217), mark58, mark217, template379, [
       (EN.Certificate.SharedKeys.v07803, maskMove76)]⟩,
     ⟨(blockIndex 58), (blockIndex 218), mark58, mark218, template379, [
       (EN.Certificate.SharedKeys.v07809, maskMove77)]⟩,
     ⟨(blockIndex 58), (blockIndex 219), mark58, mark219, template380, [
       (EN.Certificate.SharedKeys.v08030, maskMove78)]⟩,
     ⟨(blockIndex 58), (blockIndex 220), mark58, mark220, template380, [
       (EN.Certificate.SharedKeys.v08043, maskMove78)]⟩,
     ⟨(blockIndex 58), (blockIndex 221), mark58, mark221, template380, [
       (EN.Certificate.SharedKeys.v08049, maskMove79)]⟩,
     ⟨(blockIndex 58), (blockIndex 222), mark58, mark222, template380, [
       (EN.Certificate.SharedKeys.v07900, maskMove78)]⟩,
     ⟨(blockIndex 58), (blockIndex 223), mark58, mark223, template380, [
       (EN.Certificate.SharedKeys.v08056, maskMove78)]⟩,
     ⟨(blockIndex 58), (blockIndex 224), mark58, mark224, template380, [
       (EN.Certificate.SharedKeys.v07938, maskMove78)]⟩,
     ⟨(blockIndex 58), (blockIndex 225), mark58, mark225, template380, [
       (EN.Certificate.SharedKeys.v07970, maskMove78)]⟩,
     ⟨(blockIndex 58), (blockIndex 226), mark58, mark226, template380, [
       (EN.Certificate.SharedKeys.v08003, maskMove78)]⟩,
     ⟨(blockIndex 58), (blockIndex 227), mark58, mark227, template380, [
       (EN.Certificate.SharedKeys.v08009, maskMove79)]⟩,
     ⟨(blockIndex 59), (blockIndex 59), mark59, mark59, template381, [
       (EN.Certificate.SharedKeys.v16214, maskMove258), (EN.Certificate.SharedKeys.v21627,
       maskMove906)]⟩,
     ⟨(blockIndex 59), (blockIndex 60), mark59, mark60, template382, [
       (EN.Certificate.SharedKeys.v04711, maskMove33)]⟩,
     ⟨(blockIndex 59), (blockIndex 61), mark59, mark61, template381, [
       (EN.Certificate.SharedKeys.v16217, maskMove258), (EN.Certificate.SharedKeys.v21628,
       maskMove906)]⟩,
     ⟨(blockIndex 59), (blockIndex 62), mark59, mark62, template382, [
       (EN.Certificate.SharedKeys.v04725, maskMove33)]⟩,
     ⟨(blockIndex 59), (blockIndex 63), mark59, mark63, template381, [
       (EN.Certificate.SharedKeys.v16218, maskMove258), (EN.Certificate.SharedKeys.v21629,
       maskMove906)]⟩,
     ⟨(blockIndex 59), (blockIndex 64), mark59, mark64, template381, [
       (EN.Certificate.SharedKeys.v16215, maskMove259), (EN.Certificate.SharedKeys.v21630,
       maskMove907)]⟩,
     ⟨(blockIndex 59), (blockIndex 65), mark59, mark65, template383, [
       (EN.Certificate.SharedKeys.v16695, maskMove260), (EN.Certificate.SharedKeys.v21644,
       maskMove908)]⟩,
     ⟨(blockIndex 59), (blockIndex 66), mark59, mark66, template383, [
       (EN.Certificate.SharedKeys.v16694, maskMove260), (EN.Certificate.SharedKeys.v21649,
       maskMove908)]⟩,
     ⟨(blockIndex 59), (blockIndex 67), mark59, mark67, template383, [
       (EN.Certificate.SharedKeys.v16697, maskMove260), (EN.Certificate.SharedKeys.v21651,
       maskMove908)]⟩] (by checked_rfl)

end Representatives6880

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives6912


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 68), mark59, mark68, template383, [
      (EN.Certificate.SharedKeys.v16696, maskMove260), (EN.Certificate.SharedKeys.v21650,
      maskMove908)]⟩,
     ⟨(blockIndex 59), (blockIndex 69), mark59, mark69, template383, [
       (EN.Certificate.SharedKeys.v16700, maskMove260), (EN.Certificate.SharedKeys.v21652,
       maskMove908)]⟩,
     ⟨(blockIndex 59), (blockIndex 70), mark59, mark70, template383, [
       (EN.Certificate.SharedKeys.v16698, maskMove260), (EN.Certificate.SharedKeys.v21653,
       maskMove908)]⟩,
     ⟨(blockIndex 59), (blockIndex 71), mark59, mark71, template384, [
       (EN.Certificate.SharedKeys.v16862, maskMove263), (EN.Certificate.SharedKeys.v21802,
       maskMove915)]⟩,
     ⟨(blockIndex 59), (blockIndex 72), mark59, mark72, template384, [
       (EN.Certificate.SharedKeys.v16859, maskMove264), (EN.Certificate.SharedKeys.v21806,
       maskMove915)]⟩,
     ⟨(blockIndex 59), (blockIndex 73), mark59, mark73, template384, [
       (EN.Certificate.SharedKeys.v16865, maskMove264), (EN.Certificate.SharedKeys.v21807,
       maskMove915)]⟩,
     ⟨(blockIndex 59), (blockIndex 74), mark59, mark74, template384, [
       (EN.Certificate.SharedKeys.v16864, maskMove264), (EN.Certificate.SharedKeys.v21809,
       maskMove915)]⟩,
     ⟨(blockIndex 59), (blockIndex 75), mark59, mark75, template384, [
       (EN.Certificate.SharedKeys.v16863, maskMove264), (EN.Certificate.SharedKeys.v21808,
       maskMove915)]⟩,
     ⟨(blockIndex 59), (blockIndex 76), mark59, mark76, template384, [
       (EN.Certificate.SharedKeys.v16860, maskMove264), (EN.Certificate.SharedKeys.v21810,
       maskMove915)]⟩,
     ⟨(blockIndex 59), (blockIndex 77), mark59, mark77, template385, [
       (EN.Certificate.SharedKeys.v17943, maskMove266), (EN.Certificate.SharedKeys.v21860,
       maskMove919)]⟩,
     ⟨(blockIndex 59), (blockIndex 78), mark59, mark78, template385, [
       (EN.Certificate.SharedKeys.v17942, maskMove267), (EN.Certificate.SharedKeys.v21875,
       maskMove919)]⟩,
     ⟨(blockIndex 59), (blockIndex 79), mark59, mark79, template385, [
       (EN.Certificate.SharedKeys.v17945, maskMove267), (EN.Certificate.SharedKeys.v21876,
       maskMove919)]⟩,
     ⟨(blockIndex 59), (blockIndex 80), mark59, mark80, template385, [
       (EN.Certificate.SharedKeys.v17944, maskMove267), (EN.Certificate.SharedKeys.v21868,
       maskMove919)]⟩,
     ⟨(blockIndex 59), (blockIndex 81), mark59, mark81, template385, [
       (EN.Certificate.SharedKeys.v17949, maskMove267), (EN.Certificate.SharedKeys.v21878,
       maskMove919)]⟩,
     ⟨(blockIndex 59), (blockIndex 82), mark59, mark82, template385, [
       (EN.Certificate.SharedKeys.v17948, maskMove267), (EN.Certificate.SharedKeys.v21877,
       maskMove919)]⟩,
     ⟨(blockIndex 59), (blockIndex 83), mark59, mark83, template385, [
       (EN.Certificate.SharedKeys.v17946, maskMove267), (EN.Certificate.SharedKeys.v21879,
       maskMove919)]⟩,
     ⟨(blockIndex 59), (blockIndex 84), mark59, mark84, template386, [
       (EN.Certificate.SharedKeys.v17976, maskMove274), (EN.Certificate.SharedKeys.v22146,
       maskMove928)]⟩,
     ⟨(blockIndex 59), (blockIndex 85), mark59, mark85, template386, [
       (EN.Certificate.SharedKeys.v17975, maskMove274), (EN.Certificate.SharedKeys.v22145,
       maskMove928)]⟩,
     ⟨(blockIndex 59), (blockIndex 86), mark59, mark86, template386, [
       (EN.Certificate.SharedKeys.v17977, maskMove274), (EN.Certificate.SharedKeys.v22147,
       maskMove928)]⟩,
     ⟨(blockIndex 59), (blockIndex 87), mark59, mark87, template386, [
       (EN.Certificate.SharedKeys.v17978, maskMove275), (EN.Certificate.SharedKeys.v22149,
       maskMove928)]⟩,
     ⟨(blockIndex 59), (blockIndex 88), mark59, mark88, template386, [
       (EN.Certificate.SharedKeys.v17978, maskMove274), (EN.Certificate.SharedKeys.v22148,
       maskMove928)]⟩,
     ⟨(blockIndex 59), (blockIndex 89), mark59, mark89, template386, [
       (EN.Certificate.SharedKeys.v17976, maskMove275), (EN.Certificate.SharedKeys.v22150,
       maskMove928)]⟩,
     ⟨(blockIndex 59), (blockIndex 90), mark59, mark90, template387, [
       (EN.Certificate.SharedKeys.v18085, maskMove277), (EN.Certificate.SharedKeys.v22236,
       maskMove931)]⟩,
     ⟨(blockIndex 59), (blockIndex 91), mark59, mark91, template387, [
       (EN.Certificate.SharedKeys.v18083, maskMove277), (EN.Certificate.SharedKeys.v22235,
       maskMove931)]⟩,
     ⟨(blockIndex 59), (blockIndex 92), mark59, mark92, template387, [
       (EN.Certificate.SharedKeys.v18086, maskMove277), (EN.Certificate.SharedKeys.v22237,
       maskMove931)]⟩,
     ⟨(blockIndex 59), (blockIndex 93), mark59, mark93, template387, [
       (EN.Certificate.SharedKeys.v18084, maskMove277), (EN.Certificate.SharedKeys.v22227,
       maskMove931)]⟩,
     ⟨(blockIndex 59), (blockIndex 94), mark59, mark94, template387, [
       (EN.Certificate.SharedKeys.v18090, maskMove277), (EN.Certificate.SharedKeys.v22239,
       maskMove931)]⟩,
     ⟨(blockIndex 59), (blockIndex 95), mark59, mark95, template387, [
       (EN.Certificate.SharedKeys.v18089, maskMove277), (EN.Certificate.SharedKeys.v22238,
       maskMove931)]⟩,
     ⟨(blockIndex 59), (blockIndex 96), mark59, mark96, template387, [
       (EN.Certificate.SharedKeys.v18087, maskMove277), (EN.Certificate.SharedKeys.v22240,
       maskMove931)]⟩,
     ⟨(blockIndex 59), (blockIndex 97), mark59, mark97, template388, [
       (EN.Certificate.SharedKeys.v21802, maskMove287), (EN.Certificate.SharedKeys.v24213,
       maskMove938)]⟩,
     ⟨(blockIndex 59), (blockIndex 98), mark59, mark98, template388, [
       (EN.Certificate.SharedKeys.v21801, maskMove287), (EN.Certificate.SharedKeys.v24212,
       maskMove939)]⟩,
     ⟨(blockIndex 59), (blockIndex 99), mark59, mark99, template388, [
       (EN.Certificate.SharedKeys.v21803, maskMove287), (EN.Certificate.SharedKeys.v24214,
       maskMove939)]⟩] (by checked_rfl)

end Representatives6912

namespace Representatives6944


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 100), mark59, mark100, template388, [
      (EN.Certificate.SharedKeys.v21805, maskMove288), (EN.Certificate.SharedKeys.v24220,
      maskMove939)]⟩,
     ⟨(blockIndex 59), (blockIndex 101), mark59, mark101, template388, [
       (EN.Certificate.SharedKeys.v21804, maskMove287), (EN.Certificate.SharedKeys.v24216,
       maskMove939)]⟩,
     ⟨(blockIndex 59), (blockIndex 102), mark59, mark102, template388, [
       (EN.Certificate.SharedKeys.v21805, maskMove287), (EN.Certificate.SharedKeys.v24217,
       maskMove939)]⟩,
     ⟨(blockIndex 59), (blockIndex 103), mark59, mark103, template388, [
       (EN.Certificate.SharedKeys.v21802, maskMove288), (EN.Certificate.SharedKeys.v24215,
       maskMove939)]⟩,
     ⟨(blockIndex 59), (blockIndex 104), mark59, mark104, template389, [
       (EN.Certificate.SharedKeys.v21860, maskMove290), (EN.Certificate.SharedKeys.v24244,
       maskMove942)]⟩,
     ⟨(blockIndex 59), (blockIndex 105), mark59, mark105, template389, [
       (EN.Certificate.SharedKeys.v21858, maskMove290), (EN.Certificate.SharedKeys.v24243,
       maskMove943)]⟩,
     ⟨(blockIndex 59), (blockIndex 106), mark59, mark106, template389, [
       (EN.Certificate.SharedKeys.v21861, maskMove290), (EN.Certificate.SharedKeys.v24245,
       maskMove943)]⟩,
     ⟨(blockIndex 59), (blockIndex 107), mark59, mark107, template389, [
       (EN.Certificate.SharedKeys.v21859, maskMove290), (EN.Certificate.SharedKeys.v24238,
       maskMove943)]⟩,
     ⟨(blockIndex 59), (blockIndex 108), mark59, mark108, template389, [
       (EN.Certificate.SharedKeys.v21866, maskMove290), (EN.Certificate.SharedKeys.v24251,
       maskMove943)]⟩,
     ⟨(blockIndex 59), (blockIndex 109), mark59, mark109, template389, [
       (EN.Certificate.SharedKeys.v21864, maskMove290), (EN.Certificate.SharedKeys.v24247,
       maskMove943)]⟩,
     ⟨(blockIndex 59), (blockIndex 110), mark59, mark110, template389, [
       (EN.Certificate.SharedKeys.v21865, maskMove290), (EN.Certificate.SharedKeys.v24248,
       maskMove943)]⟩,
     ⟨(blockIndex 59), (blockIndex 111), mark59, mark111, template389, [
       (EN.Certificate.SharedKeys.v21862, maskMove290), (EN.Certificate.SharedKeys.v24246,
       maskMove943)]⟩,
     ⟨(blockIndex 59), (blockIndex 114), mark59, mark114, template391, [
       (EN.Certificate.SharedKeys.v04695, maskMove33)]⟩,
     ⟨(blockIndex 59), (blockIndex 115), mark59, mark115, template390, [
       (EN.Certificate.SharedKeys.v17918, maskMove387), (EN.Certificate.SharedKeys.v24467,
       maskMove1027)]⟩,
     ⟨(blockIndex 59), (blockIndex 117), mark59, mark117, template390, [
       (EN.Certificate.SharedKeys.v17920, maskMove390), (EN.Certificate.SharedKeys.v24468,
       maskMove1028)]⟩,
     ⟨(blockIndex 59), (blockIndex 118), mark59, mark118, template391, [
       (EN.Certificate.SharedKeys.v04721, maskMove33)]⟩,
     ⟨(blockIndex 59), (blockIndex 119), mark59, mark119, template390, [
       (EN.Certificate.SharedKeys.v17921, maskMove387), (EN.Certificate.SharedKeys.v24472,
       maskMove1027)]⟩,
     ⟨(blockIndex 59), (blockIndex 120), mark59, mark120, template390, [
       (EN.Certificate.SharedKeys.v17921, maskMove389), (EN.Certificate.SharedKeys.v24470,
       maskMove1027)]⟩,
     ⟨(blockIndex 59), (blockIndex 121), mark59, mark121, template392, [
       (EN.Certificate.SharedKeys.v21754, maskMove391), (EN.Certificate.SharedKeys.v24489,
       maskMove1029)]⟩,
     ⟨(blockIndex 59), (blockIndex 122), mark59, mark122, template392, [
       (EN.Certificate.SharedKeys.v21752, maskMove393), (EN.Certificate.SharedKeys.v24495,
       maskMove1029)]⟩,
     ⟨(blockIndex 59), (blockIndex 123), mark59, mark123, template392, [
       (EN.Certificate.SharedKeys.v21756, maskMove393), (EN.Certificate.SharedKeys.v24496,
       maskMove1029)]⟩,
     ⟨(blockIndex 59), (blockIndex 124), mark59, mark124, template392, [
       (EN.Certificate.SharedKeys.v21756, maskMove394), (EN.Certificate.SharedKeys.v24482,
       maskMove1029)]⟩,
     ⟨(blockIndex 59), (blockIndex 125), mark59, mark125, template392, [
       (EN.Certificate.SharedKeys.v21755, maskMove393), (EN.Certificate.SharedKeys.v24500,
       maskMove1029)]⟩,
     ⟨(blockIndex 59), (blockIndex 126), mark59, mark126, template392, [
       (EN.Certificate.SharedKeys.v21757, maskMove393), (EN.Certificate.SharedKeys.v24498,
       maskMove1029)]⟩,
     ⟨(blockIndex 59), (blockIndex 127), mark59, mark127, template393, [
       (EN.Certificate.SharedKeys.v18058, maskMove401), (EN.Certificate.SharedKeys.v24628,
       maskMove1032)]⟩,
     ⟨(blockIndex 59), (blockIndex 128), mark59, mark128, template393, [
       (EN.Certificate.SharedKeys.v18073, maskMove401), (EN.Certificate.SharedKeys.v24635,
       maskMove1032)]⟩,
     ⟨(blockIndex 59), (blockIndex 129), mark59, mark129, template393, [
       (EN.Certificate.SharedKeys.v18075, maskMove401), (EN.Certificate.SharedKeys.v24636,
       maskMove1032)]⟩,
     ⟨(blockIndex 59), (blockIndex 130), mark59, mark130, template393, [
       (EN.Certificate.SharedKeys.v18069, maskMove401), (EN.Certificate.SharedKeys.v24639,
       maskMove1032)]⟩,
     ⟨(blockIndex 59), (blockIndex 131), mark59, mark131, template393, [
       (EN.Certificate.SharedKeys.v18064, maskMove401), (EN.Certificate.SharedKeys.v24631,
       maskMove1033)]⟩,
     ⟨(blockIndex 59), (blockIndex 132), mark59, mark132, template393, [
       (EN.Certificate.SharedKeys.v18076, maskMove401), (EN.Certificate.SharedKeys.v24638,
       maskMove1032)]⟩,
     ⟨(blockIndex 59), (blockIndex 133), mark59, mark133, template394, [
       (EN.Certificate.SharedKeys.v21825, maskMove404), (EN.Certificate.SharedKeys.v24655,
       maskMove1035)]⟩,
     ⟨(blockIndex 59), (blockIndex 134), mark59, mark134, template394, [
       (EN.Certificate.SharedKeys.v21843, maskMove404), (EN.Certificate.SharedKeys.v24662,
       maskMove1035)]⟩] (by checked_rfl)

end Representatives6944

end EN.Certificate.ReplayFlagActions.Block313
end
end
end
end
