/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block340.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock340FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock340MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock340TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P028

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GroupedProofsBlock340.B0000 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives0000


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 0), mark0, mark0, template0, [
      (EN.Certificate.SharedKeys.v00683, maskMove5)]⟩,
     ⟨(blockIndex 0), (blockIndex 1), mark0, mark1, template0, [
       (EN.Certificate.SharedKeys.v00706, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 3), mark0, mark3, template0, [
       (EN.Certificate.SharedKeys.v00697, maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 5), mark0, mark5, template0, [
       (EN.Certificate.SharedKeys.v00718, maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 6), mark0, mark6, template1, [
       (EN.Certificate.SharedKeys.v00687, maskMove5)]⟩,
     ⟨(blockIndex 0), (blockIndex 7), mark0, mark7, template2, [
       (EN.Certificate.SharedKeys.v02287, maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 8), mark0, mark8, template1, [
       (EN.Certificate.SharedKeys.v00713, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 9), mark0, mark9, template2, [
       (EN.Certificate.SharedKeys.v02303, maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 12), mark0, mark12, template2, [
       (EN.Certificate.SharedKeys.v02319, maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 13), mark0, mark13, template1, [
       (EN.Certificate.SharedKeys.v00700, maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 14), mark0, mark14, template2, [
       (EN.Certificate.SharedKeys.v02339, maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 17), mark0, mark17, template1, [
       (EN.Certificate.SharedKeys.v00719, maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 18), mark0, mark18, template2, [
       (EN.Certificate.SharedKeys.v02356, maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 19), mark0, mark19, template3, [
       (EN.Certificate.SharedKeys.v00690, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 20), mark0, mark20, template4, [
       (EN.Certificate.SharedKeys.v02283, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 21), mark0, mark21, template3, [
       (EN.Certificate.SharedKeys.v00709, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 22), mark0, mark22, template4, [
       (EN.Certificate.SharedKeys.v02334, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 25), mark0, mark25, template3, [
       (EN.Certificate.SharedKeys.v00709, maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 26), mark0, mark26, template4, [
       (EN.Certificate.SharedKeys.v02298, maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 29), mark0, mark29, template4, [
       (EN.Certificate.SharedKeys.v02315, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 30), mark0, mark30, template3, [
       (EN.Certificate.SharedKeys.v00721, maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 31), mark0, mark31, template4, [
       (EN.Certificate.SharedKeys.v02352, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 32), mark0, mark32, template5, [
       (EN.Certificate.SharedKeys.v03281, maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 33), mark0, mark33, template5, [
       (EN.Certificate.SharedKeys.v03301, maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 35), mark0, mark35, template5, [
       (EN.Certificate.SharedKeys.v03318, maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 36), mark0, mark36, template5, [
       (EN.Certificate.SharedKeys.v03296, maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 38), mark0, mark38, template5, [
       (EN.Certificate.SharedKeys.v03314, maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 39), mark0, mark39, template5, [
       (EN.Certificate.SharedKeys.v03330, maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 40), mark0, mark40, template6, [
       (EN.Certificate.SharedKeys.v00684, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 41), mark0, mark41, template7, [
       (EN.Certificate.SharedKeys.v02394, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 42), mark0, mark42, template6, [
       (EN.Certificate.SharedKeys.v00709, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 43), mark0, mark43, template7, [
       (EN.Certificate.SharedKeys.v02334, maskMove38)]⟩] (by checked_rfl)

/-- The checked representative for flag-pair orbit 0. -/
noncomputable def representative0 : VerifiedFlagAction.Representative block root flagsPresent :=
  representativesPart[0]' (by decide +kernel)

end Representatives0000

namespace Representatives0032


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 44), mark0, mark44, template6, [
      (EN.Certificate.SharedKeys.v00707, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 45), mark0, mark45, template7, [
       (EN.Certificate.SharedKeys.v02411, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 46), mark0, mark46, template6, [
       (EN.Certificate.SharedKeys.v00703, maskMove5)]⟩,
     ⟨(blockIndex 0), (blockIndex 47), mark0, mark47, template7, [
       (EN.Certificate.SharedKeys.v02330, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 48), mark0, mark48, template6, [
       (EN.Certificate.SharedKeys.v00698, maskMove11)]⟩,
     ⟨(blockIndex 0), (blockIndex 49), mark0, mark49, template7, [
       (EN.Certificate.SharedKeys.v02407, maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 50), mark0, mark50, template6, [
       (EN.Certificate.SharedKeys.v00723, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 51), mark0, mark51, template7, [
       (EN.Certificate.SharedKeys.v02348, maskMove43)]⟩,
     ⟨(blockIndex 0), (blockIndex 52), mark0, mark52, template7, [
       (EN.Certificate.SharedKeys.v02378, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 53), mark0, mark53, template8, [
       (EN.Certificate.SharedKeys.v03350, maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 54), mark0, mark54, template8, [
       (EN.Certificate.SharedKeys.v03301, maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 55), mark0, mark55, template8, [
       (EN.Certificate.SharedKeys.v03367, maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 56), mark0, mark56, template8, [
       (EN.Certificate.SharedKeys.v03387, maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 57), mark0, mark57, template8, [
       (EN.Certificate.SharedKeys.v03403, maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 58), mark0, mark58, template8, [
       (EN.Certificate.SharedKeys.v03458, maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 59), mark0, mark59, template8, [
       (EN.Certificate.SharedKeys.v03416, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 60), mark0, mark60, template8, [
       (EN.Certificate.SharedKeys.v03437, maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 61), mark0, mark61, template9, [
       (EN.Certificate.SharedKeys.v03341, maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 62), mark0, mark62, template9, [
       (EN.Certificate.SharedKeys.v03399, maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 63), mark0, mark63, template9, [
       (EN.Certificate.SharedKeys.v03449, maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 64), mark0, mark64, template9, [
       (EN.Certificate.SharedKeys.v03292, maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 65), mark0, mark65, template9, [
       (EN.Certificate.SharedKeys.v03359, maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 66), mark0, mark66, template9, [
       (EN.Certificate.SharedKeys.v03378, maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 67), mark0, mark67, template9, [
       (EN.Certificate.SharedKeys.v03412, maskMove51)]⟩,
     ⟨(blockIndex 0), (blockIndex 68), mark0, mark68, template9, [
       (EN.Certificate.SharedKeys.v03428, maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 69), mark0, mark69, template10, [
       (EN.Certificate.SharedKeys.v03648, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 70), mark0, mark70, template10, [
       (EN.Certificate.SharedKeys.v03661, maskMove52)]⟩,
     ⟨(blockIndex 0), (blockIndex 71), mark0, mark71, template10, [
       (EN.Certificate.SharedKeys.v03680, maskMove52)]⟩,
     ⟨(blockIndex 0), (blockIndex 72), mark0, mark72, template10, [
       (EN.Certificate.SharedKeys.v03680, maskMove53)]⟩,
     ⟨(blockIndex 0), (blockIndex 73), mark0, mark73, template10, [
       (EN.Certificate.SharedKeys.v03657, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 74), mark0, mark74, template10, [
       (EN.Certificate.SharedKeys.v03675, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 75), mark0, mark75, template10, [
       (EN.Certificate.SharedKeys.v03675, maskMove57)]⟩] (by checked_rfl)

end Representatives0032

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives0064


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 76), mark0, mark76, template10, [
      (EN.Certificate.SharedKeys.v03696, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 77), mark0, mark77, template10, [
       (EN.Certificate.SharedKeys.v03696, maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 116), mark0, mark116, template11, [
       (EN.Certificate.SharedKeys.v03511, maskMove87)]⟩,
     ⟨(blockIndex 0), (blockIndex 117), mark0, mark117, template11, [
       (EN.Certificate.SharedKeys.v03449, maskMove86)]⟩,
     ⟨(blockIndex 0), (blockIndex 119), mark0, mark119, template11, [
       (EN.Certificate.SharedKeys.v03446, maskMove87)]⟩,
     ⟨(blockIndex 0), (blockIndex 121), mark0, mark121, template11, [
       (EN.Certificate.SharedKeys.v03326, maskMove87)]⟩,
     ⟨(blockIndex 0), (blockIndex 122), mark0, mark122, template11, [
       (EN.Certificate.SharedKeys.v03495, maskMove87)]⟩,
     ⟨(blockIndex 0), (blockIndex 124), mark0, mark124, template12, [
       (EN.Certificate.SharedKeys.v03713, maskMove88)]⟩,
     ⟨(blockIndex 0), (blockIndex 125), mark0, mark125, template12, [
       (EN.Certificate.SharedKeys.v03680, maskMove88)]⟩,
     ⟨(blockIndex 0), (blockIndex 127), mark0, mark127, template12, [
       (EN.Certificate.SharedKeys.v03726, maskMove88)]⟩,
     ⟨(blockIndex 0), (blockIndex 128), mark0, mark128, template12, [
       (EN.Certificate.SharedKeys.v03740, maskMove90)]⟩,
     ⟨(blockIndex 0), (blockIndex 130), mark0, mark130, template12, [
       (EN.Certificate.SharedKeys.v03692, maskMove94)]⟩,
     ⟨(blockIndex 0), (blockIndex 131), mark0, mark131, template12, [
       (EN.Certificate.SharedKeys.v03753, maskMove92)]⟩,
     ⟨(blockIndex 0), (blockIndex 133), mark0, mark133, template13, [
       (EN.Certificate.SharedKeys.v03705, maskMove97)]⟩,
     ⟨(blockIndex 0), (blockIndex 134), mark0, mark134, template13, [
       (EN.Certificate.SharedKeys.v03733, maskMove97)]⟩,
     ⟨(blockIndex 0), (blockIndex 136), mark0, mark136, template13, [
       (EN.Certificate.SharedKeys.v03668, maskMove97)]⟩,
     ⟨(blockIndex 0), (blockIndex 138), mark0, mark138, template13, [
       (EN.Certificate.SharedKeys.v03719, maskMove102)]⟩,
     ⟨(blockIndex 0), (blockIndex 139), mark0, mark139, template13, [
       (EN.Certificate.SharedKeys.v03689, maskMove101)]⟩,
     ⟨(blockIndex 0), (blockIndex 140), mark0, mark140, template13, [
       (EN.Certificate.SharedKeys.v03747, maskMove103)]⟩,
     ⟨(blockIndex 0), (blockIndex 142), mark0, mark142, template14, [
       (EN.Certificate.SharedKeys.v03763, maskMove112)]⟩,
     ⟨(blockIndex 0), (blockIndex 143), mark0, mark143, template14, [
       (EN.Certificate.SharedKeys.v03775, maskMove106)]⟩,
     ⟨(blockIndex 0), (blockIndex 145), mark0, mark145, template14, [
       (EN.Certificate.SharedKeys.v03775, maskMove107)]⟩,
     ⟨(blockIndex 0), (blockIndex 146), mark0, mark146, template14, [
       (EN.Certificate.SharedKeys.v03771, maskMove119)]⟩,
     ⟨(blockIndex 0), (blockIndex 148), mark0, mark148, template14, [
       (EN.Certificate.SharedKeys.v03771, maskMove120)]⟩,
     ⟨(blockIndex 0), (blockIndex 149), mark0, mark149, template14, [
       (EN.Certificate.SharedKeys.v03782, maskMove128)]⟩,
     ⟨(blockIndex 0), (blockIndex 150), mark0, mark150, template14, [
       (EN.Certificate.SharedKeys.v03782, maskMove129)]⟩,
     ⟨(blockIndex 0), (blockIndex 152), mark0, mark152, template15, [
       (EN.Certificate.SharedKeys.v00683, maskMove5)]⟩,
     ⟨(blockIndex 0), (blockIndex 153), mark0, mark153, template15, [
       (EN.Certificate.SharedKeys.v00706, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 155), mark0, mark155, template15, [
       (EN.Certificate.SharedKeys.v00697, maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 157), mark0, mark157, template15, [
       (EN.Certificate.SharedKeys.v00718, maskMove21)]⟩,
     ⟨(blockIndex 3), (blockIndex 3), mark3, mark3, template0, [
       (EN.Certificate.SharedKeys.v00678, maskMove18)]⟩,
     ⟨(blockIndex 3), (blockIndex 4), mark3, mark4, template0, [
       (EN.Certificate.SharedKeys.v00694, maskMove17)]⟩] (by checked_rfl)

end Representatives0064

namespace Representatives0096


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 6), mark3, mark6, template1, [
      (EN.Certificate.SharedKeys.v00700, maskMove10)]⟩,
     ⟨(blockIndex 3), (blockIndex 7), mark3, mark7, template2, [
       (EN.Certificate.SharedKeys.v02339, maskMove22)]⟩,
     ⟨(blockIndex 3), (blockIndex 10), mark3, mark10, template1, [
       (EN.Certificate.SharedKeys.v00719, maskMove18)]⟩,
     ⟨(blockIndex 3), (blockIndex 11), mark3, mark11, template2, [
       (EN.Certificate.SharedKeys.v02356, maskMove25)]⟩,
     ⟨(blockIndex 3), (blockIndex 12), mark3, mark12, template2, [
       (EN.Certificate.SharedKeys.v02383, maskMove22)]⟩,
     ⟨(blockIndex 3), (blockIndex 13), mark3, mark13, template1, [
       (EN.Certificate.SharedKeys.v00679, maskMove18)]⟩,
     ⟨(blockIndex 3), (blockIndex 14), mark3, mark14, template2, [
       (EN.Certificate.SharedKeys.v02399, maskMove22)]⟩,
     ⟨(blockIndex 3), (blockIndex 15), mark3, mark15, template1, [
       (EN.Certificate.SharedKeys.v00695, maskMove17)]⟩,
     ⟨(blockIndex 3), (blockIndex 16), mark3, mark16, template2, [
       (EN.Certificate.SharedKeys.v02415, maskMove22)]⟩,
     ⟨(blockIndex 3), (blockIndex 19), mark3, mark19, template3, [
       (EN.Certificate.SharedKeys.v00709, maskMove10)]⟩,
     ⟨(blockIndex 3), (blockIndex 20), mark3, mark20, template4, [
       (EN.Certificate.SharedKeys.v02298, maskMove30)]⟩,
     ⟨(blockIndex 3), (blockIndex 21), mark3, mark21, template3, [
       (EN.Certificate.SharedKeys.v00703, maskMove7)]⟩,
     ⟨(blockIndex 3), (blockIndex 22), mark3, mark22, template4, [
       (EN.Certificate.SharedKeys.v02330, maskMove30)]⟩,
     ⟨(blockIndex 3), (blockIndex 23), mark3, mark23, template3, [
       (EN.Certificate.SharedKeys.v00723, maskMove9)]⟩,
     ⟨(blockIndex 3), (blockIndex 24), mark3, mark24, template4, [
       (EN.Certificate.SharedKeys.v02348, maskMove32)]⟩,
     ⟨(blockIndex 3), (blockIndex 25), mark3, mark25, template3, [
       (EN.Certificate.SharedKeys.v00684, maskMove18)]⟩,
     ⟨(blockIndex 3), (blockIndex 26), mark3, mark26, template4, [
       (EN.Certificate.SharedKeys.v02279, maskMove32)]⟩,
     ⟨(blockIndex 3), (blockIndex 27), mark3, mark27, template3, [
       (EN.Certificate.SharedKeys.v00707, maskMove17)]⟩,
     ⟨(blockIndex 3), (blockIndex 28), mark3, mark28, template4, [
       (EN.Certificate.SharedKeys.v02295, maskMove33)]⟩,
     ⟨(blockIndex 3), (blockIndex 29), mark3, mark29, template4, [
       (EN.Certificate.SharedKeys.v02311, maskMove32)]⟩,
     ⟨(blockIndex 3), (blockIndex 30), mark3, mark30, template3, [
       (EN.Certificate.SharedKeys.v00698, maskMove20)]⟩,
     ⟨(blockIndex 3), (blockIndex 31), mark3, mark31, template4, [
       (EN.Certificate.SharedKeys.v02327, maskMove32)]⟩,
     ⟨(blockIndex 3), (blockIndex 32), mark3, mark32, template5, [
       (EN.Certificate.SharedKeys.v03296, maskMove36)]⟩,
     ⟨(blockIndex 3), (blockIndex 33), mark3, mark33, template5, [
       (EN.Certificate.SharedKeys.v03403, maskMove36)]⟩,
     ⟨(blockIndex 3), (blockIndex 34), mark3, mark34, template5, [
       (EN.Certificate.SharedKeys.v03416, maskMove36)]⟩,
     ⟨(blockIndex 3), (blockIndex 35), mark3, mark35, template5, [
       (EN.Certificate.SharedKeys.v03432, maskMove36)]⟩,
     ⟨(blockIndex 3), (blockIndex 36), mark3, mark36, template5, [
       (EN.Certificate.SharedKeys.v03345, maskMove36)]⟩,
     ⟨(blockIndex 3), (blockIndex 37), mark3, mark37, template5, [
       (EN.Certificate.SharedKeys.v03363, maskMove36)]⟩,
     ⟨(blockIndex 3), (blockIndex 38), mark3, mark38, template5, [
       (EN.Certificate.SharedKeys.v03382, maskMove36)]⟩,
     ⟨(blockIndex 3), (blockIndex 39), mark3, mark39, template5, [
       (EN.Certificate.SharedKeys.v03453, maskMove36)]⟩,
     ⟨(blockIndex 3), (blockIndex 61), mark3, mark61, template9, [
       (EN.Certificate.SharedKeys.v03292, maskMove48)]⟩,
     ⟨(blockIndex 3), (blockIndex 63), mark3, mark63, template9, [
       (EN.Certificate.SharedKeys.v03326, maskMove50)]⟩] (by checked_rfl)

end Representatives0096

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives0128


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 64), mark3, mark64, template9, [
      (EN.Certificate.SharedKeys.v03277, maskMove50)]⟩,
     ⟨(blockIndex 3), (blockIndex 65), mark3, mark65, template9, [
       (EN.Certificate.SharedKeys.v03289, maskMove50)]⟩,
     ⟨(blockIndex 3), (blockIndex 66), mark3, mark66, template9, [
       (EN.Certificate.SharedKeys.v03310, maskMove50)]⟩,
     ⟨(blockIndex 3), (blockIndex 69), mark3, mark69, template10, [
       (EN.Certificate.SharedKeys.v03657, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 71), mark3, mark71, template10, [
       (EN.Certificate.SharedKeys.v03692, maskMove62)]⟩,
     ⟨(blockIndex 3), (blockIndex 72), mark3, mark72, template10, [
       (EN.Certificate.SharedKeys.v03692, maskMove63)]⟩,
     ⟨(blockIndex 3), (blockIndex 73), mark3, mark73, template10, [
       (EN.Certificate.SharedKeys.v03645, maskMove62)]⟩,
     ⟨(blockIndex 3), (blockIndex 74), mark3, mark74, template10, [
       (EN.Certificate.SharedKeys.v03671, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 75), mark3, mark75, template10, [
       (EN.Certificate.SharedKeys.v03671, maskMove61)]⟩,
     ⟨(blockIndex 3), (blockIndex 78), mark3, mark78, template16, [
       (EN.Certificate.SharedKeys.v00698, maskMove10)]⟩,
     ⟨(blockIndex 3), (blockIndex 79), mark3, mark79, template17, [
       (EN.Certificate.SharedKeys.v02407, maskMove67)]⟩,
     ⟨(blockIndex 3), (blockIndex 82), mark3, mark82, template16, [
       (EN.Certificate.SharedKeys.v00721, maskMove12)]⟩,
     ⟨(blockIndex 3), (blockIndex 83), mark3, mark83, template17, [
       (EN.Certificate.SharedKeys.v02352, maskMove64)]⟩,
     ⟨(blockIndex 3), (blockIndex 84), mark3, mark84, template16, [
       (EN.Certificate.SharedKeys.v00681, maskMove12)]⟩,
     ⟨(blockIndex 3), (blockIndex 85), mark3, mark85, template17, [
       (EN.Certificate.SharedKeys.v02391, maskMove68)]⟩,
     ⟨(blockIndex 3), (blockIndex 86), mark3, mark86, template16, [
       (EN.Certificate.SharedKeys.v00698, maskMove16)]⟩,
     ⟨(blockIndex 3), (blockIndex 87), mark3, mark87, template17, [
       (EN.Certificate.SharedKeys.v02327, maskMove67)]⟩,
     ⟨(blockIndex 3), (blockIndex 90), mark3, mark90, template17, [
       (EN.Certificate.SharedKeys.v02375, maskMove68)]⟩,
     ⟨(blockIndex 3), (blockIndex 91), mark3, mark91, template18, [
       (EN.Certificate.SharedKeys.v03458, maskMove69)]⟩,
     ⟨(blockIndex 3), (blockIndex 93), mark3, mark93, template18, [
       (EN.Certificate.SharedKeys.v03330, maskMove71)]⟩,
     ⟨(blockIndex 3), (blockIndex 94), mark3, mark94, template18, [
       (EN.Certificate.SharedKeys.v03503, maskMove69)]⟩,
     ⟨(blockIndex 3), (blockIndex 95), mark3, mark95, template18, [
       (EN.Certificate.SharedKeys.v03515, maskMove71)]⟩,
     ⟨(blockIndex 3), (blockIndex 96), mark3, mark96, template18, [
       (EN.Certificate.SharedKeys.v03453, maskMove71)]⟩,
     ⟨(blockIndex 3), (blockIndex 98), mark3, mark98, template18, [
       (EN.Certificate.SharedKeys.v03499, maskMove71)]⟩,
     ⟨(blockIndex 3), (blockIndex 99), mark3, mark99, template19, [
       (EN.Certificate.SharedKeys.v03359, maskMove75)]⟩,
     ⟨(blockIndex 3), (blockIndex 100), mark3, mark100, template19, [
       (EN.Certificate.SharedKeys.v03446, maskMove75)]⟩,
     ⟨(blockIndex 3), (blockIndex 101), mark3, mark101, template19, [
       (EN.Certificate.SharedKeys.v03412, maskMove75)]⟩,
     ⟨(blockIndex 3), (blockIndex 102), mark3, mark102, template19, [
       (EN.Certificate.SharedKeys.v03338, maskMove75)]⟩,
     ⟨(blockIndex 3), (blockIndex 103), mark3, mark103, template19, [
       (EN.Certificate.SharedKeys.v03289, maskMove75)]⟩,
     ⟨(blockIndex 3), (blockIndex 104), mark3, mark104, template19, [
       (EN.Certificate.SharedKeys.v03375, maskMove75)]⟩,
     ⟨(blockIndex 3), (blockIndex 105), mark3, mark105, template19, [
       (EN.Certificate.SharedKeys.v03396, maskMove75)]⟩,
     ⟨(blockIndex 3), (blockIndex 106), mark3, mark106, template19, [
       (EN.Certificate.SharedKeys.v03425, maskMove75)]⟩] (by checked_rfl)

end Representatives0128

namespace Representatives0160


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 107), mark3, mark107, template20, [
      (EN.Certificate.SharedKeys.v03675, maskMove80)]⟩,
     ⟨(blockIndex 3), (blockIndex 108), mark3, mark108, template20, [
       (EN.Certificate.SharedKeys.v03740, maskMove80)]⟩,
     ⟨(blockIndex 3), (blockIndex 109), mark3, mark109, template20, [
       (EN.Certificate.SharedKeys.v03696, maskMove81)]⟩,
     ⟨(blockIndex 3), (blockIndex 110), mark3, mark110, template20, [
       (EN.Certificate.SharedKeys.v03753, maskMove80)]⟩,
     ⟨(blockIndex 3), (blockIndex 111), mark3, mark111, template20, [
       (EN.Certificate.SharedKeys.v03708, maskMove83)]⟩,
     ⟨(blockIndex 3), (blockIndex 112), mark3, mark112, template20, [
       (EN.Certificate.SharedKeys.v03671, maskMove83)]⟩,
     ⟨(blockIndex 3), (blockIndex 113), mark3, mark113, template20, [
       (EN.Certificate.SharedKeys.v03722, maskMove83)]⟩,
     ⟨(blockIndex 3), (blockIndex 114), mark3, mark114, template20, [
       (EN.Certificate.SharedKeys.v03736, maskMove84)]⟩,
     ⟨(blockIndex 3), (blockIndex 115), mark3, mark115, template20, [
       (EN.Certificate.SharedKeys.v03750, maskMove85)]⟩,
     ⟨(blockIndex 3), (blockIndex 133), mark3, mark133, template13, [
       (EN.Certificate.SharedKeys.v03668, maskMove97)]⟩,
     ⟨(blockIndex 3), (blockIndex 135), mark3, mark135, template13, [
       (EN.Certificate.SharedKeys.v03689, maskMove97)]⟩,
     ⟨(blockIndex 3), (blockIndex 136), mark3, mark136, template13, [
       (EN.Certificate.SharedKeys.v03642, maskMove102)]⟩,
     ⟨(blockIndex 3), (blockIndex 137), mark3, mark137, template13, [
       (EN.Certificate.SharedKeys.v03654, maskMove102)]⟩,
     ⟨(blockIndex 3), (blockIndex 138), mark3, mark138, template13, [
       (EN.Certificate.SharedKeys.v03666, maskMove102)]⟩,
     ⟨(blockIndex 3), (blockIndex 141), mark3, mark141, template13, [
       (EN.Certificate.SharedKeys.v03687, maskMove102)]⟩,
     ⟨(blockIndex 3), (blockIndex 142), mark3, mark142, template14, [
       (EN.Certificate.SharedKeys.v03771, maskMove119)]⟩,
     ⟨(blockIndex 3), (blockIndex 144), mark3, mark144, template14, [
       (EN.Certificate.SharedKeys.v03782, maskMove125)]⟩,
     ⟨(blockIndex 3), (blockIndex 145), mark3, mark145, template14, [
       (EN.Certificate.SharedKeys.v03782, maskMove126)]⟩,
     ⟨(blockIndex 3), (blockIndex 146), mark3, mark146, template14, [
       (EN.Certificate.SharedKeys.v03760, maskMove135)]⟩,
     ⟨(blockIndex 3), (blockIndex 147), mark3, mark147, template14, [
       (EN.Certificate.SharedKeys.v03768, maskMove133)]⟩,
     ⟨(blockIndex 3), (blockIndex 148), mark3, mark148, template14, [
       (EN.Certificate.SharedKeys.v03768, maskMove134)]⟩,
     ⟨(blockIndex 3), (blockIndex 151), mark3, mark151, template14, [
       (EN.Certificate.SharedKeys.v03780, maskMove135)]⟩,
     ⟨(blockIndex 3), (blockIndex 152), mark3, mark152, template15, [
       (EN.Certificate.SharedKeys.v00697, maskMove10)]⟩,
     ⟨(blockIndex 3), (blockIndex 154), mark3, mark154, template15, [
       (EN.Certificate.SharedKeys.v00718, maskMove18)]⟩,
     ⟨(blockIndex 3), (blockIndex 155), mark3, mark155, template15, [
       (EN.Certificate.SharedKeys.v00678, maskMove18)]⟩,
     ⟨(blockIndex 3), (blockIndex 156), mark3, mark156, template15, [
       (EN.Certificate.SharedKeys.v00694, maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 6), mark6, mark6, template21, [
       (EN.Certificate.SharedKeys.v00689, maskMove5)]⟩,
     ⟨(blockIndex 6), (blockIndex 7), mark6, mark7, template22, [
       (EN.Certificate.SharedKeys.v02291, maskMove22)]⟩,
     ⟨(blockIndex 6), (blockIndex 8), mark6, mark8, template21, [
       (EN.Certificate.SharedKeys.v00716, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 9), mark6, mark9, template22, [
       (EN.Certificate.SharedKeys.v02307, maskMove22)]⟩,
     ⟨(blockIndex 6), (blockIndex 12), mark6, mark12, template22, [
       (EN.Certificate.SharedKeys.v02323, maskMove22)]⟩,
     ⟨(blockIndex 6), (blockIndex 13), mark6, mark13, template21, [
       (EN.Certificate.SharedKeys.v00702, maskMove10)]⟩] (by checked_rfl)

end Representatives0160

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives0192


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 14), mark6, mark14, template22, [
      (EN.Certificate.SharedKeys.v02344, maskMove22)]⟩,
     ⟨(blockIndex 6), (blockIndex 17), mark6, mark17, template21, [
       (EN.Certificate.SharedKeys.v00720, maskMove21)]⟩,
     ⟨(blockIndex 6), (blockIndex 18), mark6, mark18, template22, [
       (EN.Certificate.SharedKeys.v02360, maskMove22)]⟩,
     ⟨(blockIndex 6), (blockIndex 19), mark6, mark19, template23, [
       (EN.Certificate.SharedKeys.v00692, maskMove5)]⟩,
     ⟨(blockIndex 6), (blockIndex 20), mark6, mark20, template24, [
       (EN.Certificate.SharedKeys.v02286, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 21), mark6, mark21, template23, [
       (EN.Certificate.SharedKeys.v00715, maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 22), mark6, mark22, template24, [
       (EN.Certificate.SharedKeys.v02338, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 25), mark6, mark25, template23, [
       (EN.Certificate.SharedKeys.v00711, maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 26), mark6, mark26, template24, [
       (EN.Certificate.SharedKeys.v02301, maskMove30)]⟩,
     ⟨(blockIndex 6), (blockIndex 29), mark6, mark29, template24, [
       (EN.Certificate.SharedKeys.v02318, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 30), mark6, mark30, template23, [
       (EN.Certificate.SharedKeys.v00722, maskMove21)]⟩,
     ⟨(blockIndex 6), (blockIndex 31), mark6, mark31, template24, [
       (EN.Certificate.SharedKeys.v02355, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 32), mark6, mark32, template25, [
       (EN.Certificate.SharedKeys.v03284, maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 33), mark6, mark33, template25, [
       (EN.Certificate.SharedKeys.v03306, maskMove34)]⟩,
     ⟨(blockIndex 6), (blockIndex 35), mark6, mark35, template25, [
       (EN.Certificate.SharedKeys.v03322, maskMove34)]⟩,
     ⟨(blockIndex 6), (blockIndex 36), mark6, mark36, template25, [
       (EN.Certificate.SharedKeys.v03300, maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 38), mark6, mark38, template25, [
       (EN.Certificate.SharedKeys.v03317, maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 39), mark6, mark39, template25, [
       (EN.Certificate.SharedKeys.v03333, maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 40), mark6, mark40, template26, [
       (EN.Certificate.SharedKeys.v00688, maskMove6)]⟩,
     ⟨(blockIndex 6), (blockIndex 41), mark6, mark41, template27, [
       (EN.Certificate.SharedKeys.v02397, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 42), mark6, mark42, template26, [
       (EN.Certificate.SharedKeys.v00715, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 43), mark6, mark43, template27, [
       (EN.Certificate.SharedKeys.v02338, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 44), mark6, mark44, template26, [
       (EN.Certificate.SharedKeys.v00714, maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 45), mark6, mark45, template27, [
       (EN.Certificate.SharedKeys.v02414, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 46), mark6, mark46, template26, [
       (EN.Certificate.SharedKeys.v00705, maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 47), mark6, mark47, template27, [
       (EN.Certificate.SharedKeys.v02333, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 48), mark6, mark48, template26, [
       (EN.Certificate.SharedKeys.v00701, maskMove11)]⟩,
     ⟨(blockIndex 6), (blockIndex 49), mark6, mark49, template27, [
       (EN.Certificate.SharedKeys.v02409, maskMove42)]⟩,
     ⟨(blockIndex 6), (blockIndex 50), mark6, mark50, template26, [
       (EN.Certificate.SharedKeys.v00724, maskMove21)]⟩,
     ⟨(blockIndex 6), (blockIndex 51), mark6, mark51, template27, [
       (EN.Certificate.SharedKeys.v02350, maskMove43)]⟩,
     ⟨(blockIndex 6), (blockIndex 52), mark6, mark52, template27, [
       (EN.Certificate.SharedKeys.v02381, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 53), mark6, mark53, template28, [
       (EN.Certificate.SharedKeys.v03355, maskMove44)]⟩] (by checked_rfl)

end Representatives0192

namespace Representatives0224


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 54), mark6, mark54, template28, [
      (EN.Certificate.SharedKeys.v03306, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 55), mark6, mark55, template28, [
       (EN.Certificate.SharedKeys.v03371, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 56), mark6, mark56, template28, [
       (EN.Certificate.SharedKeys.v03392, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 57), mark6, mark57, template28, [
       (EN.Certificate.SharedKeys.v03407, maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 58), mark6, mark58, template28, [
       (EN.Certificate.SharedKeys.v03463, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 59), mark6, mark59, template28, [
       (EN.Certificate.SharedKeys.v03420, maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 60), mark6, mark60, template28, [
       (EN.Certificate.SharedKeys.v03442, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 61), mark6, mark61, template29, [
       (EN.Certificate.SharedKeys.v03344, maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 62), mark6, mark62, template29, [
       (EN.Certificate.SharedKeys.v03402, maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 63), mark6, mark63, template29, [
       (EN.Certificate.SharedKeys.v03452, maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 64), mark6, mark64, template29, [
       (EN.Certificate.SharedKeys.v03295, maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 65), mark6, mark65, template29, [
       (EN.Certificate.SharedKeys.v03361, maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 66), mark6, mark66, template29, [
       (EN.Certificate.SharedKeys.v03381, maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 67), mark6, mark67, template29, [
       (EN.Certificate.SharedKeys.v03414, maskMove51)]⟩,
     ⟨(blockIndex 6), (blockIndex 68), mark6, mark68, template29, [
       (EN.Certificate.SharedKeys.v03431, maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 69), mark6, mark69, template30, [
       (EN.Certificate.SharedKeys.v03651, maskMove56)]⟩,
     ⟨(blockIndex 6), (blockIndex 70), mark6, mark70, template30, [
       (EN.Certificate.SharedKeys.v03664, maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 71), mark6, mark71, template30, [
       (EN.Certificate.SharedKeys.v03685, maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 72), mark6, mark72, template30, [
       (EN.Certificate.SharedKeys.v03685, maskMove53)]⟩,
     ⟨(blockIndex 6), (blockIndex 73), mark6, mark73, template30, [
       (EN.Certificate.SharedKeys.v03659, maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 74), mark6, mark74, template30, [
       (EN.Certificate.SharedKeys.v03679, maskMove56)]⟩,
     ⟨(blockIndex 6), (blockIndex 75), mark6, mark75, template30, [
       (EN.Certificate.SharedKeys.v03679, maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 76), mark6, mark76, template30, [
       (EN.Certificate.SharedKeys.v03700, maskMove56)]⟩,
     ⟨(blockIndex 6), (blockIndex 77), mark6, mark77, template30, [
       (EN.Certificate.SharedKeys.v03700, maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 116), mark6, mark116, template31, [
       (EN.Certificate.SharedKeys.v03513, maskMove87)]⟩,
     ⟨(blockIndex 6), (blockIndex 117), mark6, mark117, template31, [
       (EN.Certificate.SharedKeys.v03452, maskMove86)]⟩,
     ⟨(blockIndex 6), (blockIndex 119), mark6, mark119, template31, [
       (EN.Certificate.SharedKeys.v03448, maskMove87)]⟩,
     ⟨(blockIndex 6), (blockIndex 121), mark6, mark121, template31, [
       (EN.Certificate.SharedKeys.v03328, maskMove87)]⟩,
     ⟨(blockIndex 6), (blockIndex 122), mark6, mark122, template31, [
       (EN.Certificate.SharedKeys.v03497, maskMove87)]⟩,
     ⟨(blockIndex 6), (blockIndex 124), mark6, mark124, template32, [
       (EN.Certificate.SharedKeys.v03717, maskMove88)]⟩,
     ⟨(blockIndex 6), (blockIndex 125), mark6, mark125, template32, [
       (EN.Certificate.SharedKeys.v03685, maskMove88)]⟩,
     ⟨(blockIndex 6), (blockIndex 127), mark6, mark127, template32, [
       (EN.Certificate.SharedKeys.v03729, maskMove88)]⟩] (by checked_rfl)

end Representatives0224

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives0256


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 128), mark6, mark128, template32, [
      (EN.Certificate.SharedKeys.v03744, maskMove90)]⟩,
     ⟨(blockIndex 6), (blockIndex 130), mark6, mark130, template32, [
       (EN.Certificate.SharedKeys.v03695, maskMove94)]⟩,
     ⟨(blockIndex 6), (blockIndex 131), mark6, mark131, template32, [
       (EN.Certificate.SharedKeys.v03757, maskMove92)]⟩,
     ⟨(blockIndex 6), (blockIndex 133), mark6, mark133, template33, [
       (EN.Certificate.SharedKeys.v03707, maskMove97)]⟩,
     ⟨(blockIndex 6), (blockIndex 134), mark6, mark134, template33, [
       (EN.Certificate.SharedKeys.v03735, maskMove97)]⟩,
     ⟨(blockIndex 6), (blockIndex 136), mark6, mark136, template33, [
       (EN.Certificate.SharedKeys.v03670, maskMove97)]⟩,
     ⟨(blockIndex 6), (blockIndex 138), mark6, mark138, template33, [
       (EN.Certificate.SharedKeys.v03720, maskMove102)]⟩,
     ⟨(blockIndex 6), (blockIndex 139), mark6, mark139, template33, [
       (EN.Certificate.SharedKeys.v03691, maskMove101)]⟩,
     ⟨(blockIndex 6), (blockIndex 140), mark6, mark140, template33, [
       (EN.Certificate.SharedKeys.v03748, maskMove103)]⟩,
     ⟨(blockIndex 6), (blockIndex 142), mark6, mark142, template34, [
       (EN.Certificate.SharedKeys.v03765, maskMove112)]⟩,
     ⟨(blockIndex 6), (blockIndex 143), mark6, mark143, template34, [
       (EN.Certificate.SharedKeys.v03778, maskMove106)]⟩,
     ⟨(blockIndex 6), (blockIndex 145), mark6, mark145, template34, [
       (EN.Certificate.SharedKeys.v03778, maskMove107)]⟩,
     ⟨(blockIndex 6), (blockIndex 146), mark6, mark146, template34, [
       (EN.Certificate.SharedKeys.v03773, maskMove119)]⟩,
     ⟨(blockIndex 6), (blockIndex 148), mark6, mark148, template34, [
       (EN.Certificate.SharedKeys.v03773, maskMove120)]⟩,
     ⟨(blockIndex 6), (blockIndex 149), mark6, mark149, template34, [
       (EN.Certificate.SharedKeys.v03784, maskMove128)]⟩,
     ⟨(blockIndex 6), (blockIndex 150), mark6, mark150, template34, [
       (EN.Certificate.SharedKeys.v03784, maskMove129)]⟩,
     ⟨(blockIndex 6), (blockIndex 152), mark6, mark152, template35, [
       (EN.Certificate.SharedKeys.v00687, maskMove5)]⟩,
     ⟨(blockIndex 6), (blockIndex 153), mark6, mark153, template35, [
       (EN.Certificate.SharedKeys.v00713, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 155), mark6, mark155, template35, [
       (EN.Certificate.SharedKeys.v00700, maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 157), mark6, mark157, template35, [
       (EN.Certificate.SharedKeys.v00719, maskMove21)]⟩,
     ⟨(blockIndex 7), (blockIndex 7), mark7, mark7, template36, [
       (EN.Certificate.SharedKeys.v04646, maskMove141), (EN.Certificate.SharedKeys.v12475,
       maskMove352)]⟩,
     ⟨(blockIndex 7), (blockIndex 9), mark7, mark9, template36, [
       (EN.Certificate.SharedKeys.v04651, maskMove141), (EN.Certificate.SharedKeys.v12480,
       maskMove352)]⟩,
     ⟨(blockIndex 7), (blockIndex 12), mark7, mark12, template36, [
       (EN.Certificate.SharedKeys.v04657, maskMove142), (EN.Certificate.SharedKeys.v12455,
       maskMove353)]⟩,
     ⟨(blockIndex 7), (blockIndex 13), mark7, mark13, template37, [
       (EN.Certificate.SharedKeys.v02344, maskMove22)]⟩,
     ⟨(blockIndex 7), (blockIndex 14), mark7, mark14, template36, [
       (EN.Certificate.SharedKeys.v04663, maskMove141), (EN.Certificate.SharedKeys.v12491,
       maskMove352)]⟩,
     ⟨(blockIndex 7), (blockIndex 17), mark7, mark17, template37, [
       (EN.Certificate.SharedKeys.v02360, maskMove22)]⟩,
     ⟨(blockIndex 7), (blockIndex 18), mark7, mark18, template36, [
       (EN.Certificate.SharedKeys.v04668, maskMove141), (EN.Certificate.SharedKeys.v12496,
       maskMove352)]⟩,
     ⟨(blockIndex 7), (blockIndex 19), mark7, mark19, template38, [
       (EN.Certificate.SharedKeys.v02290, maskMove22)]⟩,
     ⟨(blockIndex 7), (blockIndex 20), mark7, mark20, template39, [
       (EN.Certificate.SharedKeys.v05887, maskMove144), (EN.Certificate.SharedKeys.v13033,
       maskMove355)]⟩,
     ⟨(blockIndex 7), (blockIndex 21), mark7, mark21, template38, [
       (EN.Certificate.SharedKeys.v02306, maskMove24)]⟩,
     ⟨(blockIndex 7), (blockIndex 22), mark7, mark22, template39, [
       (EN.Certificate.SharedKeys.v05894, maskMove143), (EN.Certificate.SharedKeys.v13040,
       maskMove354)]⟩,
     ⟨(blockIndex 7), (blockIndex 25), mark7, mark25, template38, [
       (EN.Certificate.SharedKeys.v02343, maskMove22)]⟩] (by checked_rfl)

end Representatives0256

namespace Representatives0288


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 26), mark7, mark26, template39, [
      (EN.Certificate.SharedKeys.v05893, maskMove144), (EN.Certificate.SharedKeys.v13038,
      maskMove355)]⟩,
     ⟨(blockIndex 7), (blockIndex 29), mark7, mark29, template39, [
       (EN.Certificate.SharedKeys.v05899, maskMove144), (EN.Certificate.SharedKeys.v13044,
       maskMove355)]⟩,
     ⟨(blockIndex 7), (blockIndex 30), mark7, mark30, template38, [
       (EN.Certificate.SharedKeys.v02359, maskMove22)]⟩,
     ⟨(blockIndex 7), (blockIndex 31), mark7, mark31, template39, [
       (EN.Certificate.SharedKeys.v05904, maskMove144), (EN.Certificate.SharedKeys.v13054,
       maskMove355)]⟩,
     ⟨(blockIndex 7), (blockIndex 32), mark7, mark32, template40, [
       (EN.Certificate.SharedKeys.v06816, maskMove145), (EN.Certificate.SharedKeys.v13194,
       maskMove356)]⟩,
     ⟨(blockIndex 7), (blockIndex 33), mark7, mark33, template40, [
       (EN.Certificate.SharedKeys.v06823, maskMove145), (EN.Certificate.SharedKeys.v13201,
       maskMove356)]⟩,
     ⟨(blockIndex 7), (blockIndex 35), mark7, mark35, template40, [
       (EN.Certificate.SharedKeys.v06829, maskMove145), (EN.Certificate.SharedKeys.v13150,
       maskMove356)]⟩,
     ⟨(blockIndex 7), (blockIndex 36), mark7, mark36, template40, [
       (EN.Certificate.SharedKeys.v06842, maskMove145), (EN.Certificate.SharedKeys.v13226,
       maskMove356)]⟩,
     ⟨(blockIndex 7), (blockIndex 38), mark7, mark38, template40, [
       (EN.Certificate.SharedKeys.v06848, maskMove145), (EN.Certificate.SharedKeys.v13213,
       maskMove356)]⟩,
     ⟨(blockIndex 7), (blockIndex 39), mark7, mark39, template40, [
       (EN.Certificate.SharedKeys.v06854, maskMove145), (EN.Certificate.SharedKeys.v13232,
       maskMove356)]⟩,
     ⟨(blockIndex 7), (blockIndex 40), mark7, mark40, template41, [
       (EN.Certificate.SharedKeys.v02289, maskMove23)]⟩,
     ⟨(blockIndex 7), (blockIndex 41), mark7, mark41, template42, [
       (EN.Certificate.SharedKeys.v05911, maskMove161), (EN.Certificate.SharedKeys.v13061,
       maskMove376)]⟩,
     ⟨(blockIndex 7), (blockIndex 42), mark7, mark42, template41, [
       (EN.Certificate.SharedKeys.v02306, maskMove22)]⟩,
     ⟨(blockIndex 7), (blockIndex 43), mark7, mark43, template42, [
       (EN.Certificate.SharedKeys.v05894, maskMove161), (EN.Certificate.SharedKeys.v13040,
       maskMove376)]⟩,
     ⟨(blockIndex 7), (blockIndex 44), mark7, mark44, template41, [
       (EN.Certificate.SharedKeys.v02305, maskMove23)]⟩,
     ⟨(blockIndex 7), (blockIndex 45), mark7, mark45, template42, [
       (EN.Certificate.SharedKeys.v05917, maskMove161), (EN.Certificate.SharedKeys.v13067,
       maskMove376)]⟩,
     ⟨(blockIndex 7), (blockIndex 46), mark7, mark46, template41, [
       (EN.Certificate.SharedKeys.v02342, maskMove22)]⟩,
     ⟨(blockIndex 7), (blockIndex 47), mark7, mark47, template42, [
       (EN.Certificate.SharedKeys.v05929, maskMove162), (EN.Certificate.SharedKeys.v13093,
       maskMove377)]⟩,
     ⟨(blockIndex 7), (blockIndex 48), mark7, mark48, template41, [
       (EN.Certificate.SharedKeys.v02341, maskMove23)]⟩,
     ⟨(blockIndex 7), (blockIndex 49), mark7, mark49, template42, [
       (EN.Certificate.SharedKeys.v05947, maskMove161), (EN.Certificate.SharedKeys.v13104,
       maskMove376)]⟩,
     ⟨(blockIndex 7), (blockIndex 50), mark7, mark50, template41, [
       (EN.Certificate.SharedKeys.v02358, maskMove23)]⟩,
     ⟨(blockIndex 7), (blockIndex 51), mark7, mark51, template42, [
       (EN.Certificate.SharedKeys.v05933, maskMove163), (EN.Certificate.SharedKeys.v13097,
       maskMove378)]⟩,
     ⟨(blockIndex 7), (blockIndex 52), mark7, mark52, template42, [
       (EN.Certificate.SharedKeys.v05940, maskMove161), (EN.Certificate.SharedKeys.v13081,
       maskMove376)]⟩,
     ⟨(blockIndex 7), (blockIndex 53), mark7, mark53, template43, [
       (EN.Certificate.SharedKeys.v06861, maskMove164), (EN.Certificate.SharedKeys.v13239,
       maskMove379)]⟩,
     ⟨(blockIndex 7), (blockIndex 54), mark7, mark54, template43, [
       (EN.Certificate.SharedKeys.v06823, maskMove164), (EN.Certificate.SharedKeys.v13201,
       maskMove379)]⟩,
     ⟨(blockIndex 7), (blockIndex 55), mark7, mark55, template43, [
       (EN.Certificate.SharedKeys.v06867, maskMove164), (EN.Certificate.SharedKeys.v13245,
       maskMove379)]⟩,
     ⟨(blockIndex 7), (blockIndex 56), mark7, mark56, template43, [
       (EN.Certificate.SharedKeys.v06874, maskMove164), (EN.Certificate.SharedKeys.v13157,
       maskMove379)]⟩,
     ⟨(blockIndex 7), (blockIndex 57), mark7, mark57, template43, [
       (EN.Certificate.SharedKeys.v06888, maskMove164), (EN.Certificate.SharedKeys.v13273,
       maskMove379)]⟩,
     ⟨(blockIndex 7), (blockIndex 58), mark7, mark58, template43, [
       (EN.Certificate.SharedKeys.v06909, maskMove164), (EN.Certificate.SharedKeys.v13287,
       maskMove379)]⟩,
     ⟨(blockIndex 7), (blockIndex 59), mark7, mark59, template43, [
       (EN.Certificate.SharedKeys.v06895, maskMove164), (EN.Certificate.SharedKeys.v13280,
       maskMove379)]⟩,
     ⟨(blockIndex 7), (blockIndex 60), mark7, mark60, template43, [
       (EN.Certificate.SharedKeys.v06902, maskMove164), (EN.Certificate.SharedKeys.v13259,
       maskMove379)]⟩,
     ⟨(blockIndex 7), (blockIndex 61), mark7, mark61, template44, [
       (EN.Certificate.SharedKeys.v08914, maskMove173), (EN.Certificate.SharedKeys.v13832,
       maskMove388)]⟩] (by checked_rfl)

end Representatives0288

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives0320


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 62), mark7, mark62, template44, [
      (EN.Certificate.SharedKeys.v08920, maskMove173), (EN.Certificate.SharedKeys.v13838,
      maskMove388)]⟩,
     ⟨(blockIndex 7), (blockIndex 63), mark7, mark63, template44, [
       (EN.Certificate.SharedKeys.v08927, maskMove173), (EN.Certificate.SharedKeys.v13845,
       maskMove388)]⟩,
     ⟨(blockIndex 7), (blockIndex 64), mark7, mark64, template44, [
       (EN.Certificate.SharedKeys.v08941, maskMove173), (EN.Certificate.SharedKeys.v13880,
       maskMove388)]⟩,
     ⟨(blockIndex 7), (blockIndex 65), mark7, mark65, template44, [
       (EN.Certificate.SharedKeys.v08948, maskMove173), (EN.Certificate.SharedKeys.v13887,
       maskMove388)]⟩,
     ⟨(blockIndex 7), (blockIndex 66), mark7, mark66, template44, [
       (EN.Certificate.SharedKeys.v08955, maskMove173), (EN.Certificate.SharedKeys.v13859,
       maskMove388)]⟩,
     ⟨(blockIndex 7), (blockIndex 67), mark7, mark67, template44, [
       (EN.Certificate.SharedKeys.v08962, maskMove173), (EN.Certificate.SharedKeys.v13894,
       maskMove388)]⟩,
     ⟨(blockIndex 7), (blockIndex 68), mark7, mark68, template44, [
       (EN.Certificate.SharedKeys.v08969, maskMove173), (EN.Certificate.SharedKeys.v13866,
       maskMove388)]⟩,
     ⟨(blockIndex 7), (blockIndex 69), mark7, mark69, template45, [
       (EN.Certificate.SharedKeys.v09363, maskMove174), (EN.Certificate.SharedKeys.v14108,
       maskMove389)]⟩,
     ⟨(blockIndex 7), (blockIndex 70), mark7, mark70, template45, [
       (EN.Certificate.SharedKeys.v09368, maskMove174), (EN.Certificate.SharedKeys.v14114,
       maskMove389)]⟩,
     ⟨(blockIndex 7), (blockIndex 71), mark7, mark71, template45, [
       (EN.Certificate.SharedKeys.v09375, maskMove174), (EN.Certificate.SharedKeys.v14121,
       maskMove389)]⟩,
     ⟨(blockIndex 7), (blockIndex 72), mark7, mark72, template45, [
       (EN.Certificate.SharedKeys.v09375, maskMove175), (EN.Certificate.SharedKeys.v14063,
       maskMove389)]⟩,
     ⟨(blockIndex 7), (blockIndex 73), mark7, mark73, template45, [
       (EN.Certificate.SharedKeys.v09387, maskMove174), (EN.Certificate.SharedKeys.v14156,
       maskMove389)]⟩,
     ⟨(blockIndex 7), (blockIndex 74), mark7, mark74, template45, [
       (EN.Certificate.SharedKeys.v09394, maskMove174), (EN.Certificate.SharedKeys.v14163,
       maskMove389)]⟩,
     ⟨(blockIndex 7), (blockIndex 75), mark7, mark75, template45, [
       (EN.Certificate.SharedKeys.v09394, maskMove175), (EN.Certificate.SharedKeys.v14135,
       maskMove389)]⟩,
     ⟨(blockIndex 7), (blockIndex 76), mark7, mark76, template45, [
       (EN.Certificate.SharedKeys.v09401, maskMove174), (EN.Certificate.SharedKeys.v14170,
       maskMove389)]⟩,
     ⟨(blockIndex 7), (blockIndex 77), mark7, mark77, template45, [
       (EN.Certificate.SharedKeys.v09401, maskMove175), (EN.Certificate.SharedKeys.v14142,
       maskMove389)]⟩,
     ⟨(blockIndex 7), (blockIndex 116), mark7, mark116, template46, [
       (EN.Certificate.SharedKeys.v08975, maskMove245), (EN.Certificate.SharedKeys.v13900,
       maskMove462)]⟩,
     ⟨(blockIndex 7), (blockIndex 117), mark7, mark117, template46, [
       (EN.Certificate.SharedKeys.v08927, maskMove245), (EN.Certificate.SharedKeys.v13845,
       maskMove462)]⟩,
     ⟨(blockIndex 7), (blockIndex 119), mark7, mark119, template46, [
       (EN.Certificate.SharedKeys.v08994, maskMove245), (EN.Certificate.SharedKeys.v13932,
       maskMove462)]⟩,
     ⟨(blockIndex 7), (blockIndex 121), mark7, mark121, template46, [
       (EN.Certificate.SharedKeys.v08987, maskMove245), (EN.Certificate.SharedKeys.v13925,
       maskMove462)]⟩,
     ⟨(blockIndex 7), (blockIndex 122), mark7, mark122, template46, [
       (EN.Certificate.SharedKeys.v09001, maskMove245), (EN.Certificate.SharedKeys.v13913,
       maskMove462)]⟩,
     ⟨(blockIndex 7), (blockIndex 124), mark7, mark124, template47, [
       (EN.Certificate.SharedKeys.v09407, maskMove246), (EN.Certificate.SharedKeys.v14176,
       maskMove463)]⟩,
     ⟨(blockIndex 7), (blockIndex 125), mark7, mark125, template47, [
       (EN.Certificate.SharedKeys.v09375, maskMove246), (EN.Certificate.SharedKeys.v14121,
       maskMove463)]⟩,
     ⟨(blockIndex 7), (blockIndex 127), mark7, mark127, template47, [
       (EN.Certificate.SharedKeys.v09412, maskMove246), (EN.Certificate.SharedKeys.v14069,
       maskMove463)]⟩,
     ⟨(blockIndex 7), (blockIndex 128), mark7, mark128, template47, [
       (EN.Certificate.SharedKeys.v09431, maskMove246), (EN.Certificate.SharedKeys.v14208,
       maskMove463)]⟩,
     ⟨(blockIndex 7), (blockIndex 130), mark7, mark130, template47, [
       (EN.Certificate.SharedKeys.v09424, maskMove246), (EN.Certificate.SharedKeys.v14201,
       maskMove463)]⟩,
     ⟨(blockIndex 7), (blockIndex 131), mark7, mark131, template47, [
       (EN.Certificate.SharedKeys.v09438, maskMove246), (EN.Certificate.SharedKeys.v14189,
       maskMove463)]⟩,
     ⟨(blockIndex 7), (blockIndex 133), mark7, mark133, template48, [
       (EN.Certificate.SharedKeys.v12142, maskMove260), (EN.Certificate.SharedKeys.v14332,
       maskMove482)]⟩,
     ⟨(blockIndex 7), (blockIndex 134), mark7, mark134, template48, [
       (EN.Certificate.SharedKeys.v12148, maskMove260), (EN.Certificate.SharedKeys.v14338,
       maskMove482)]⟩,
     ⟨(blockIndex 7), (blockIndex 136), mark7, mark136, template48, [
       (EN.Certificate.SharedKeys.v12161, maskMove260), (EN.Certificate.SharedKeys.v14367,
       maskMove482)]⟩,
     ⟨(blockIndex 7), (blockIndex 138), mark7, mark138, template48, [
       (EN.Certificate.SharedKeys.v12167, maskMove260), (EN.Certificate.SharedKeys.v14349,
       maskMove484)]⟩,
     ⟨(blockIndex 7), (blockIndex 139), mark7, mark139, template48, [
       (EN.Certificate.SharedKeys.v12173, maskMove260), (EN.Certificate.SharedKeys.v14373,
       maskMove482)]⟩] (by checked_rfl)

end Representatives0320

namespace Representatives0352


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 140), mark7, mark140, template48, [
      (EN.Certificate.SharedKeys.v12180, maskMove260), (EN.Certificate.SharedKeys.v14354,
      maskMove485)]⟩,
     ⟨(blockIndex 7), (blockIndex 142), mark7, mark142, template49, [
       (EN.Certificate.SharedKeys.v12239, maskMove262), (EN.Certificate.SharedKeys.v14424,
       maskMove487)]⟩,
     ⟨(blockIndex 7), (blockIndex 143), mark7, mark143, template49, [
       (EN.Certificate.SharedKeys.v12244, maskMove262), (EN.Certificate.SharedKeys.v14430,
       maskMove487)]⟩,
     ⟨(blockIndex 7), (blockIndex 145), mark7, mark145, template49, [
       (EN.Certificate.SharedKeys.v12244, maskMove264), (EN.Certificate.SharedKeys.v14408,
       maskMove487)]⟩,
     ⟨(blockIndex 7), (blockIndex 146), mark7, mark146, template49, [
       (EN.Certificate.SharedKeys.v12255, maskMove262), (EN.Certificate.SharedKeys.v14459,
       maskMove487)]⟩,
     ⟨(blockIndex 7), (blockIndex 148), mark7, mark148, template49, [
       (EN.Certificate.SharedKeys.v12255, maskMove264), (EN.Certificate.SharedKeys.v14441,
       maskMove489)]⟩,
     ⟨(blockIndex 7), (blockIndex 149), mark7, mark149, template49, [
       (EN.Certificate.SharedKeys.v12261, maskMove262), (EN.Certificate.SharedKeys.v14465,
       maskMove487)]⟩,
     ⟨(blockIndex 7), (blockIndex 150), mark7, mark150, template49, [
       (EN.Certificate.SharedKeys.v12261, maskMove263), (EN.Certificate.SharedKeys.v14446,
       maskMove490)]⟩,
     ⟨(blockIndex 7), (blockIndex 152), mark7, mark152, template50, [
       (EN.Certificate.SharedKeys.v02287, maskMove22)]⟩,
     ⟨(blockIndex 7), (blockIndex 153), mark7, mark153, template50, [
       (EN.Certificate.SharedKeys.v02303, maskMove22)]⟩,
     ⟨(blockIndex 7), (blockIndex 155), mark7, mark155, template50, [
       (EN.Certificate.SharedKeys.v02339, maskMove22)]⟩,
     ⟨(blockIndex 7), (blockIndex 157), mark7, mark157, template50, [
       (EN.Certificate.SharedKeys.v02356, maskMove22)]⟩,
     ⟨(blockIndex 12), (blockIndex 12), mark12, mark12, template36, [
       (EN.Certificate.SharedKeys.v04677, maskMove141), (EN.Certificate.SharedKeys.v12459,
       maskMove352)]⟩,
     ⟨(blockIndex 12), (blockIndex 13), mark12, mark13, template37, [
       (EN.Certificate.SharedKeys.v02387, maskMove22)]⟩,
     ⟨(blockIndex 12), (blockIndex 14), mark12, mark14, template36, [
       (EN.Certificate.SharedKeys.v04683, maskMove141), (EN.Certificate.SharedKeys.v12470,
       maskMove352)]⟩,
     ⟨(blockIndex 12), (blockIndex 19), mark12, mark19, template38, [
       (EN.Certificate.SharedKeys.v02322, maskMove22)]⟩,
     ⟨(blockIndex 12), (blockIndex 20), mark12, mark20, template39, [
       (EN.Certificate.SharedKeys.v05900, maskMove143), (EN.Certificate.SharedKeys.v13046,
       maskMove354)]⟩,
     ⟨(blockIndex 12), (blockIndex 21), mark12, mark21, template38, [
       (EN.Certificate.SharedKeys.v02321, maskMove26)]⟩,
     ⟨(blockIndex 12), (blockIndex 22), mark12, mark22, template39, [
       (EN.Certificate.SharedKeys.v05924, maskMove143), (EN.Certificate.SharedKeys.v13074,
       maskMove354)]⟩,
     ⟨(blockIndex 12), (blockIndex 25), mark12, mark25, template38, [
       (EN.Certificate.SharedKeys.v02386, maskMove24)]⟩,
     ⟨(blockIndex 12), (blockIndex 26), mark12, mark26, template39, [
       (EN.Certificate.SharedKeys.v05939, maskMove144), (EN.Certificate.SharedKeys.v13079,
       maskMove355)]⟩,
     ⟨(blockIndex 12), (blockIndex 29), mark12, mark29, template39, [
       (EN.Certificate.SharedKeys.v05957, maskMove144), (EN.Certificate.SharedKeys.v13114,
       maskMove355)]⟩,
     ⟨(blockIndex 12), (blockIndex 30), mark12, mark30, template38, [
       (EN.Certificate.SharedKeys.v02385, maskMove27)]⟩,
     ⟨(blockIndex 12), (blockIndex 31), mark12, mark31, template39, [
       (EN.Certificate.SharedKeys.v05963, maskMove143), (EN.Certificate.SharedKeys.v13126,
       maskMove354)]⟩,
     ⟨(blockIndex 12), (blockIndex 32), mark12, mark32, template40, [
       (EN.Certificate.SharedKeys.v06835, maskMove145), (EN.Certificate.SharedKeys.v13207,
       maskMove356)]⟩,
     ⟨(blockIndex 12), (blockIndex 33), mark12, mark33, template40, [
       (EN.Certificate.SharedKeys.v06881, maskMove145), (EN.Certificate.SharedKeys.v13252,
       maskMove356)]⟩,
     ⟨(blockIndex 12), (blockIndex 35), mark12, mark35, template40, [
       (EN.Certificate.SharedKeys.v06921, maskMove145), (EN.Certificate.SharedKeys.v13163,
       maskMove356)]⟩,
     ⟨(blockIndex 12), (blockIndex 36), mark12, mark36, template40, [
       (EN.Certificate.SharedKeys.v06953, maskMove145), (EN.Certificate.SharedKeys.v13312,
       maskMove356)]⟩,
     ⟨(blockIndex 12), (blockIndex 38), mark12, mark38, template40, [
       (EN.Certificate.SharedKeys.v06959, maskMove145), (EN.Certificate.SharedKeys.v13299,
       maskMove356)]⟩,
     ⟨(blockIndex 12), (blockIndex 39), mark12, mark39, template40, [
       (EN.Certificate.SharedKeys.v06965, maskMove145), (EN.Certificate.SharedKeys.v13318,
       maskMove356)]⟩,
     ⟨(blockIndex 12), (blockIndex 61), mark12, mark61, template44, [
       (EN.Certificate.SharedKeys.v08934, maskMove173), (EN.Certificate.SharedKeys.v13852,
       maskMove388)]⟩,
     ⟨(blockIndex 12), (blockIndex 63), mark12, mark63, template44, [
       (EN.Certificate.SharedKeys.v08981, maskMove173), (EN.Certificate.SharedKeys.v13906,
       maskMove388)]⟩] (by checked_rfl)

end Representatives0352

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives0384


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 64), mark12, mark64, template44, [
      (EN.Certificate.SharedKeys.v09013, maskMove173), (EN.Certificate.SharedKeys.v13957,
      maskMove388)]⟩,
     ⟨(blockIndex 12), (blockIndex 65), mark12, mark65, template44, [
       (EN.Certificate.SharedKeys.v09020, maskMove173), (EN.Certificate.SharedKeys.v13964,
       maskMove388)]⟩,
     ⟨(blockIndex 12), (blockIndex 66), mark12, mark66, template44, [
       (EN.Certificate.SharedKeys.v09027, maskMove173), (EN.Certificate.SharedKeys.v13945,
       maskMove388)]⟩,
     ⟨(blockIndex 12), (blockIndex 69), mark12, mark69, template45, [
       (EN.Certificate.SharedKeys.v09381, maskMove174), (EN.Certificate.SharedKeys.v14128,
       maskMove389)]⟩,
     ⟨(blockIndex 12), (blockIndex 71), mark12, mark71, template45, [
       (EN.Certificate.SharedKeys.v09418, maskMove174), (EN.Certificate.SharedKeys.v14182,
       maskMove389)]⟩,
     ⟨(blockIndex 12), (blockIndex 72), mark12, mark72, template45, [
       (EN.Certificate.SharedKeys.v09418, maskMove175), (EN.Certificate.SharedKeys.v14075,
       maskMove389)]⟩,
     ⟨(blockIndex 12), (blockIndex 73), mark12, mark73, template45, [
       (EN.Certificate.SharedKeys.v09448, maskMove174), (EN.Certificate.SharedKeys.v14233,
       maskMove389)]⟩,
     ⟨(blockIndex 12), (blockIndex 74), mark12, mark74, template45, [
       (EN.Certificate.SharedKeys.v09455, maskMove174), (EN.Certificate.SharedKeys.v14240,
       maskMove389)]⟩,
     ⟨(blockIndex 12), (blockIndex 75), mark12, mark75, template45, [
       (EN.Certificate.SharedKeys.v09455, maskMove175), (EN.Certificate.SharedKeys.v14221,
       maskMove389)]⟩,
     ⟨(blockIndex 12), (blockIndex 133), mark12, mark133, template48, [
       (EN.Certificate.SharedKeys.v12154, maskMove260), (EN.Certificate.SharedKeys.v14344,
       maskMove482)]⟩,
     ⟨(blockIndex 12), (blockIndex 136), mark12, mark136, template48, [
       (EN.Certificate.SharedKeys.v12191, maskMove260), (EN.Certificate.SharedKeys.v14388,
       maskMove482)]⟩,
     ⟨(blockIndex 12), (blockIndex 138), mark12, mark138, template48, [
       (EN.Certificate.SharedKeys.v12197, maskMove260), (EN.Certificate.SharedKeys.v14359,
       maskMove484)]⟩,
     ⟨(blockIndex 12), (blockIndex 142), mark12, mark142, template49, [
       (EN.Certificate.SharedKeys.v12249, maskMove262), (EN.Certificate.SharedKeys.v14436,
       maskMove487)]⟩,
     ⟨(blockIndex 12), (blockIndex 145), mark12, mark145, template49, [
       (EN.Certificate.SharedKeys.v12249, maskMove266), (EN.Certificate.SharedKeys.v14413,
       maskMove487)]⟩,
     ⟨(blockIndex 12), (blockIndex 146), mark12, mark146, template49, [
       (EN.Certificate.SharedKeys.v12270, maskMove262), (EN.Certificate.SharedKeys.v14480,
       maskMove487)]⟩,
     ⟨(blockIndex 12), (blockIndex 148), mark12, mark148, template49, [
       (EN.Certificate.SharedKeys.v12270, maskMove264), (EN.Certificate.SharedKeys.v14451,
       maskMove489)]⟩,
     ⟨(blockIndex 12), (blockIndex 152), mark12, mark152, template50, [
       (EN.Certificate.SharedKeys.v02319, maskMove22)]⟩,
     ⟨(blockIndex 12), (blockIndex 155), mark12, mark155, template50, [
       (EN.Certificate.SharedKeys.v02383, maskMove22)]⟩,
     ⟨(blockIndex 13), (blockIndex 13), mark13, mark13, template21, [
       (EN.Certificate.SharedKeys.v00680, maskMove18)]⟩,
     ⟨(blockIndex 13), (blockIndex 14), mark13, mark14, template22, [
       (EN.Certificate.SharedKeys.v02403, maskMove22)]⟩,
     ⟨(blockIndex 13), (blockIndex 15), mark13, mark15, template21, [
       (EN.Certificate.SharedKeys.v00696, maskMove17)]⟩,
     ⟨(blockIndex 13), (blockIndex 16), mark13, mark16, template22, [
       (EN.Certificate.SharedKeys.v02419, maskMove22)]⟩,
     ⟨(blockIndex 13), (blockIndex 19), mark13, mark19, template23, [
       (EN.Certificate.SharedKeys.v00711, maskMove10)]⟩,
     ⟨(blockIndex 13), (blockIndex 20), mark13, mark20, template24, [
       (EN.Certificate.SharedKeys.v02301, maskMove30)]⟩,
     ⟨(blockIndex 13), (blockIndex 21), mark13, mark21, template23, [
       (EN.Certificate.SharedKeys.v00705, maskMove12)]⟩,
     ⟨(blockIndex 13), (blockIndex 22), mark13, mark22, template24, [
       (EN.Certificate.SharedKeys.v02333, maskMove30)]⟩,
     ⟨(blockIndex 13), (blockIndex 23), mark13, mark23, template23, [
       (EN.Certificate.SharedKeys.v00724, maskMove18)]⟩,
     ⟨(blockIndex 13), (blockIndex 24), mark13, mark24, template24, [
       (EN.Certificate.SharedKeys.v02350, maskMove32)]⟩,
     ⟨(blockIndex 13), (blockIndex 25), mark13, mark25, template23, [
       (EN.Certificate.SharedKeys.v00685, maskMove18)]⟩,
     ⟨(blockIndex 13), (blockIndex 26), mark13, mark26, template24, [
       (EN.Certificate.SharedKeys.v02281, maskMove32)]⟩,
     ⟨(blockIndex 13), (blockIndex 27), mark13, mark27, template23, [
       (EN.Certificate.SharedKeys.v00708, maskMove17)]⟩,
     ⟨(blockIndex 13), (blockIndex 28), mark13, mark28, template24, [
       (EN.Certificate.SharedKeys.v02297, maskMove33)]⟩] (by checked_rfl)

end Representatives0384

namespace Representatives0416


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 29), mark13, mark29, template24, [
      (EN.Certificate.SharedKeys.v02313, maskMove32)]⟩,
     ⟨(blockIndex 13), (blockIndex 30), mark13, mark30, template23, [
       (EN.Certificate.SharedKeys.v00699, maskMove20)]⟩,
     ⟨(blockIndex 13), (blockIndex 31), mark13, mark31, template24, [
       (EN.Certificate.SharedKeys.v02329, maskMove32)]⟩,
     ⟨(blockIndex 13), (blockIndex 32), mark13, mark32, template25, [
       (EN.Certificate.SharedKeys.v03300, maskMove36)]⟩,
     ⟨(blockIndex 13), (blockIndex 33), mark13, mark33, template25, [
       (EN.Certificate.SharedKeys.v03407, maskMove36)]⟩,
     ⟨(blockIndex 13), (blockIndex 34), mark13, mark34, template25, [
       (EN.Certificate.SharedKeys.v03420, maskMove36)]⟩,
     ⟨(blockIndex 13), (blockIndex 35), mark13, mark35, template25, [
       (EN.Certificate.SharedKeys.v03436, maskMove36)]⟩,
     ⟨(blockIndex 13), (blockIndex 36), mark13, mark36, template25, [
       (EN.Certificate.SharedKeys.v03349, maskMove36)]⟩,
     ⟨(blockIndex 13), (blockIndex 37), mark13, mark37, template25, [
       (EN.Certificate.SharedKeys.v03366, maskMove36)]⟩,
     ⟨(blockIndex 13), (blockIndex 38), mark13, mark38, template25, [
       (EN.Certificate.SharedKeys.v03386, maskMove36)]⟩,
     ⟨(blockIndex 13), (blockIndex 39), mark13, mark39, template25, [
       (EN.Certificate.SharedKeys.v03457, maskMove36)]⟩,
     ⟨(blockIndex 13), (blockIndex 61), mark13, mark61, template29, [
       (EN.Certificate.SharedKeys.v03295, maskMove48)]⟩,
     ⟨(blockIndex 13), (blockIndex 63), mark13, mark63, template29, [
       (EN.Certificate.SharedKeys.v03328, maskMove50)]⟩,
     ⟨(blockIndex 13), (blockIndex 64), mark13, mark64, template29, [
       (EN.Certificate.SharedKeys.v03279, maskMove50)]⟩,
     ⟨(blockIndex 13), (blockIndex 65), mark13, mark65, template29, [
       (EN.Certificate.SharedKeys.v03291, maskMove50)]⟩,
     ⟨(blockIndex 13), (blockIndex 66), mark13, mark66, template29, [
       (EN.Certificate.SharedKeys.v03312, maskMove50)]⟩,
     ⟨(blockIndex 13), (blockIndex 69), mark13, mark69, template30, [
       (EN.Certificate.SharedKeys.v03659, maskMove60)]⟩,
     ⟨(blockIndex 13), (blockIndex 71), mark13, mark71, template30, [
       (EN.Certificate.SharedKeys.v03695, maskMove62)]⟩,
     ⟨(blockIndex 13), (blockIndex 72), mark13, mark72, template30, [
       (EN.Certificate.SharedKeys.v03695, maskMove63)]⟩,
     ⟨(blockIndex 13), (blockIndex 73), mark13, mark73, template30, [
       (EN.Certificate.SharedKeys.v03647, maskMove62)]⟩,
     ⟨(blockIndex 13), (blockIndex 74), mark13, mark74, template30, [
       (EN.Certificate.SharedKeys.v03674, maskMove60)]⟩,
     ⟨(blockIndex 13), (blockIndex 75), mark13, mark75, template30, [
       (EN.Certificate.SharedKeys.v03674, maskMove61)]⟩,
     ⟨(blockIndex 13), (blockIndex 78), mark13, mark78, template51, [
       (EN.Certificate.SharedKeys.v00701, maskMove10)]⟩,
     ⟨(blockIndex 13), (blockIndex 79), mark13, mark79, template52, [
       (EN.Certificate.SharedKeys.v02409, maskMove67)]⟩,
     ⟨(blockIndex 13), (blockIndex 82), mark13, mark82, template51, [
       (EN.Certificate.SharedKeys.v00722, maskMove18)]⟩,
     ⟨(blockIndex 13), (blockIndex 83), mark13, mark83, template52, [
       (EN.Certificate.SharedKeys.v02355, maskMove64)]⟩,
     ⟨(blockIndex 13), (blockIndex 84), mark13, mark84, template51, [
       (EN.Certificate.SharedKeys.v00682, maskMove18)]⟩,
     ⟨(blockIndex 13), (blockIndex 85), mark13, mark85, template52, [
       (EN.Certificate.SharedKeys.v02393, maskMove68)]⟩,
     ⟨(blockIndex 13), (blockIndex 86), mark13, mark86, template51, [
       (EN.Certificate.SharedKeys.v00699, maskMove16)]⟩,
     ⟨(blockIndex 13), (blockIndex 87), mark13, mark87, template52, [
       (EN.Certificate.SharedKeys.v02329, maskMove67)]⟩,
     ⟨(blockIndex 13), (blockIndex 90), mark13, mark90, template52, [
       (EN.Certificate.SharedKeys.v02377, maskMove68)]⟩,
     ⟨(blockIndex 13), (blockIndex 91), mark13, mark91, template53, [
       (EN.Certificate.SharedKeys.v03463, maskMove69)]⟩] (by checked_rfl)

end Representatives0416

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives0448


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 93), mark13, mark93, template53, [
      (EN.Certificate.SharedKeys.v03333, maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 94), mark13, mark94, template53, [
       (EN.Certificate.SharedKeys.v03507, maskMove69)]⟩,
     ⟨(blockIndex 13), (blockIndex 95), mark13, mark95, template53, [
       (EN.Certificate.SharedKeys.v03518, maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 96), mark13, mark96, template53, [
       (EN.Certificate.SharedKeys.v03457, maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 98), mark13, mark98, template53, [
       (EN.Certificate.SharedKeys.v03502, maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 99), mark13, mark99, template54, [
       (EN.Certificate.SharedKeys.v03361, maskMove75)]⟩,
     ⟨(blockIndex 13), (blockIndex 100), mark13, mark100, template54, [
       (EN.Certificate.SharedKeys.v03448, maskMove75)]⟩,
     ⟨(blockIndex 13), (blockIndex 101), mark13, mark101, template54, [
       (EN.Certificate.SharedKeys.v03414, maskMove75)]⟩,
     ⟨(blockIndex 13), (blockIndex 102), mark13, mark102, template54, [
       (EN.Certificate.SharedKeys.v03340, maskMove75)]⟩,
     ⟨(blockIndex 13), (blockIndex 103), mark13, mark103, template54, [
       (EN.Certificate.SharedKeys.v03291, maskMove75)]⟩,
     ⟨(blockIndex 13), (blockIndex 104), mark13, mark104, template54, [
       (EN.Certificate.SharedKeys.v03377, maskMove75)]⟩,
     ⟨(blockIndex 13), (blockIndex 105), mark13, mark105, template54, [
       (EN.Certificate.SharedKeys.v03398, maskMove75)]⟩,
     ⟨(blockIndex 13), (blockIndex 106), mark13, mark106, template54, [
       (EN.Certificate.SharedKeys.v03427, maskMove75)]⟩,
     ⟨(blockIndex 13), (blockIndex 107), mark13, mark107, template55, [
       (EN.Certificate.SharedKeys.v03679, maskMove80)]⟩,
     ⟨(blockIndex 13), (blockIndex 108), mark13, mark108, template55, [
       (EN.Certificate.SharedKeys.v03744, maskMove80)]⟩,
     ⟨(blockIndex 13), (blockIndex 109), mark13, mark109, template55, [
       (EN.Certificate.SharedKeys.v03700, maskMove81)]⟩,
     ⟨(blockIndex 13), (blockIndex 110), mark13, mark110, template55, [
       (EN.Certificate.SharedKeys.v03757, maskMove80)]⟩,
     ⟨(blockIndex 13), (blockIndex 111), mark13, mark111, template55, [
       (EN.Certificate.SharedKeys.v03711, maskMove83)]⟩,
     ⟨(blockIndex 13), (blockIndex 112), mark13, mark112, template55, [
       (EN.Certificate.SharedKeys.v03674, maskMove83)]⟩,
     ⟨(blockIndex 13), (blockIndex 113), mark13, mark113, template55, [
       (EN.Certificate.SharedKeys.v03724, maskMove83)]⟩,
     ⟨(blockIndex 13), (blockIndex 114), mark13, mark114, template55, [
       (EN.Certificate.SharedKeys.v03739, maskMove84)]⟩,
     ⟨(blockIndex 13), (blockIndex 115), mark13, mark115, template55, [
       (EN.Certificate.SharedKeys.v03752, maskMove85)]⟩,
     ⟨(blockIndex 13), (blockIndex 133), mark13, mark133, template33, [
       (EN.Certificate.SharedKeys.v03670, maskMove97)]⟩,
     ⟨(blockIndex 13), (blockIndex 135), mark13, mark135, template33, [
       (EN.Certificate.SharedKeys.v03691, maskMove97)]⟩,
     ⟨(blockIndex 13), (blockIndex 136), mark13, mark136, template33, [
       (EN.Certificate.SharedKeys.v03643, maskMove102)]⟩,
     ⟨(blockIndex 13), (blockIndex 137), mark13, mark137, template33, [
       (EN.Certificate.SharedKeys.v03655, maskMove102)]⟩,
     ⟨(blockIndex 13), (blockIndex 138), mark13, mark138, template33, [
       (EN.Certificate.SharedKeys.v03667, maskMove102)]⟩,
     ⟨(blockIndex 13), (blockIndex 141), mark13, mark141, template33, [
       (EN.Certificate.SharedKeys.v03688, maskMove102)]⟩,
     ⟨(blockIndex 13), (blockIndex 142), mark13, mark142, template34, [
       (EN.Certificate.SharedKeys.v03773, maskMove119)]⟩,
     ⟨(blockIndex 13), (blockIndex 144), mark13, mark144, template34, [
       (EN.Certificate.SharedKeys.v03784, maskMove125)]⟩,
     ⟨(blockIndex 13), (blockIndex 145), mark13, mark145, template34, [
       (EN.Certificate.SharedKeys.v03784, maskMove126)]⟩,
     ⟨(blockIndex 13), (blockIndex 146), mark13, mark146, template34, [
       (EN.Certificate.SharedKeys.v03761, maskMove135)]⟩] (by checked_rfl)

end Representatives0448

namespace Representatives0480


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 147), mark13, mark147, template34, [
      (EN.Certificate.SharedKeys.v03769, maskMove133)]⟩,
     ⟨(blockIndex 13), (blockIndex 148), mark13, mark148, template34, [
       (EN.Certificate.SharedKeys.v03769, maskMove134)]⟩,
     ⟨(blockIndex 13), (blockIndex 151), mark13, mark151, template34, [
       (EN.Certificate.SharedKeys.v03781, maskMove135)]⟩,
     ⟨(blockIndex 13), (blockIndex 152), mark13, mark152, template35, [
       (EN.Certificate.SharedKeys.v00700, maskMove10)]⟩,
     ⟨(blockIndex 13), (blockIndex 154), mark13, mark154, template35, [
       (EN.Certificate.SharedKeys.v00719, maskMove18)]⟩,
     ⟨(blockIndex 13), (blockIndex 155), mark13, mark155, template35, [
       (EN.Certificate.SharedKeys.v00679, maskMove18)]⟩,
     ⟨(blockIndex 13), (blockIndex 156), mark13, mark156, template35, [
       (EN.Certificate.SharedKeys.v00695, maskMove17)]⟩,
     ⟨(blockIndex 14), (blockIndex 14), mark14, mark14, template36, [
       (EN.Certificate.SharedKeys.v04688, maskMove141), (EN.Certificate.SharedKeys.v12510,
       maskMove352)]⟩,
     ⟨(blockIndex 14), (blockIndex 16), mark14, mark16, template36, [
       (EN.Certificate.SharedKeys.v04693, maskMove141), (EN.Certificate.SharedKeys.v12515,
       maskMove352)]⟩,
     ⟨(blockIndex 14), (blockIndex 19), mark14, mark19, template38, [
       (EN.Certificate.SharedKeys.v02343, maskMove22)]⟩,
     ⟨(blockIndex 14), (blockIndex 20), mark14, mark20, template39, [
       (EN.Certificate.SharedKeys.v05893, maskMove144), (EN.Certificate.SharedKeys.v13038,
       maskMove355)]⟩,
     ⟨(blockIndex 14), (blockIndex 21), mark14, mark21, template38, [
       (EN.Certificate.SharedKeys.v02342, maskMove24)]⟩,
     ⟨(blockIndex 14), (blockIndex 22), mark14, mark22, template39, [
       (EN.Certificate.SharedKeys.v05929, maskMove144), (EN.Certificate.SharedKeys.v13093,
       maskMove355)]⟩,
     ⟨(blockIndex 14), (blockIndex 23), mark14, mark23, template38, [
       (EN.Certificate.SharedKeys.v02358, maskMove27)]⟩,
     ⟨(blockIndex 14), (blockIndex 24), mark14, mark24, template39, [
       (EN.Certificate.SharedKeys.v05933, maskMove144), (EN.Certificate.SharedKeys.v13097,
       maskMove355)]⟩,
     ⟨(blockIndex 14), (blockIndex 25), mark14, mark25, template38, [
       (EN.Certificate.SharedKeys.v02402, maskMove24)]⟩,
     ⟨(blockIndex 14), (blockIndex 26), mark14, mark26, template39, [
       (EN.Certificate.SharedKeys.v05910, maskMove144), (EN.Certificate.SharedKeys.v13059,
       maskMove355)]⟩,
     ⟨(blockIndex 14), (blockIndex 27), mark14, mark27, template38, [
       (EN.Certificate.SharedKeys.v02418, maskMove22)]⟩,
     ⟨(blockIndex 14), (blockIndex 28), mark14, mark28, template39, [
       (EN.Certificate.SharedKeys.v05916, maskMove144), (EN.Certificate.SharedKeys.v13065,
       maskMove355)]⟩,
     ⟨(blockIndex 14), (blockIndex 29), mark14, mark29, template39, [
       (EN.Certificate.SharedKeys.v05923, maskMove144), (EN.Certificate.SharedKeys.v13072,
       maskMove355)]⟩,
     ⟨(blockIndex 14), (blockIndex 30), mark14, mark30, template38, [
       (EN.Certificate.SharedKeys.v02417, maskMove26)]⟩,
     ⟨(blockIndex 14), (blockIndex 31), mark14, mark31, template39, [
       (EN.Certificate.SharedKeys.v05946, maskMove144), (EN.Certificate.SharedKeys.v13102,
       maskMove355)]⟩,
     ⟨(blockIndex 14), (blockIndex 32), mark14, mark32, template40, [
       (EN.Certificate.SharedKeys.v06842, maskMove145), (EN.Certificate.SharedKeys.v13226,
       maskMove356)]⟩,
     ⟨(blockIndex 14), (blockIndex 33), mark14, mark33, template40, [
       (EN.Certificate.SharedKeys.v06888, maskMove145), (EN.Certificate.SharedKeys.v13273,
       maskMove356)]⟩,
     ⟨(blockIndex 14), (blockIndex 34), mark14, mark34, template40, [
       (EN.Certificate.SharedKeys.v06895, maskMove146), (EN.Certificate.SharedKeys.v13280,
       maskMove357)]⟩,
     ⟨(blockIndex 14), (blockIndex 35), mark14, mark35, template40, [
       (EN.Certificate.SharedKeys.v06928, maskMove145), (EN.Certificate.SharedKeys.v13182,
       maskMove356)]⟩,
     ⟨(blockIndex 14), (blockIndex 36), mark14, mark36, template40, [
       (EN.Certificate.SharedKeys.v06972, maskMove145), (EN.Certificate.SharedKeys.v13369,
       maskMove356)]⟩,
     ⟨(blockIndex 14), (blockIndex 37), mark14, mark37, template40, [
       (EN.Certificate.SharedKeys.v06978, maskMove145), (EN.Certificate.SharedKeys.v13375,
       maskMove356)]⟩,
     ⟨(blockIndex 14), (blockIndex 38), mark14, mark38, template40, [
       (EN.Certificate.SharedKeys.v06985, maskMove145), (EN.Certificate.SharedKeys.v13337,
       maskMove356)]⟩,
     ⟨(blockIndex 14), (blockIndex 39), mark14, mark39, template40, [
       (EN.Certificate.SharedKeys.v06992, maskMove145), (EN.Certificate.SharedKeys.v13382,
       maskMove356)]⟩,
     ⟨(blockIndex 14), (blockIndex 61), mark14, mark61, template44, [
       (EN.Certificate.SharedKeys.v08941, maskMove173), (EN.Certificate.SharedKeys.v13880,
       maskMove388)]⟩,
     ⟨(blockIndex 14), (blockIndex 63), mark14, mark63, template44, [
       (EN.Certificate.SharedKeys.v08987, maskMove173), (EN.Certificate.SharedKeys.v13925,
       maskMove388)]⟩] (by checked_rfl)

end Representatives0480

end EN.Certificate.ReplayFlagActions.Block340
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives0512


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 64), mark14, mark64, template44, [
      (EN.Certificate.SharedKeys.v09033, maskMove173), (EN.Certificate.SharedKeys.v14030,
      maskMove388)]⟩,
     ⟨(blockIndex 14), (blockIndex 65), mark14, mark65, template44, [
       (EN.Certificate.SharedKeys.v09040, maskMove173), (EN.Certificate.SharedKeys.v14037,
       maskMove388)]⟩,
     ⟨(blockIndex 14), (blockIndex 66), mark14, mark66, template44, [
       (EN.Certificate.SharedKeys.v09047, maskMove173), (EN.Certificate.SharedKeys.v13991,
       maskMove388)]⟩,
     ⟨(blockIndex 14), (blockIndex 69), mark14, mark69, template45, [
       (EN.Certificate.SharedKeys.v09387, maskMove174), (EN.Certificate.SharedKeys.v14156,
       maskMove389)]⟩,
     ⟨(blockIndex 14), (blockIndex 71), mark14, mark71, template45, [
       (EN.Certificate.SharedKeys.v09424, maskMove174), (EN.Certificate.SharedKeys.v14201,
       maskMove389)]⟩,
     ⟨(blockIndex 14), (blockIndex 72), mark14, mark72, template45, [
       (EN.Certificate.SharedKeys.v09424, maskMove175), (EN.Certificate.SharedKeys.v14094,
       maskMove389)]⟩,
     ⟨(blockIndex 14), (blockIndex 73), mark14, mark73, template45, [
       (EN.Certificate.SharedKeys.v09460, maskMove174), (EN.Certificate.SharedKeys.v14306,
       maskMove389)]⟩,
     ⟨(blockIndex 14), (blockIndex 74), mark14, mark74, template45, [
       (EN.Certificate.SharedKeys.v09467, maskMove174), (EN.Certificate.SharedKeys.v14313,
       maskMove389)]⟩,
     ⟨(blockIndex 14), (blockIndex 75), mark14, mark75, template45, [
       (EN.Certificate.SharedKeys.v09467, maskMove175), (EN.Certificate.SharedKeys.v14267,
       maskMove389)]⟩,
     ⟨(blockIndex 14), (blockIndex 78), mark14, mark78, template56, [
       (EN.Certificate.SharedKeys.v02341, maskMove22)]⟩,
     ⟨(blockIndex 14), (blockIndex 79), mark14, mark79, template57, [
       (EN.Certificate.SharedKeys.v05947, maskMove212), (EN.Certificate.SharedKeys.v13104,
       maskMove420)]⟩,
     ⟨(blockIndex 14), (blockIndex 82), mark14, mark82, template56, [
       (EN.Certificate.SharedKeys.v02359, maskMove25)]⟩,
     ⟨(blockIndex 14), (blockIndex 83), mark14, mark83, template57, [
       (EN.Certificate.SharedKeys.v05904, maskMove213), (EN.Certificate.SharedKeys.v13054,
       maskMove421)]⟩,
     ⟨(blockIndex 14), (blockIndex 84), mark14, mark84, template56, [
       (EN.Certificate.SharedKeys.v02401, maskMove22)]⟩,
     ⟨(blockIndex 14), (blockIndex 85), mark14, mark85, template57, [
       (EN.Certificate.SharedKeys.v05967, maskMove213), (EN.Certificate.SharedKeys.v13138,
       maskMove421)]⟩,
     ⟨(blockIndex 14), (blockIndex 86), mark14, mark86, template56, [
       (EN.Certificate.SharedKeys.v02417, maskMove22)]⟩,
     ⟨(blockIndex 14), (blockIndex 87), mark14, mark87, template57, [
       (EN.Certificate.SharedKeys.v05946, maskMove213), (EN.Certificate.SharedKeys.v13102,
       maskMove421)]⟩,
     ⟨(blockIndex 14), (blockIndex 90), mark14, mark90, template57, [
       (EN.Certificate.SharedKeys.v05962, maskMove213), (EN.Certificate.SharedKeys.v13124,
       maskMove421)]⟩,
     ⟨(blockIndex 14), (blockIndex 91), mark14, mark91, template58, [
       (EN.Certificate.SharedKeys.v06909, maskMove214), (EN.Certificate.SharedKeys.v13287,
       maskMove422)]⟩,
     ⟨(blockIndex 14), (blockIndex 93), mark14, mark93, template58, [
       (EN.Certificate.SharedKeys.v06854, maskMove214), (EN.Certificate.SharedKeys.v13232,
       maskMove422)]⟩,
     ⟨(blockIndex 14), (blockIndex 94), mark14, mark94, template58, [
       (EN.Certificate.SharedKeys.v06940, maskMove214), (EN.Certificate.SharedKeys.v13188,
       maskMove422)]⟩,
     ⟨(blockIndex 14), (blockIndex 95), mark14, mark95, template58, [
       (EN.Certificate.SharedKeys.v07010, maskMove214), (EN.Certificate.SharedKeys.v13388,
       maskMove422)]⟩,
     ⟨(blockIndex 14), (blockIndex 96), mark14, mark96, template58, [
       (EN.Certificate.SharedKeys.v06992, maskMove214), (EN.Certificate.SharedKeys.v13382,
       maskMove422)]⟩,
     ⟨(blockIndex 14), (blockIndex 98), mark14, mark98, template58, [
       (EN.Certificate.SharedKeys.v07004, maskMove214), (EN.Certificate.SharedKeys.v13343,
       maskMove422)]⟩,
     ⟨(blockIndex 14), (blockIndex 99), mark14, mark99, template59, [
       (EN.Certificate.SharedKeys.v08948, maskMove221), (EN.Certificate.SharedKeys.v13887,
       maskMove429)]⟩,
     ⟨(blockIndex 14), (blockIndex 100), mark14, mark100, template59, [
       (EN.Certificate.SharedKeys.v08994, maskMove221), (EN.Certificate.SharedKeys.v13932,
       maskMove429)]⟩,
     ⟨(blockIndex 14), (blockIndex 101), mark14, mark101, template59, [
       (EN.Certificate.SharedKeys.v08962, maskMove222), (EN.Certificate.SharedKeys.v13894,
       maskMove430)]⟩,
     ⟨(blockIndex 14), (blockIndex 102), mark14, mark102, template59, [
       (EN.Certificate.SharedKeys.v09054, maskMove221), (EN.Certificate.SharedKeys.v14044,
       maskMove429)]⟩,
     ⟨(blockIndex 14), (blockIndex 103), mark14, mark103, template59, [
       (EN.Certificate.SharedKeys.v09040, maskMove221), (EN.Certificate.SharedKeys.v14037,
       maskMove429)]⟩,
     ⟨(blockIndex 14), (blockIndex 104), mark14, mark104, template59, [
       (EN.Certificate.SharedKeys.v09061, maskMove221), (EN.Certificate.SharedKeys.v13998,
       maskMove429)]⟩,
     ⟨(blockIndex 14), (blockIndex 105), mark14, mark105, template59, [
       (EN.Certificate.SharedKeys.v09067, maskMove221), (EN.Certificate.SharedKeys.v14050,
       maskMove429)]⟩,
     ⟨(blockIndex 14), (blockIndex 106), mark14, mark106, template59, [
       (EN.Certificate.SharedKeys.v09074, maskMove221), (EN.Certificate.SharedKeys.v14005,
       maskMove430)]⟩] (by checked_rfl)

end Representatives0512

namespace Representatives0544


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 107), mark14, mark107, template60, [
      (EN.Certificate.SharedKeys.v09394, maskMove223), (EN.Certificate.SharedKeys.v14163,
      maskMove431)]⟩,
     ⟨(blockIndex 14), (blockIndex 108), mark14, mark108, template60, [
       (EN.Certificate.SharedKeys.v09431, maskMove223), (EN.Certificate.SharedKeys.v14208,
       maskMove431)]⟩,
     ⟨(blockIndex 14), (blockIndex 109), mark14, mark109, template60, [
       (EN.Certificate.SharedKeys.v09401, maskMove225), (EN.Certificate.SharedKeys.v14170,
       maskMove432)]⟩,
     ⟨(blockIndex 14), (blockIndex 110), mark14, mark110, template60, [
       (EN.Certificate.SharedKeys.v09438, maskMove224), (EN.Certificate.SharedKeys.v14101,
       maskMove431)]⟩,
     ⟨(blockIndex 14), (blockIndex 111), mark14, mark111, template60, [
       (EN.Certificate.SharedKeys.v09474, maskMove223), (EN.Certificate.SharedKeys.v14320,
       maskMove431)]⟩,
     ⟨(blockIndex 14), (blockIndex 112), mark14, mark112, template60, [
       (EN.Certificate.SharedKeys.v09467, maskMove223), (EN.Certificate.SharedKeys.v14313,
       maskMove431)]⟩,
     ⟨(blockIndex 14), (blockIndex 113), mark14, mark113, template60, [
       (EN.Certificate.SharedKeys.v09480, maskMove223), (EN.Certificate.SharedKeys.v14274,
       maskMove431)]⟩,
     ⟨(blockIndex 14), (blockIndex 114), mark14, mark114, template60, [
       (EN.Certificate.SharedKeys.v09486, maskMove223), (EN.Certificate.SharedKeys.v14326,
       maskMove431)]⟩,
     ⟨(blockIndex 14), (blockIndex 115), mark14, mark115, template60, [
       (EN.Certificate.SharedKeys.v09491, maskMove223), (EN.Certificate.SharedKeys.v14281,
       maskMove432)]⟩,
     ⟨(blockIndex 14), (blockIndex 133), mark14, mark133, template48, [
       (EN.Certificate.SharedKeys.v12161, maskMove260), (EN.Certificate.SharedKeys.v14367,
       maskMove482)]⟩,
     ⟨(blockIndex 14), (blockIndex 135), mark14, mark135, template48, [
       (EN.Certificate.SharedKeys.v12173, maskMove261), (EN.Certificate.SharedKeys.v14373,
       maskMove483)]⟩,
     ⟨(blockIndex 14), (blockIndex 136), mark14, mark136, template48, [
       (EN.Certificate.SharedKeys.v12203, maskMove260), (EN.Certificate.SharedKeys.v14393,
       maskMove484)]⟩,
     ⟨(blockIndex 14), (blockIndex 137), mark14, mark137, template48, [
       (EN.Certificate.SharedKeys.v12209, maskMove260), (EN.Certificate.SharedKeys.v14398,
       maskMove484)]⟩,
     ⟨(blockIndex 14), (blockIndex 138), mark14, mark138, template48, [
       (EN.Certificate.SharedKeys.v12216, maskMove260), (EN.Certificate.SharedKeys.v14366,
       maskMove484)]⟩,
     ⟨(blockIndex 14), (blockIndex 141), mark14, mark141, template48, [
       (EN.Certificate.SharedKeys.v12222, maskMove260), (EN.Certificate.SharedKeys.v14372,
       maskMove486)]⟩,
     ⟨(blockIndex 14), (blockIndex 142), mark14, mark142, template49, [
       (EN.Certificate.SharedKeys.v12255, maskMove262), (EN.Certificate.SharedKeys.v14459,
       maskMove487)]⟩,
     ⟨(blockIndex 14), (blockIndex 144), mark14, mark144, template49, [
       (EN.Certificate.SharedKeys.v12261, maskMove265), (EN.Certificate.SharedKeys.v14465,
       maskMove488)]⟩,
     ⟨(blockIndex 14), (blockIndex 145), mark14, mark145, template49, [
       (EN.Certificate.SharedKeys.v12261, maskMove266), (EN.Certificate.SharedKeys.v14418,
       maskMove489)]⟩,
     ⟨(blockIndex 14), (blockIndex 146), mark14, mark146, template49, [
       (EN.Certificate.SharedKeys.v12275, maskMove262), (EN.Certificate.SharedKeys.v14485,
       maskMove489)]⟩,
     ⟨(blockIndex 14), (blockIndex 147), mark14, mark147, template49, [
       (EN.Certificate.SharedKeys.v12281, maskMove262), (EN.Certificate.SharedKeys.v14490,
       maskMove489)]⟩,
     ⟨(blockIndex 14), (blockIndex 148), mark14, mark148, template49, [
       (EN.Certificate.SharedKeys.v12281, maskMove263), (EN.Certificate.SharedKeys.v14458,
       maskMove489)]⟩,
     ⟨(blockIndex 14), (blockIndex 151), mark14, mark151, template49, [
       (EN.Certificate.SharedKeys.v12285, maskMove262), (EN.Certificate.SharedKeys.v14464,
       maskMove491)]⟩,
     ⟨(blockIndex 14), (blockIndex 152), mark14, mark152, template50, [
       (EN.Certificate.SharedKeys.v02339, maskMove22)]⟩,
     ⟨(blockIndex 14), (blockIndex 154), mark14, mark154, template50, [
       (EN.Certificate.SharedKeys.v02356, maskMove25)]⟩,
     ⟨(blockIndex 14), (blockIndex 155), mark14, mark155, template50, [
       (EN.Certificate.SharedKeys.v02399, maskMove22)]⟩,
     ⟨(blockIndex 14), (blockIndex 156), mark14, mark156, template50, [
       (EN.Certificate.SharedKeys.v02415, maskMove22)]⟩,
     ⟨(blockIndex 19), (blockIndex 19), mark19, mark19, template61, [
       (EN.Certificate.SharedKeys.v00692, maskMove0)]⟩,
     ⟨(blockIndex 19), (blockIndex 20), mark19, mark20, template62, [
       (EN.Certificate.SharedKeys.v02290, maskMove28)]⟩,
     ⟨(blockIndex 19), (blockIndex 21), mark19, mark21, template61, [
       (EN.Certificate.SharedKeys.v00711, maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 22), mark19, mark22, template62, [
       (EN.Certificate.SharedKeys.v02343, maskMove28)]⟩,
     ⟨(blockIndex 19), (blockIndex 25), mark19, mark25, template61, [
       (EN.Certificate.SharedKeys.v00715, maskMove10)]⟩,
     ⟨(blockIndex 19), (blockIndex 26), mark19, mark26, template62, [
       (EN.Certificate.SharedKeys.v02306, maskMove30)]⟩] (by checked_rfl)

end Representatives0544

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives0576


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 29), mark19, mark29, template62, [
      (EN.Certificate.SharedKeys.v02322, maskMove28)]⟩,
     ⟨(blockIndex 19), (blockIndex 30), mark19, mark30, template61, [
       (EN.Certificate.SharedKeys.v00722, maskMove14)]⟩,
     ⟨(blockIndex 19), (blockIndex 31), mark19, mark31, template62, [
       (EN.Certificate.SharedKeys.v02359, maskMove28)]⟩,
     ⟨(blockIndex 19), (blockIndex 32), mark19, mark32, template63, [
       (EN.Certificate.SharedKeys.v03285, maskMove34)]⟩,
     ⟨(blockIndex 19), (blockIndex 33), mark19, mark33, template63, [
       (EN.Certificate.SharedKeys.v03305, maskMove34)]⟩,
     ⟨(blockIndex 19), (blockIndex 35), mark19, mark35, template63, [
       (EN.Certificate.SharedKeys.v03321, maskMove34)]⟩,
     ⟨(blockIndex 19), (blockIndex 36), mark19, mark36, template63, [
       (EN.Certificate.SharedKeys.v03305, maskMove36)]⟩,
     ⟨(blockIndex 19), (blockIndex 38), mark19, mark38, template63, [
       (EN.Certificate.SharedKeys.v03321, maskMove36)]⟩,
     ⟨(blockIndex 19), (blockIndex 39), mark19, mark39, template63, [
       (EN.Certificate.SharedKeys.v03334, maskMove34)]⟩,
     ⟨(blockIndex 19), (blockIndex 40), mark19, mark40, template64, [
       (EN.Certificate.SharedKeys.v00691, maskMove1)]⟩,
     ⟨(blockIndex 19), (blockIndex 41), mark19, mark41, template65, [
       (EN.Certificate.SharedKeys.v02398, maskMove38)]⟩,
     ⟨(blockIndex 19), (blockIndex 42), mark19, mark42, template64, [
       (EN.Certificate.SharedKeys.v00712, maskMove0)]⟩,
     ⟨(blockIndex 19), (blockIndex 43), mark19, mark43, template65, [
       (EN.Certificate.SharedKeys.v02337, maskMove38)]⟩,
     ⟨(blockIndex 19), (blockIndex 44), mark19, mark44, template64, [
       (EN.Certificate.SharedKeys.v00710, maskMove3)]⟩,
     ⟨(blockIndex 19), (blockIndex 45), mark19, mark45, template65, [
       (EN.Certificate.SharedKeys.v02413, maskMove39)]⟩,
     ⟨(blockIndex 19), (blockIndex 46), mark19, mark46, template64, [
       (EN.Certificate.SharedKeys.v00712, maskMove5)]⟩,
     ⟨(blockIndex 19), (blockIndex 47), mark19, mark47, template65, [
       (EN.Certificate.SharedKeys.v02337, maskMove40)]⟩,
     ⟨(blockIndex 19), (blockIndex 48), mark19, mark48, template64, [
       (EN.Certificate.SharedKeys.v00710, maskMove11)]⟩,
     ⟨(blockIndex 19), (blockIndex 49), mark19, mark49, template65, [
       (EN.Certificate.SharedKeys.v02413, maskMove42)]⟩,
     ⟨(blockIndex 19), (blockIndex 50), mark19, mark50, template64, [
       (EN.Certificate.SharedKeys.v00725, maskMove15)]⟩,
     ⟨(blockIndex 19), (blockIndex 51), mark19, mark51, template65, [
       (EN.Certificate.SharedKeys.v02351, maskMove41)]⟩,
     ⟨(blockIndex 19), (blockIndex 52), mark19, mark52, template65, [
       (EN.Certificate.SharedKeys.v02382, maskMove38)]⟩,
     ⟨(blockIndex 19), (blockIndex 53), mark19, mark53, template66, [
       (EN.Certificate.SharedKeys.v03353, maskMove44)]⟩,
     ⟨(blockIndex 19), (blockIndex 54), mark19, mark54, template66, [
       (EN.Certificate.SharedKeys.v03304, maskMove44)]⟩,
     ⟨(blockIndex 19), (blockIndex 55), mark19, mark55, template66, [
       (EN.Certificate.SharedKeys.v03369, maskMove45)]⟩,
     ⟨(blockIndex 19), (blockIndex 56), mark19, mark56, template66, [
       (EN.Certificate.SharedKeys.v03390, maskMove44)]⟩,
     ⟨(blockIndex 19), (blockIndex 57), mark19, mark57, template66, [
       (EN.Certificate.SharedKeys.v03406, maskMove46)]⟩,
     ⟨(blockIndex 19), (blockIndex 58), mark19, mark58, template66, [
       (EN.Certificate.SharedKeys.v03461, maskMove44)]⟩,
     ⟨(blockIndex 19), (blockIndex 59), mark19, mark59, template66, [
       (EN.Certificate.SharedKeys.v03418, maskMove47)]⟩,
     ⟨(blockIndex 19), (blockIndex 60), mark19, mark60, template66, [
       (EN.Certificate.SharedKeys.v03440, maskMove44)]⟩,
     ⟨(blockIndex 19), (blockIndex 61), mark19, mark61, template67, [
       (EN.Certificate.SharedKeys.v03353, maskMove48)]⟩,
     ⟨(blockIndex 19), (blockIndex 62), mark19, mark62, template67, [
       (EN.Certificate.SharedKeys.v03406, maskMove49)]⟩] (by checked_rfl)

end Representatives0576

namespace Representatives0608


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 63), mark19, mark63, template67, [
      (EN.Certificate.SharedKeys.v03461, maskMove48)]⟩,
     ⟨(blockIndex 19), (blockIndex 64), mark19, mark64, template67, [
       (EN.Certificate.SharedKeys.v03304, maskMove48)]⟩,
     ⟨(blockIndex 19), (blockIndex 65), mark19, mark65, template67, [
       (EN.Certificate.SharedKeys.v03369, maskMove50)]⟩,
     ⟨(blockIndex 19), (blockIndex 66), mark19, mark66, template67, [
       (EN.Certificate.SharedKeys.v03390, maskMove48)]⟩,
     ⟨(blockIndex 19), (blockIndex 67), mark19, mark67, template67, [
       (EN.Certificate.SharedKeys.v03418, maskMove51)]⟩,
     ⟨(blockIndex 19), (blockIndex 68), mark19, mark68, template67, [
       (EN.Certificate.SharedKeys.v03440, maskMove48)]⟩,
     ⟨(blockIndex 19), (blockIndex 69), mark19, mark69, template68, [
       (EN.Certificate.SharedKeys.v03652, maskMove52)]⟩,
     ⟨(blockIndex 19), (blockIndex 70), mark19, mark70, template68, [
       (EN.Certificate.SharedKeys.v03663, maskMove54)]⟩,
     ⟨(blockIndex 19), (blockIndex 71), mark19, mark71, template68, [
       (EN.Certificate.SharedKeys.v03684, maskMove52)]⟩,
     ⟨(blockIndex 19), (blockIndex 72), mark19, mark72, template68, [
       (EN.Certificate.SharedKeys.v03684, maskMove53)]⟩,
     ⟨(blockIndex 19), (blockIndex 73), mark19, mark73, template68, [
       (EN.Certificate.SharedKeys.v03663, maskMove60)]⟩,
     ⟨(blockIndex 19), (blockIndex 74), mark19, mark74, template68, [
       (EN.Certificate.SharedKeys.v03684, maskMove56)]⟩,
     ⟨(blockIndex 19), (blockIndex 75), mark19, mark75, template68, [
       (EN.Certificate.SharedKeys.v03684, maskMove57)]⟩,
     ⟨(blockIndex 19), (blockIndex 76), mark19, mark76, template68, [
       (EN.Certificate.SharedKeys.v03701, maskMove52)]⟩,
     ⟨(blockIndex 19), (blockIndex 77), mark19, mark77, template68, [
       (EN.Certificate.SharedKeys.v03701, maskMove53)]⟩,
     ⟨(blockIndex 19), (blockIndex 116), mark19, mark116, template69, [
       (EN.Certificate.SharedKeys.v03514, maskMove86)]⟩,
     ⟨(blockIndex 19), (blockIndex 117), mark19, mark117, template69, [
       (EN.Certificate.SharedKeys.v03451, maskMove86)]⟩,
     ⟨(blockIndex 19), (blockIndex 119), mark19, mark119, template69, [
       (EN.Certificate.SharedKeys.v03451, maskMove87)]⟩,
     ⟨(blockIndex 19), (blockIndex 121), mark19, mark121, template69, [
       (EN.Certificate.SharedKeys.v03329, maskMove86)]⟩,
     ⟨(blockIndex 19), (blockIndex 122), mark19, mark122, template69, [
       (EN.Certificate.SharedKeys.v03498, maskMove86)]⟩,
     ⟨(blockIndex 19), (blockIndex 124), mark19, mark124, template70, [
       (EN.Certificate.SharedKeys.v03715, maskMove88)]⟩,
     ⟨(blockIndex 19), (blockIndex 125), mark19, mark125, template70, [
       (EN.Certificate.SharedKeys.v03682, maskMove88)]⟩,
     ⟨(blockIndex 19), (blockIndex 127), mark19, mark127, template70, [
       (EN.Certificate.SharedKeys.v03727, maskMove89)]⟩,
     ⟨(blockIndex 19), (blockIndex 128), mark19, mark128, template70, [
       (EN.Certificate.SharedKeys.v03742, maskMove90)]⟩,
     ⟨(blockIndex 19), (blockIndex 130), mark19, mark130, template70, [
       (EN.Certificate.SharedKeys.v03694, maskMove94)]⟩,
     ⟨(blockIndex 19), (blockIndex 131), mark19, mark131, template70, [
       (EN.Certificate.SharedKeys.v03754, maskMove92)]⟩,
     ⟨(blockIndex 19), (blockIndex 133), mark19, mark133, template71, [
       (EN.Certificate.SharedKeys.v03715, maskMove97)]⟩,
     ⟨(blockIndex 19), (blockIndex 134), mark19, mark134, template71, [
       (EN.Certificate.SharedKeys.v03742, maskMove98)]⟩,
     ⟨(blockIndex 19), (blockIndex 136), mark19, mark136, template71, [
       (EN.Certificate.SharedKeys.v03682, maskMove97)]⟩,
     ⟨(blockIndex 19), (blockIndex 138), mark19, mark138, template71, [
       (EN.Certificate.SharedKeys.v03727, maskMove102)]⟩,
     ⟨(blockIndex 19), (blockIndex 139), mark19, mark139, template71, [
       (EN.Certificate.SharedKeys.v03694, maskMove101)]⟩,
     ⟨(blockIndex 19), (blockIndex 140), mark19, mark140, template71, [
       (EN.Certificate.SharedKeys.v03754, maskMove103)]⟩] (by checked_rfl)

end Representatives0608

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives0640


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 142), mark19, mark142, template72, [
      (EN.Certificate.SharedKeys.v03766, maskMove106)]⟩,
     ⟨(blockIndex 19), (blockIndex 143), mark19, mark143, template72, [
       (EN.Certificate.SharedKeys.v03777, maskMove108)]⟩,
     ⟨(blockIndex 19), (blockIndex 145), mark19, mark145, template72, [
       (EN.Certificate.SharedKeys.v03777, maskMove109)]⟩,
     ⟨(blockIndex 19), (blockIndex 146), mark19, mark146, template72, [
       (EN.Certificate.SharedKeys.v03777, maskMove119)]⟩,
     ⟨(blockIndex 19), (blockIndex 148), mark19, mark148, template72, [
       (EN.Certificate.SharedKeys.v03777, maskMove120)]⟩,
     ⟨(blockIndex 19), (blockIndex 149), mark19, mark149, template72, [
       (EN.Certificate.SharedKeys.v03785, maskMove121)]⟩,
     ⟨(blockIndex 19), (blockIndex 150), mark19, mark150, template72, [
       (EN.Certificate.SharedKeys.v03785, maskMove122)]⟩,
     ⟨(blockIndex 19), (blockIndex 152), mark19, mark152, template73, [
       (EN.Certificate.SharedKeys.v00690, maskMove0)]⟩,
     ⟨(blockIndex 19), (blockIndex 153), mark19, mark153, template73, [
       (EN.Certificate.SharedKeys.v00709, maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 155), mark19, mark155, template73, [
       (EN.Certificate.SharedKeys.v00709, maskMove10)]⟩,
     ⟨(blockIndex 19), (blockIndex 157), mark19, mark157, template73, [
       (EN.Certificate.SharedKeys.v00721, maskMove14)]⟩,
     ⟨(blockIndex 20), (blockIndex 20), mark20, mark20, template74, [
       (EN.Certificate.SharedKeys.v04645, maskMove147), (EN.Certificate.SharedKeys.v12474,
       maskMove358)]⟩,
     ⟨(blockIndex 20), (blockIndex 21), mark20, mark21, template75, [
       (EN.Certificate.SharedKeys.v02343, maskMove28)]⟩,
     ⟨(blockIndex 20), (blockIndex 22), mark20, mark22, template74, [
       (EN.Certificate.SharedKeys.v04662, maskMove147), (EN.Certificate.SharedKeys.v12490,
       maskMove358)]⟩,
     ⟨(blockIndex 20), (blockIndex 25), mark20, mark25, template75, [
       (EN.Certificate.SharedKeys.v02306, maskMove30)]⟩,
     ⟨(blockIndex 20), (blockIndex 26), mark20, mark26, template74, [
       (EN.Certificate.SharedKeys.v04650, maskMove149), (EN.Certificate.SharedKeys.v12479,
       maskMove360)]⟩,
     ⟨(blockIndex 20), (blockIndex 29), mark20, mark29, template74, [
       (EN.Certificate.SharedKeys.v04656, maskMove148), (EN.Certificate.SharedKeys.v12453,
       maskMove359)]⟩,
     ⟨(blockIndex 20), (blockIndex 30), mark20, mark30, template75, [
       (EN.Certificate.SharedKeys.v02359, maskMove28)]⟩,
     ⟨(blockIndex 20), (blockIndex 31), mark20, mark31, template74, [
       (EN.Certificate.SharedKeys.v04667, maskMove147), (EN.Certificate.SharedKeys.v12495,
       maskMove358)]⟩,
     ⟨(blockIndex 20), (blockIndex 32), mark20, mark32, template76, [
       (EN.Certificate.SharedKeys.v06815, maskMove154), (EN.Certificate.SharedKeys.v13192,
       maskMove365)]⟩,
     ⟨(blockIndex 20), (blockIndex 33), mark20, mark33, template76, [
       (EN.Certificate.SharedKeys.v06841, maskMove154), (EN.Certificate.SharedKeys.v13224,
       maskMove365)]⟩,
     ⟨(blockIndex 20), (blockIndex 35), mark20, mark35, template76, [
       (EN.Certificate.SharedKeys.v06847, maskMove154), (EN.Certificate.SharedKeys.v13211,
       maskMove365)]⟩,
     ⟨(blockIndex 20), (blockIndex 36), mark20, mark36, template76, [
       (EN.Certificate.SharedKeys.v06822, maskMove154), (EN.Certificate.SharedKeys.v13199,
       maskMove365)]⟩,
     ⟨(blockIndex 20), (blockIndex 38), mark20, mark38, template76, [
       (EN.Certificate.SharedKeys.v06828, maskMove154), (EN.Certificate.SharedKeys.v13148,
       maskMove365)]⟩,
     ⟨(blockIndex 20), (blockIndex 39), mark20, mark39, template76, [
       (EN.Certificate.SharedKeys.v06853, maskMove154), (EN.Certificate.SharedKeys.v13230,
       maskMove365)]⟩,
     ⟨(blockIndex 20), (blockIndex 40), mark20, mark40, template77, [
       (EN.Certificate.SharedKeys.v02285, maskMove29)]⟩,
     ⟨(blockIndex 20), (blockIndex 41), mark20, mark41, template78, [
       (EN.Certificate.SharedKeys.v05909, maskMove165), (EN.Certificate.SharedKeys.v13058,
       maskMove380)]⟩,
     ⟨(blockIndex 20), (blockIndex 43), mark20, mark43, template78, [
       (EN.Certificate.SharedKeys.v05928, maskMove165), (EN.Certificate.SharedKeys.v13092,
       maskMove381)]⟩,
     ⟨(blockIndex 20), (blockIndex 44), mark20, mark44, template77, [
       (EN.Certificate.SharedKeys.v02336, maskMove29)]⟩,
     ⟨(blockIndex 20), (blockIndex 45), mark20, mark45, template78, [
       (EN.Certificate.SharedKeys.v05945, maskMove165), (EN.Certificate.SharedKeys.v13101,
       maskMove380)]⟩,
     ⟨(blockIndex 20), (blockIndex 46), mark20, mark46, template77, [
       (EN.Certificate.SharedKeys.v02302, maskMove28)]⟩,
     ⟨(blockIndex 20), (blockIndex 47), mark20, mark47, template78, [
       (EN.Certificate.SharedKeys.v05892, maskMove165), (EN.Certificate.SharedKeys.v13037,
       maskMove380)]⟩] (by checked_rfl)

end Representatives0640

namespace Representatives0672


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 48), mark20, mark48, template77, [
      (EN.Certificate.SharedKeys.v02300, maskMove31)]⟩,
     ⟨(blockIndex 20), (blockIndex 49), mark20, mark49, template78, [
       (EN.Certificate.SharedKeys.v05915, maskMove167), (EN.Certificate.SharedKeys.v13064,
       maskMove382)]⟩,
     ⟨(blockIndex 20), (blockIndex 50), mark20, mark50, template77, [
       (EN.Certificate.SharedKeys.v02354, maskMove29)]⟩,
     ⟨(blockIndex 20), (blockIndex 51), mark20, mark51, template78, [
       (EN.Certificate.SharedKeys.v05932, maskMove168), (EN.Certificate.SharedKeys.v13096,
       maskMove383)]⟩,
     ⟨(blockIndex 20), (blockIndex 52), mark20, mark52, template78, [
       (EN.Certificate.SharedKeys.v05938, maskMove165), (EN.Certificate.SharedKeys.v13078,
       maskMove380)]⟩,
     ⟨(blockIndex 20), (blockIndex 53), mark20, mark53, template79, [
       (EN.Certificate.SharedKeys.v08913, maskMove169), (EN.Certificate.SharedKeys.v13830,
       maskMove384)]⟩,
     ⟨(blockIndex 20), (blockIndex 54), mark20, mark54, template79, [
       (EN.Certificate.SharedKeys.v08940, maskMove169), (EN.Certificate.SharedKeys.v13878,
       maskMove384)]⟩,
     ⟨(blockIndex 20), (blockIndex 55), mark20, mark55, template79, [
       (EN.Certificate.SharedKeys.v08947, maskMove169), (EN.Certificate.SharedKeys.v13885,
       maskMove384)]⟩,
     ⟨(blockIndex 20), (blockIndex 56), mark20, mark56, template79, [
       (EN.Certificate.SharedKeys.v08954, maskMove169), (EN.Certificate.SharedKeys.v13857,
       maskMove384)]⟩,
     ⟨(blockIndex 20), (blockIndex 57), mark20, mark57, template79, [
       (EN.Certificate.SharedKeys.v08919, maskMove170), (EN.Certificate.SharedKeys.v13836,
       maskMove385)]⟩,
     ⟨(blockIndex 20), (blockIndex 58), mark20, mark58, template79, [
       (EN.Certificate.SharedKeys.v08926, maskMove169), (EN.Certificate.SharedKeys.v13843,
       maskMove384)]⟩,
     ⟨(blockIndex 20), (blockIndex 59), mark20, mark59, template79, [
       (EN.Certificate.SharedKeys.v08961, maskMove169), (EN.Certificate.SharedKeys.v13892,
       maskMove384)]⟩,
     ⟨(blockIndex 20), (blockIndex 60), mark20, mark60, template79, [
       (EN.Certificate.SharedKeys.v08968, maskMove169), (EN.Certificate.SharedKeys.v13864,
       maskMove384)]⟩,
     ⟨(blockIndex 20), (blockIndex 61), mark20, mark61, template80, [
       (EN.Certificate.SharedKeys.v06859, maskMove176), (EN.Certificate.SharedKeys.v13236,
       maskMove390)]⟩,
     ⟨(blockIndex 20), (blockIndex 62), mark20, mark62, template80, [
       (EN.Certificate.SharedKeys.v06886, maskMove176), (EN.Certificate.SharedKeys.v13270,
       maskMove390)]⟩,
     ⟨(blockIndex 20), (blockIndex 63), mark20, mark63, template80, [
       (EN.Certificate.SharedKeys.v06907, maskMove176), (EN.Certificate.SharedKeys.v13284,
       maskMove390)]⟩,
     ⟨(blockIndex 20), (blockIndex 64), mark20, mark64, template80, [
       (EN.Certificate.SharedKeys.v06821, maskMove176), (EN.Certificate.SharedKeys.v13198,
       maskMove390)]⟩,
     ⟨(blockIndex 20), (blockIndex 65), mark20, mark65, template80, [
       (EN.Certificate.SharedKeys.v06865, maskMove177), (EN.Certificate.SharedKeys.v13242,
       maskMove391)]⟩,
     ⟨(blockIndex 20), (blockIndex 66), mark20, mark66, template80, [
       (EN.Certificate.SharedKeys.v06872, maskMove176), (EN.Certificate.SharedKeys.v13154,
       maskMove390)]⟩,
     ⟨(blockIndex 20), (blockIndex 67), mark20, mark67, template80, [
       (EN.Certificate.SharedKeys.v06893, maskMove176), (EN.Certificate.SharedKeys.v13277,
       maskMove390)]⟩,
     ⟨(blockIndex 20), (blockIndex 68), mark20, mark68, template80, [
       (EN.Certificate.SharedKeys.v06900, maskMove176), (EN.Certificate.SharedKeys.v13256,
       maskMove390)]⟩,
     ⟨(blockIndex 20), (blockIndex 69), mark20, mark69, template81, [
       (EN.Certificate.SharedKeys.v09362, maskMove180), (EN.Certificate.SharedKeys.v14106,
       maskMove394)]⟩,
     ⟨(blockIndex 20), (blockIndex 70), mark20, mark70, template81, [
       (EN.Certificate.SharedKeys.v09386, maskMove180), (EN.Certificate.SharedKeys.v14154,
       maskMove394)]⟩,
     ⟨(blockIndex 20), (blockIndex 71), mark20, mark71, template81, [
       (EN.Certificate.SharedKeys.v09393, maskMove180), (EN.Certificate.SharedKeys.v14161,
       maskMove394)]⟩,
     ⟨(blockIndex 20), (blockIndex 72), mark20, mark72, template81, [
       (EN.Certificate.SharedKeys.v09393, maskMove181), (EN.Certificate.SharedKeys.v14133,
       maskMove394)]⟩,
     ⟨(blockIndex 20), (blockIndex 73), mark20, mark73, template81, [
       (EN.Certificate.SharedKeys.v09367, maskMove182), (EN.Certificate.SharedKeys.v14112,
       maskMove395)]⟩,
     ⟨(blockIndex 20), (blockIndex 74), mark20, mark74, template81, [
       (EN.Certificate.SharedKeys.v09374, maskMove180), (EN.Certificate.SharedKeys.v14119,
       maskMove394)]⟩,
     ⟨(blockIndex 20), (blockIndex 75), mark20, mark75, template81, [
       (EN.Certificate.SharedKeys.v09374, maskMove181), (EN.Certificate.SharedKeys.v14061,
       maskMove394)]⟩,
     ⟨(blockIndex 20), (blockIndex 76), mark20, mark76, template81, [
       (EN.Certificate.SharedKeys.v09400, maskMove180), (EN.Certificate.SharedKeys.v14168,
       maskMove394)]⟩,
     ⟨(blockIndex 20), (blockIndex 77), mark20, mark77, template81, [
       (EN.Certificate.SharedKeys.v09400, maskMove181), (EN.Certificate.SharedKeys.v14140,
       maskMove394)]⟩,
     ⟨(blockIndex 20), (blockIndex 116), mark20, mark116, template82, [
       (EN.Certificate.SharedKeys.v08973, maskMove247), (EN.Certificate.SharedKeys.v13897,
       maskMove464)]⟩,
     ⟨(blockIndex 20), (blockIndex 117), mark20, mark117, template82, [
       (EN.Certificate.SharedKeys.v08991, maskMove247), (EN.Certificate.SharedKeys.v13928,
       maskMove464)]⟩] (by checked_rfl)

end Representatives0672

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives0704


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 119), mark20, mark119, template82, [
      (EN.Certificate.SharedKeys.v08924, maskMove247), (EN.Certificate.SharedKeys.v13841,
      maskMove464)]⟩,
     ⟨(blockIndex 20), (blockIndex 121), mark20, mark121, template82, [
       (EN.Certificate.SharedKeys.v08985, maskMove247), (EN.Certificate.SharedKeys.v13922,
       maskMove464)]⟩,
     ⟨(blockIndex 20), (blockIndex 122), mark20, mark122, template82, [
       (EN.Certificate.SharedKeys.v08998, maskMove247), (EN.Certificate.SharedKeys.v13909,
       maskMove464)]⟩,
     ⟨(blockIndex 20), (blockIndex 124), mark20, mark124, template83, [
       (EN.Certificate.SharedKeys.v12141, maskMove254), (EN.Certificate.SharedKeys.v14330,
       maskMove471)]⟩,
     ⟨(blockIndex 20), (blockIndex 125), mark20, mark125, template83, [
       (EN.Certificate.SharedKeys.v12160, maskMove254), (EN.Certificate.SharedKeys.v14365,
       maskMove471)]⟩,
     ⟨(blockIndex 20), (blockIndex 127), mark20, mark127, template83, [
       (EN.Certificate.SharedKeys.v12166, maskMove254), (EN.Certificate.SharedKeys.v14348,
       maskMove471)]⟩,
     ⟨(blockIndex 20), (blockIndex 128), mark20, mark128, template83, [
       (EN.Certificate.SharedKeys.v12147, maskMove255), (EN.Certificate.SharedKeys.v14336,
       maskMove473)]⟩,
     ⟨(blockIndex 20), (blockIndex 130), mark20, mark130, template83, [
       (EN.Certificate.SharedKeys.v12172, maskMove254), (EN.Certificate.SharedKeys.v14371,
       maskMove471)]⟩,
     ⟨(blockIndex 20), (blockIndex 131), mark20, mark131, template83, [
       (EN.Certificate.SharedKeys.v12179, maskMove254), (EN.Certificate.SharedKeys.v14353,
       maskMove474)]⟩,
     ⟨(blockIndex 20), (blockIndex 133), mark20, mark133, template84, [
       (EN.Certificate.SharedKeys.v09405, maskMove267), (EN.Certificate.SharedKeys.v14173,
       maskMove492)]⟩,
     ⟨(blockIndex 20), (blockIndex 134), mark20, mark134, template84, [
       (EN.Certificate.SharedKeys.v09428, maskMove267), (EN.Certificate.SharedKeys.v14204,
       maskMove492)]⟩,
     ⟨(blockIndex 20), (blockIndex 136), mark20, mark136, template84, [
       (EN.Certificate.SharedKeys.v09372, maskMove267), (EN.Certificate.SharedKeys.v14117,
       maskMove492)]⟩,
     ⟨(blockIndex 20), (blockIndex 138), mark20, mark138, template84, [
       (EN.Certificate.SharedKeys.v09410, maskMove269), (EN.Certificate.SharedKeys.v14066,
       maskMove492)]⟩,
     ⟨(blockIndex 20), (blockIndex 139), mark20, mark139, template84, [
       (EN.Certificate.SharedKeys.v09422, maskMove267), (EN.Certificate.SharedKeys.v14198,
       maskMove492)]⟩,
     ⟨(blockIndex 20), (blockIndex 140), mark20, mark140, template84, [
       (EN.Certificate.SharedKeys.v09435, maskMove267), (EN.Certificate.SharedKeys.v14185,
       maskMove492)]⟩,
     ⟨(blockIndex 20), (blockIndex 142), mark20, mark142, template85, [
       (EN.Certificate.SharedKeys.v12238, maskMove273), (EN.Certificate.SharedKeys.v14422,
       maskMove498)]⟩,
     ⟨(blockIndex 20), (blockIndex 143), mark20, mark143, template85, [
       (EN.Certificate.SharedKeys.v12254, maskMove273), (EN.Certificate.SharedKeys.v14457,
       maskMove498)]⟩,
     ⟨(blockIndex 20), (blockIndex 145), mark20, mark145, template85, [
       (EN.Certificate.SharedKeys.v12254, maskMove275), (EN.Certificate.SharedKeys.v14440,
       maskMove498)]⟩,
     ⟨(blockIndex 20), (blockIndex 146), mark20, mark146, template85, [
       (EN.Certificate.SharedKeys.v12243, maskMove276), (EN.Certificate.SharedKeys.v14428,
       maskMove500)]⟩,
     ⟨(blockIndex 20), (blockIndex 148), mark20, mark148, template85, [
       (EN.Certificate.SharedKeys.v12243, maskMove277), (EN.Certificate.SharedKeys.v14406,
       maskMove498)]⟩,
     ⟨(blockIndex 20), (blockIndex 149), mark20, mark149, template85, [
       (EN.Certificate.SharedKeys.v12260, maskMove273), (EN.Certificate.SharedKeys.v14463,
       maskMove498)]⟩,
     ⟨(blockIndex 20), (blockIndex 150), mark20, mark150, template85, [
       (EN.Certificate.SharedKeys.v12260, maskMove274), (EN.Certificate.SharedKeys.v14445,
       maskMove501)]⟩,
     ⟨(blockIndex 20), (blockIndex 152), mark20, mark152, template86, [
       (EN.Certificate.SharedKeys.v02283, maskMove28)]⟩,
     ⟨(blockIndex 20), (blockIndex 153), mark20, mark153, template86, [
       (EN.Certificate.SharedKeys.v02334, maskMove28)]⟩,
     ⟨(blockIndex 20), (blockIndex 155), mark20, mark155, template86, [
       (EN.Certificate.SharedKeys.v02298, maskMove30)]⟩,
     ⟨(blockIndex 20), (blockIndex 157), mark20, mark157, template86, [
       (EN.Certificate.SharedKeys.v02352, maskMove28)]⟩,
     ⟨(blockIndex 21), (blockIndex 21), mark21, mark21, template61, [
       (EN.Certificate.SharedKeys.v00685, maskMove8)]⟩,
     ⟨(blockIndex 21), (blockIndex 22), mark21, mark22, template62, [
       (EN.Certificate.SharedKeys.v02402, maskMove30)]⟩,
     ⟨(blockIndex 21), (blockIndex 23), mark21, mark23, template61, [
       (EN.Certificate.SharedKeys.v00708, maskMove4)]⟩,
     ⟨(blockIndex 21), (blockIndex 24), mark21, mark24, template62, [
       (EN.Certificate.SharedKeys.v02418, maskMove28)]⟩,
     ⟨(blockIndex 21), (blockIndex 25), mark21, mark25, template61, [
       (EN.Certificate.SharedKeys.v00705, maskMove7)]⟩,
     ⟨(blockIndex 21), (blockIndex 26), mark21, mark26, template62, [
       (EN.Certificate.SharedKeys.v02342, maskMove30)]⟩] (by checked_rfl)

end Representatives0704

namespace Representatives0736


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 27), mark21, mark27, template61, [
      (EN.Certificate.SharedKeys.v00724, maskMove8)]⟩,
     ⟨(blockIndex 21), (blockIndex 28), mark21, mark28, template62, [
       (EN.Certificate.SharedKeys.v02358, maskMove33)]⟩,
     ⟨(blockIndex 21), (blockIndex 29), mark21, mark29, template62, [
       (EN.Certificate.SharedKeys.v02386, maskMove30)]⟩,
     ⟨(blockIndex 21), (blockIndex 30), mark21, mark30, template61, [
       (EN.Certificate.SharedKeys.v00699, maskMove14)]⟩,
     ⟨(blockIndex 21), (blockIndex 31), mark21, mark31, template62, [
       (EN.Certificate.SharedKeys.v02417, maskMove32)]⟩,
     ⟨(blockIndex 21), (blockIndex 32), mark21, mark32, template63, [
       (EN.Certificate.SharedKeys.v03305, maskMove34)]⟩,
     ⟨(blockIndex 21), (blockIndex 33), mark21, mark33, template63, [
       (EN.Certificate.SharedKeys.v03354, maskMove34)]⟩,
     ⟨(blockIndex 21), (blockIndex 34), mark21, mark34, template63, [
       (EN.Certificate.SharedKeys.v03370, maskMove34)]⟩,
     ⟨(blockIndex 21), (blockIndex 35), mark21, mark35, template63, [
       (EN.Certificate.SharedKeys.v03391, maskMove34)]⟩,
     ⟨(blockIndex 21), (blockIndex 36), mark21, mark36, template63, [
       (EN.Certificate.SharedKeys.v03408, maskMove34)]⟩,
     ⟨(blockIndex 21), (blockIndex 37), mark21, mark37, template63, [
       (EN.Certificate.SharedKeys.v03421, maskMove34)]⟩,
     ⟨(blockIndex 21), (blockIndex 38), mark21, mark38, template63, [
       (EN.Certificate.SharedKeys.v03441, maskMove34)]⟩,
     ⟨(blockIndex 21), (blockIndex 39), mark21, mark39, template63, [
       (EN.Certificate.SharedKeys.v03462, maskMove34)]⟩,
     ⟨(blockIndex 21), (blockIndex 40), mark21, mark40, template64, [
       (EN.Certificate.SharedKeys.v00712, maskMove0)]⟩,
     ⟨(blockIndex 21), (blockIndex 41), mark21, mark41, template65, [
       (EN.Certificate.SharedKeys.v02337, maskMove38)]⟩,
     ⟨(blockIndex 21), (blockIndex 44), mark21, mark44, template64, [
       (EN.Certificate.SharedKeys.v00710, maskMove4)]⟩,
     ⟨(blockIndex 21), (blockIndex 45), mark21, mark45, template65, [
       (EN.Certificate.SharedKeys.v02336, maskMove39)]⟩,
     ⟨(blockIndex 21), (blockIndex 46), mark21, mark46, template64, [
       (EN.Certificate.SharedKeys.v00712, maskMove7)]⟩,
     ⟨(blockIndex 21), (blockIndex 47), mark21, mark47, template65, [
       (EN.Certificate.SharedKeys.v02302, maskMove38)]⟩,
     ⟨(blockIndex 21), (blockIndex 48), mark21, mark48, template64, [
       (EN.Certificate.SharedKeys.v00725, maskMove13)]⟩,
     ⟨(blockIndex 21), (blockIndex 49), mark21, mark49, template65, [
       (EN.Certificate.SharedKeys.v02354, maskMove39)]⟩,
     ⟨(blockIndex 21), (blockIndex 50), mark21, mark50, template64, [
       (EN.Certificate.SharedKeys.v00710, maskMove14)]⟩,
     ⟨(blockIndex 21), (blockIndex 51), mark21, mark51, template65, [
       (EN.Certificate.SharedKeys.v02300, maskMove41)]⟩,
     ⟨(blockIndex 21), (blockIndex 52), mark21, mark52, template65, [
       (EN.Certificate.SharedKeys.v02317, maskMove39)]⟩,
     ⟨(blockIndex 21), (blockIndex 53), mark21, mark53, template66, [
       (EN.Certificate.SharedKeys.v03304, maskMove44)]⟩,
     ⟨(blockIndex 21), (blockIndex 54), mark21, mark54, template66, [
       (EN.Certificate.SharedKeys.v03283, maskMove47)]⟩,
     ⟨(blockIndex 21), (blockIndex 55), mark21, mark55, template66, [
       (EN.Certificate.SharedKeys.v03303, maskMove45)]⟩,
     ⟨(blockIndex 21), (blockIndex 56), mark21, mark56, template66, [
       (EN.Certificate.SharedKeys.v03320, maskMove45)]⟩,
     ⟨(blockIndex 21), (blockIndex 57), mark21, mark57, template66, [
       (EN.Certificate.SharedKeys.v03299, maskMove46)]⟩,
     ⟨(blockIndex 21), (blockIndex 58), mark21, mark58, template66, [
       (EN.Certificate.SharedKeys.v03332, maskMove47)]⟩,
     ⟨(blockIndex 21), (blockIndex 59), mark21, mark59, template66, [
       (EN.Certificate.SharedKeys.v03298, maskMove47)]⟩,
     ⟨(blockIndex 21), (blockIndex 60), mark21, mark60, template66, [
       (EN.Certificate.SharedKeys.v03316, maskMove47)]⟩] (by checked_rfl)

end Representatives0736

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives0768


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 61), mark21, mark61, template67, [
      (EN.Certificate.SharedKeys.v03406, maskMove49)]⟩,
     ⟨(blockIndex 21), (blockIndex 62), mark21, mark62, template67, [
       (EN.Certificate.SharedKeys.v03348, maskMove49)]⟩,
     ⟨(blockIndex 21), (blockIndex 63), mark21, mark63, template67, [
       (EN.Certificate.SharedKeys.v03456, maskMove49)]⟩,
     ⟨(blockIndex 21), (blockIndex 64), mark21, mark64, template67, [
       (EN.Certificate.SharedKeys.v03299, maskMove49)]⟩,
     ⟨(blockIndex 21), (blockIndex 65), mark21, mark65, template67, [
       (EN.Certificate.SharedKeys.v03419, maskMove49)]⟩,
     ⟨(blockIndex 21), (blockIndex 66), mark21, mark66, template67, [
       (EN.Certificate.SharedKeys.v03435, maskMove49)]⟩,
     ⟨(blockIndex 21), (blockIndex 67), mark21, mark67, template67, [
       (EN.Certificate.SharedKeys.v03365, maskMove51)]⟩,
     ⟨(blockIndex 21), (blockIndex 68), mark21, mark68, template67, [
       (EN.Certificate.SharedKeys.v03385, maskMove49)]⟩,
     ⟨(blockIndex 21), (blockIndex 69), mark21, mark69, template68, [
       (EN.Certificate.SharedKeys.v03663, maskMove54)]⟩,
     ⟨(blockIndex 21), (blockIndex 70), mark21, mark70, template68, [
       (EN.Certificate.SharedKeys.v03650, maskMove58)]⟩,
     ⟨(blockIndex 21), (blockIndex 71), mark21, mark71, template68, [
       (EN.Certificate.SharedKeys.v03683, maskMove54)]⟩,
     ⟨(blockIndex 21), (blockIndex 72), mark21, mark72, template68, [
       (EN.Certificate.SharedKeys.v03683, maskMove55)]⟩,
     ⟨(blockIndex 21), (blockIndex 73), mark21, mark73, template68, [
       (EN.Certificate.SharedKeys.v03660, maskMove58)]⟩,
     ⟨(blockIndex 21), (blockIndex 74), mark21, mark74, template68, [
       (EN.Certificate.SharedKeys.v03699, maskMove58)]⟩,
     ⟨(blockIndex 21), (blockIndex 75), mark21, mark75, template68, [
       (EN.Certificate.SharedKeys.v03699, maskMove59)]⟩,
     ⟨(blockIndex 21), (blockIndex 76), mark21, mark76, template68, [
       (EN.Certificate.SharedKeys.v03678, maskMove58)]⟩,
     ⟨(blockIndex 21), (blockIndex 77), mark21, mark77, template68, [
       (EN.Certificate.SharedKeys.v03678, maskMove59)]⟩,
     ⟨(blockIndex 21), (blockIndex 79), mark21, mark79, template87, [
       (EN.Certificate.SharedKeys.v02413, maskMove65)]⟩,
     ⟨(blockIndex 21), (blockIndex 80), mark21, mark80, template88, [
       (EN.Certificate.SharedKeys.v00686, maskMove7)]⟩,
     ⟨(blockIndex 21), (blockIndex 81), mark21, mark81, template87, [
       (EN.Certificate.SharedKeys.v02396, maskMove66)]⟩,
     ⟨(blockIndex 21), (blockIndex 84), mark21, mark84, template88, [
       (EN.Certificate.SharedKeys.v00704, maskMove7)]⟩,
     ⟨(blockIndex 21), (blockIndex 85), mark21, mark85, template87, [
       (EN.Certificate.SharedKeys.v02410, maskMove66)]⟩,
     ⟨(blockIndex 21), (blockIndex 86), mark21, mark86, template88, [
       (EN.Certificate.SharedKeys.v00725, maskMove7)]⟩,
     ⟨(blockIndex 21), (blockIndex 87), mark21, mark87, template87, [
       (EN.Certificate.SharedKeys.v02354, maskMove67)]⟩,
     ⟨(blockIndex 21), (blockIndex 88), mark21, mark88, template88, [
       (EN.Certificate.SharedKeys.v00704, maskMove8)]⟩,
     ⟨(blockIndex 21), (blockIndex 89), mark21, mark89, template87, [
       (EN.Certificate.SharedKeys.v02332, maskMove66)]⟩,
     ⟨(blockIndex 21), (blockIndex 90), mark21, mark90, template87, [
       (EN.Certificate.SharedKeys.v02380, maskMove66)]⟩,
     ⟨(blockIndex 21), (blockIndex 91), mark21, mark91, template89, [
       (EN.Certificate.SharedKeys.v03369, maskMove70)]⟩,
     ⟨(blockIndex 21), (blockIndex 92), mark21, mark92, template89, [
       (EN.Certificate.SharedKeys.v03352, maskMove70)]⟩,
     ⟨(blockIndex 21), (blockIndex 93), mark21, mark93, template89, [
       (EN.Certificate.SharedKeys.v03303, maskMove70)]⟩,
     ⟨(blockIndex 21), (blockIndex 94), mark21, mark94, template89, [
       (EN.Certificate.SharedKeys.v03389, maskMove70)]⟩,
     ⟨(blockIndex 21), (blockIndex 95), mark21, mark95, template89, [
       (EN.Certificate.SharedKeys.v03460, maskMove70)]⟩] (by checked_rfl)

end Representatives0768

namespace Representatives0800


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 96), mark21, mark96, template89, [
      (EN.Certificate.SharedKeys.v03419, maskMove71)]⟩,
     ⟨(blockIndex 21), (blockIndex 97), mark21, mark97, template89, [
       (EN.Certificate.SharedKeys.v03405, maskMove72)]⟩,
     ⟨(blockIndex 21), (blockIndex 98), mark21, mark98, template89, [
       (EN.Certificate.SharedKeys.v03439, maskMove70)]⟩,
     ⟨(blockIndex 21), (blockIndex 99), mark21, mark99, template90, [
       (EN.Certificate.SharedKeys.v03461, maskMove73)]⟩,
     ⟨(blockIndex 21), (blockIndex 100), mark21, mark100, template90, [
       (EN.Certificate.SharedKeys.v03517, maskMove76)]⟩,
     ⟨(blockIndex 21), (blockIndex 101), mark21, mark101, template90, [
       (EN.Certificate.SharedKeys.v03456, maskMove74)]⟩,
     ⟨(blockIndex 21), (blockIndex 102), mark21, mark102, template90, [
       (EN.Certificate.SharedKeys.v03460, maskMove75)]⟩,
     ⟨(blockIndex 21), (blockIndex 103), mark21, mark103, template90, [
       (EN.Certificate.SharedKeys.v03332, maskMove76)]⟩,
     ⟨(blockIndex 21), (blockIndex 104), mark21, mark104, template90, [
       (EN.Certificate.SharedKeys.v03505, maskMove75)]⟩,
     ⟨(blockIndex 21), (blockIndex 105), mark21, mark105, template90, [
       (EN.Certificate.SharedKeys.v03455, maskMove76)]⟩,
     ⟨(blockIndex 21), (blockIndex 106), mark21, mark106, template90, [
       (EN.Certificate.SharedKeys.v03501, maskMove76)]⟩,
     ⟨(blockIndex 21), (blockIndex 107), mark21, mark107, template91, [
       (EN.Certificate.SharedKeys.v03684, maskMove77)]⟩,
     ⟨(blockIndex 21), (blockIndex 108), mark21, mark108, template91, [
       (EN.Certificate.SharedKeys.v03716, maskMove79)]⟩,
     ⟨(blockIndex 21), (blockIndex 109), mark21, mark109, template91, [
       (EN.Certificate.SharedKeys.v03683, maskMove79)]⟩,
     ⟨(blockIndex 21), (blockIndex 110), mark21, mark110, template91, [
       (EN.Certificate.SharedKeys.v03728, maskMove79)]⟩,
     ⟨(blockIndex 21), (blockIndex 111), mark21, mark111, template91, [
       (EN.Certificate.SharedKeys.v03745, maskMove77)]⟩,
     ⟨(blockIndex 21), (blockIndex 112), mark21, mark112, template91, [
       (EN.Certificate.SharedKeys.v03699, maskMove84)]⟩,
     ⟨(blockIndex 21), (blockIndex 113), mark21, mark113, template91, [
       (EN.Certificate.SharedKeys.v03758, maskMove77)]⟩,
     ⟨(blockIndex 21), (blockIndex 114), mark21, mark114, template91, [
       (EN.Certificate.SharedKeys.v03743, maskMove81)]⟩,
     ⟨(blockIndex 21), (blockIndex 115), mark21, mark115, template91, [
       (EN.Certificate.SharedKeys.v03756, maskMove82)]⟩,
     ⟨(blockIndex 21), (blockIndex 116), mark21, mark116, template69, [
       (EN.Certificate.SharedKeys.v03451, maskMove86)]⟩,
     ⟨(blockIndex 21), (blockIndex 117), mark21, mark117, template69, [
       (EN.Certificate.SharedKeys.v03343, maskMove86)]⟩,
     ⟨(blockIndex 21), (blockIndex 118), mark21, mark118, template69, [
       (EN.Certificate.SharedKeys.v03401, maskMove86)]⟩,
     ⟨(blockIndex 21), (blockIndex 119), mark21, mark119, template69, [
       (EN.Certificate.SharedKeys.v03362, maskMove86)]⟩,
     ⟨(blockIndex 21), (blockIndex 120), mark21, mark120, template69, [
       (EN.Certificate.SharedKeys.v03415, maskMove86)]⟩,
     ⟨(blockIndex 21), (blockIndex 121), mark21, mark121, template69, [
       (EN.Certificate.SharedKeys.v03294, maskMove86)]⟩,
     ⟨(blockIndex 21), (blockIndex 122), mark21, mark122, template69, [
       (EN.Certificate.SharedKeys.v03380, maskMove86)]⟩,
     ⟨(blockIndex 21), (blockIndex 123), mark21, mark123, template69, [
       (EN.Certificate.SharedKeys.v03430, maskMove86)]⟩,
     ⟨(blockIndex 21), (blockIndex 124), mark21, mark124, template70, [
       (EN.Certificate.SharedKeys.v03682, maskMove88)]⟩,
     ⟨(blockIndex 21), (blockIndex 125), mark21, mark125, template70, [
       (EN.Certificate.SharedKeys.v03649, maskMove92)]⟩,
     ⟨(blockIndex 21), (blockIndex 126), mark21, mark126, template70, [
       (EN.Certificate.SharedKeys.v03662, maskMove89)]⟩,
     ⟨(blockIndex 21), (blockIndex 127), mark21, mark127, template70, [
       (EN.Certificate.SharedKeys.v03681, maskMove89)]⟩] (by checked_rfl)

end Representatives0800

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives0832


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 128), mark21, mark128, template70, [
      (EN.Certificate.SharedKeys.v03677, maskMove90)]⟩,
     ⟨(blockIndex 21), (blockIndex 129), mark21, mark129, template70, [
       (EN.Certificate.SharedKeys.v03698, maskMove90)]⟩,
     ⟨(blockIndex 21), (blockIndex 130), mark21, mark130, template70, [
       (EN.Certificate.SharedKeys.v03658, maskMove95)]⟩,
     ⟨(blockIndex 21), (blockIndex 131), mark21, mark131, template70, [
       (EN.Certificate.SharedKeys.v03676, maskMove92)]⟩,
     ⟨(blockIndex 21), (blockIndex 132), mark21, mark132, template70, [
       (EN.Certificate.SharedKeys.v03697, maskMove92)]⟩,
     ⟨(blockIndex 21), (blockIndex 133), mark21, mark133, template71, [
       (EN.Certificate.SharedKeys.v03742, maskMove98)]⟩,
     ⟨(blockIndex 21), (blockIndex 134), mark21, mark134, template71, [
       (EN.Certificate.SharedKeys.v03710, maskMove100)]⟩,
     ⟨(blockIndex 21), (blockIndex 135), mark21, mark135, template71, [
       (EN.Certificate.SharedKeys.v03738, maskMove101)]⟩,
     ⟨(blockIndex 21), (blockIndex 136), mark21, mark136, template71, [
       (EN.Certificate.SharedKeys.v03677, maskMove98)]⟩,
     ⟨(blockIndex 21), (blockIndex 137), mark21, mark137, template71, [
       (EN.Certificate.SharedKeys.v03698, maskMove99)]⟩,
     ⟨(blockIndex 21), (blockIndex 138), mark21, mark138, template71, [
       (EN.Certificate.SharedKeys.v03755, maskMove98)]⟩,
     ⟨(blockIndex 21), (blockIndex 139), mark21, mark139, template71, [
       (EN.Certificate.SharedKeys.v03673, maskMove100)]⟩,
     ⟨(blockIndex 21), (blockIndex 140), mark21, mark140, template71, [
       (EN.Certificate.SharedKeys.v03723, maskMove104)]⟩,
     ⟨(blockIndex 21), (blockIndex 141), mark21, mark141, template71, [
       (EN.Certificate.SharedKeys.v03751, maskMove105)]⟩,
     ⟨(blockIndex 21), (blockIndex 142), mark21, mark142, template72, [
       (EN.Certificate.SharedKeys.v03777, maskMove108)]⟩,
     ⟨(blockIndex 21), (blockIndex 143), mark21, mark143, template72, [
       (EN.Certificate.SharedKeys.v03764, maskMove118)]⟩,
     ⟨(blockIndex 21), (blockIndex 144), mark21, mark144, template72, [
       (EN.Certificate.SharedKeys.v03776, maskMove110)]⟩,
     ⟨(blockIndex 21), (blockIndex 145), mark21, mark145, template72, [
       (EN.Certificate.SharedKeys.v03776, maskMove111)]⟩,
     ⟨(blockIndex 21), (blockIndex 146), mark21, mark146, template72, [
       (EN.Certificate.SharedKeys.v03774, maskMove113)]⟩,
     ⟨(blockIndex 21), (blockIndex 147), mark21, mark147, template72, [
       (EN.Certificate.SharedKeys.v03786, maskMove114)]⟩,
     ⟨(blockIndex 21), (blockIndex 148), mark21, mark148, template72, [
       (EN.Certificate.SharedKeys.v03786, maskMove115)]⟩,
     ⟨(blockIndex 21), (blockIndex 149), mark21, mark149, template72, [
       (EN.Certificate.SharedKeys.v03772, maskMove123)]⟩,
     ⟨(blockIndex 21), (blockIndex 150), mark21, mark150, template72, [
       (EN.Certificate.SharedKeys.v03772, maskMove124)]⟩,
     ⟨(blockIndex 21), (blockIndex 151), mark21, mark151, template72, [
       (EN.Certificate.SharedKeys.v03783, maskMove132)]⟩,
     ⟨(blockIndex 21), (blockIndex 152), mark21, mark152, template73, [
       (EN.Certificate.SharedKeys.v00709, maskMove2)]⟩,
     ⟨(blockIndex 21), (blockIndex 153), mark21, mark153, template73, [
       (EN.Certificate.SharedKeys.v00684, maskMove8)]⟩,
     ⟨(blockIndex 21), (blockIndex 154), mark21, mark154, template73, [
       (EN.Certificate.SharedKeys.v00707, maskMove4)]⟩,
     ⟨(blockIndex 21), (blockIndex 155), mark21, mark155, template73, [
       (EN.Certificate.SharedKeys.v00703, maskMove7)]⟩,
     ⟨(blockIndex 21), (blockIndex 156), mark21, mark156, template73, [
       (EN.Certificate.SharedKeys.v00723, maskMove8)]⟩,
     ⟨(blockIndex 21), (blockIndex 157), mark21, mark157, template73, [
       (EN.Certificate.SharedKeys.v00698, maskMove14)]⟩,
     ⟨(blockIndex 22), (blockIndex 22), mark22, mark22, template74, [
       (EN.Certificate.SharedKeys.v04687, maskMove149), (EN.Certificate.SharedKeys.v12509,
       maskMove360)]⟩,
     ⟨(blockIndex 22), (blockIndex 24), mark22, mark24, template74, [
       (EN.Certificate.SharedKeys.v04692, maskMove147), (EN.Certificate.SharedKeys.v12514,
       maskMove358)]⟩] (by checked_rfl)

end Representatives0832

namespace Representatives0864


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 25), mark22, mark25, template75, [
      (EN.Certificate.SharedKeys.v02342, maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 26), mark22, mark26, template74, [
       (EN.Certificate.SharedKeys.v04661, maskMove149), (EN.Certificate.SharedKeys.v12489,
       maskMove360)]⟩,
     ⟨(blockIndex 22), (blockIndex 27), mark22, mark27, template75, [
       (EN.Certificate.SharedKeys.v02358, maskMove33)]⟩,
     ⟨(blockIndex 22), (blockIndex 28), mark22, mark28, template74, [
       (EN.Certificate.SharedKeys.v04666, maskMove153), (EN.Certificate.SharedKeys.v12494,
       maskMove364)]⟩,
     ⟨(blockIndex 22), (blockIndex 29), mark22, mark29, template74, [
       (EN.Certificate.SharedKeys.v04682, maskMove150), (EN.Certificate.SharedKeys.v12468,
       maskMove361)]⟩,
     ⟨(blockIndex 22), (blockIndex 30), mark22, mark30, template75, [
       (EN.Certificate.SharedKeys.v02417, maskMove32)]⟩,
     ⟨(blockIndex 22), (blockIndex 31), mark22, mark31, template74, [
       (EN.Certificate.SharedKeys.v04691, maskMove151), (EN.Certificate.SharedKeys.v12513,
       maskMove362)]⟩,
     ⟨(blockIndex 22), (blockIndex 32), mark22, mark32, template76, [
       (EN.Certificate.SharedKeys.v06841, maskMove154), (EN.Certificate.SharedKeys.v13224,
       maskMove365)]⟩,
     ⟨(blockIndex 22), (blockIndex 33), mark22, mark33, template76, [
       (EN.Certificate.SharedKeys.v06971, maskMove154), (EN.Certificate.SharedKeys.v13367,
       maskMove365)]⟩,
     ⟨(blockIndex 22), (blockIndex 34), mark22, mark34, template76, [
       (EN.Certificate.SharedKeys.v06977, maskMove154), (EN.Certificate.SharedKeys.v13373,
       maskMove365)]⟩,
     ⟨(blockIndex 22), (blockIndex 35), mark22, mark35, template76, [
       (EN.Certificate.SharedKeys.v06984, maskMove154), (EN.Certificate.SharedKeys.v13335,
       maskMove365)]⟩,
     ⟨(blockIndex 22), (blockIndex 36), mark22, mark36, template76, [
       (EN.Certificate.SharedKeys.v06887, maskMove154), (EN.Certificate.SharedKeys.v13271,
       maskMove365)]⟩,
     ⟨(blockIndex 22), (blockIndex 37), mark22, mark37, template76, [
       (EN.Certificate.SharedKeys.v06894, maskMove155), (EN.Certificate.SharedKeys.v13278,
       maskMove366)]⟩,
     ⟨(blockIndex 22), (blockIndex 38), mark22, mark38, template76, [
       (EN.Certificate.SharedKeys.v06927, maskMove154), (EN.Certificate.SharedKeys.v13180,
       maskMove365)]⟩,
     ⟨(blockIndex 22), (blockIndex 39), mark22, mark39, template76, [
       (EN.Certificate.SharedKeys.v06991, maskMove154), (EN.Certificate.SharedKeys.v13380,
       maskMove365)]⟩,
     ⟨(blockIndex 22), (blockIndex 41), mark22, mark41, template78, [
       (EN.Certificate.SharedKeys.v05928, maskMove165), (EN.Certificate.SharedKeys.v13092,
       maskMove381)]⟩,
     ⟨(blockIndex 22), (blockIndex 45), mark22, mark45, template78, [
       (EN.Certificate.SharedKeys.v05945, maskMove166), (EN.Certificate.SharedKeys.v13101,
       maskMove381)]⟩,
     ⟨(blockIndex 22), (blockIndex 46), mark22, mark46, template77, [
       (EN.Certificate.SharedKeys.v02337, maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 47), mark22, mark47, template78, [
       (EN.Certificate.SharedKeys.v05892, maskMove166), (EN.Certificate.SharedKeys.v13037,
       maskMove381)]⟩,
     ⟨(blockIndex 22), (blockIndex 48), mark22, mark48, template77, [
       (EN.Certificate.SharedKeys.v02351, maskMove31)]⟩,
     ⟨(blockIndex 22), (blockIndex 49), mark22, mark49, template78, [
       (EN.Certificate.SharedKeys.v05932, maskMove167), (EN.Certificate.SharedKeys.v13096,
       maskMove382)]⟩,
     ⟨(blockIndex 22), (blockIndex 50), mark22, mark50, template77, [
       (EN.Certificate.SharedKeys.v02413, maskMove32)]⟩,
     ⟨(blockIndex 22), (blockIndex 51), mark22, mark51, template78, [
       (EN.Certificate.SharedKeys.v05915, maskMove168), (EN.Certificate.SharedKeys.v13064,
       maskMove383)]⟩,
     ⟨(blockIndex 22), (blockIndex 52), mark22, mark52, template78, [
       (EN.Certificate.SharedKeys.v05922, maskMove166), (EN.Certificate.SharedKeys.v13071,
       maskMove381)]⟩,
     ⟨(blockIndex 22), (blockIndex 53), mark22, mark53, template79, [
       (EN.Certificate.SharedKeys.v08940, maskMove169), (EN.Certificate.SharedKeys.v13878,
       maskMove384)]⟩,
     ⟨(blockIndex 22), (blockIndex 54), mark22, mark54, template79, [
       (EN.Certificate.SharedKeys.v09032, maskMove170), (EN.Certificate.SharedKeys.v14028,
       maskMove385)]⟩,
     ⟨(blockIndex 22), (blockIndex 55), mark22, mark55, template79, [
       (EN.Certificate.SharedKeys.v09039, maskMove169), (EN.Certificate.SharedKeys.v14035,
       maskMove384)]⟩,
     ⟨(blockIndex 22), (blockIndex 56), mark22, mark56, template79, [
       (EN.Certificate.SharedKeys.v09046, maskMove169), (EN.Certificate.SharedKeys.v13989,
       maskMove384)]⟩,
     ⟨(blockIndex 22), (blockIndex 57), mark22, mark57, template79, [
       (EN.Certificate.SharedKeys.v08939, maskMove170), (EN.Certificate.SharedKeys.v13877,
       maskMove385)]⟩,
     ⟨(blockIndex 22), (blockIndex 58), mark22, mark58, template79, [
       (EN.Certificate.SharedKeys.v08986, maskMove170), (EN.Certificate.SharedKeys.v13923,
       maskMove385)]⟩,
     ⟨(blockIndex 22), (blockIndex 59), mark22, mark59, template79, [
       (EN.Certificate.SharedKeys.v09038, maskMove170), (EN.Certificate.SharedKeys.v14034,
       maskMove385)]⟩,
     ⟨(blockIndex 22), (blockIndex 60), mark22, mark60, template79, [
       (EN.Certificate.SharedKeys.v09045, maskMove170), (EN.Certificate.SharedKeys.v13988,
       maskMove385)]⟩] (by checked_rfl)

end Representatives0864

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives0896


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 61), mark22, mark61, template80, [
      (EN.Certificate.SharedKeys.v06886, maskMove176), (EN.Certificate.SharedKeys.v13270,
      maskMove390)]⟩,
     ⟨(blockIndex 22), (blockIndex 62), mark22, mark62, template80, [
       (EN.Certificate.SharedKeys.v06970, maskMove176), (EN.Certificate.SharedKeys.v13366,
       maskMove390)]⟩,
     ⟨(blockIndex 22), (blockIndex 63), mark22, mark63, template80, [
       (EN.Certificate.SharedKeys.v06990, maskMove176), (EN.Certificate.SharedKeys.v13379,
       maskMove390)]⟩,
     ⟨(blockIndex 22), (blockIndex 64), mark22, mark64, template80, [
       (EN.Certificate.SharedKeys.v06840, maskMove176), (EN.Certificate.SharedKeys.v13223,
       maskMove390)]⟩,
     ⟨(blockIndex 22), (blockIndex 65), mark22, mark65, template80, [
       (EN.Certificate.SharedKeys.v06892, maskMove177), (EN.Certificate.SharedKeys.v13276,
       maskMove391)]⟩,
     ⟨(blockIndex 22), (blockIndex 66), mark22, mark66, template80, [
       (EN.Certificate.SharedKeys.v06926, maskMove176), (EN.Certificate.SharedKeys.v13179,
       maskMove390)]⟩,
     ⟨(blockIndex 22), (blockIndex 67), mark22, mark67, template80, [
       (EN.Certificate.SharedKeys.v06976, maskMove177), (EN.Certificate.SharedKeys.v13372,
       maskMove391)]⟩,
     ⟨(blockIndex 22), (blockIndex 68), mark22, mark68, template80, [
       (EN.Certificate.SharedKeys.v06983, maskMove176), (EN.Certificate.SharedKeys.v13334,
       maskMove390)]⟩,
     ⟨(blockIndex 22), (blockIndex 69), mark22, mark69, template81, [
       (EN.Certificate.SharedKeys.v09386, maskMove180), (EN.Certificate.SharedKeys.v14154,
       maskMove394)]⟩,
     ⟨(blockIndex 22), (blockIndex 70), mark22, mark70, template81, [
       (EN.Certificate.SharedKeys.v09459, maskMove182), (EN.Certificate.SharedKeys.v14304,
       maskMove395)]⟩,
     ⟨(blockIndex 22), (blockIndex 71), mark22, mark71, template81, [
       (EN.Certificate.SharedKeys.v09466, maskMove180), (EN.Certificate.SharedKeys.v14311,
       maskMove394)]⟩,
     ⟨(blockIndex 22), (blockIndex 72), mark22, mark72, template81, [
       (EN.Certificate.SharedKeys.v09466, maskMove181), (EN.Certificate.SharedKeys.v14265,
       maskMove394)]⟩,
     ⟨(blockIndex 22), (blockIndex 73), mark22, mark73, template81, [
       (EN.Certificate.SharedKeys.v09385, maskMove182), (EN.Certificate.SharedKeys.v14153,
       maskMove395)]⟩,
     ⟨(blockIndex 22), (blockIndex 74), mark22, mark74, template81, [
       (EN.Certificate.SharedKeys.v09423, maskMove182), (EN.Certificate.SharedKeys.v14199,
       maskMove395)]⟩,
     ⟨(blockIndex 22), (blockIndex 75), mark22, mark75, template81, [
       (EN.Certificate.SharedKeys.v09423, maskMove183), (EN.Certificate.SharedKeys.v14092,
       maskMove395)]⟩,
     ⟨(blockIndex 22), (blockIndex 76), mark22, mark76, template81, [
       (EN.Certificate.SharedKeys.v09465, maskMove182), (EN.Certificate.SharedKeys.v14310,
       maskMove395)]⟩,
     ⟨(blockIndex 22), (blockIndex 77), mark22, mark77, template81, [
       (EN.Certificate.SharedKeys.v09465, maskMove183), (EN.Certificate.SharedKeys.v14264,
       maskMove395)]⟩,
     ⟨(blockIndex 22), (blockIndex 81), mark22, mark81, template92, [
       (EN.Certificate.SharedKeys.v05966, maskMove215), (EN.Certificate.SharedKeys.v13137,
       maskMove424)]⟩,
     ⟨(blockIndex 22), (blockIndex 84), mark22, mark84, template93, [
       (EN.Certificate.SharedKeys.v02332, maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 85), mark22, mark85, template92, [
       (EN.Certificate.SharedKeys.v05944, maskMove215), (EN.Certificate.SharedKeys.v13100,
       maskMove423)]⟩,
     ⟨(blockIndex 22), (blockIndex 86), mark22, mark86, template93, [
       (EN.Certificate.SharedKeys.v02354, maskMove33)]⟩,
     ⟨(blockIndex 22), (blockIndex 87), mark22, mark87, template92, [
       (EN.Certificate.SharedKeys.v05903, maskMove215), (EN.Certificate.SharedKeys.v13053,
       maskMove424)]⟩,
     ⟨(blockIndex 22), (blockIndex 88), mark22, mark88, template93, [
       (EN.Certificate.SharedKeys.v02410, maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 89), mark22, mark89, template92, [
       (EN.Certificate.SharedKeys.v05944, maskMove216), (EN.Certificate.SharedKeys.v13100,
       maskMove424)]⟩,
     ⟨(blockIndex 22), (blockIndex 90), mark22, mark90, template92, [
       (EN.Certificate.SharedKeys.v05961, maskMove216), (EN.Certificate.SharedKeys.v13123,
       maskMove424)]⟩,
     ⟨(blockIndex 22), (blockIndex 91), mark22, mark91, template94, [
       (EN.Certificate.SharedKeys.v08947, maskMove217), (EN.Certificate.SharedKeys.v13885,
       maskMove425)]⟩,
     ⟨(blockIndex 22), (blockIndex 92), mark22, mark92, template94, [
       (EN.Certificate.SharedKeys.v09053, maskMove217), (EN.Certificate.SharedKeys.v14042,
       maskMove425)]⟩,
     ⟨(blockIndex 22), (blockIndex 93), mark22, mark93, template94, [
       (EN.Certificate.SharedKeys.v09039, maskMove217), (EN.Certificate.SharedKeys.v14035,
       maskMove425)]⟩,
     ⟨(blockIndex 22), (blockIndex 94), mark22, mark94, template94, [
       (EN.Certificate.SharedKeys.v09060, maskMove217), (EN.Certificate.SharedKeys.v13996,
       maskMove425)]⟩,
     ⟨(blockIndex 22), (blockIndex 95), mark22, mark95, template94, [
       (EN.Certificate.SharedKeys.v08993, maskMove217), (EN.Certificate.SharedKeys.v13930,
       maskMove425)]⟩,
     ⟨(blockIndex 22), (blockIndex 96), mark22, mark96, template94, [
       (EN.Certificate.SharedKeys.v08960, maskMove218), (EN.Certificate.SharedKeys.v13891,
       maskMove426)]⟩,
     ⟨(blockIndex 22), (blockIndex 97), mark22, mark97, template94, [
       (EN.Certificate.SharedKeys.v09066, maskMove218), (EN.Certificate.SharedKeys.v14048,
       maskMove426)]⟩] (by checked_rfl)

end Representatives0896

namespace Representatives0928


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 98), mark22, mark98, template94, [
      (EN.Certificate.SharedKeys.v09073, maskMove217), (EN.Certificate.SharedKeys.v14002,
      maskMove426)]⟩,
     ⟨(blockIndex 22), (blockIndex 99), mark22, mark99, template95, [
       (EN.Certificate.SharedKeys.v06907, maskMove226), (EN.Certificate.SharedKeys.v13284,
       maskMove433)]⟩,
     ⟨(blockIndex 22), (blockIndex 100), mark22, mark100, template95, [
       (EN.Certificate.SharedKeys.v07008, maskMove227), (EN.Certificate.SharedKeys.v13385,
       maskMove434)]⟩,
     ⟨(blockIndex 22), (blockIndex 101), mark22, mark101, template95, [
       (EN.Certificate.SharedKeys.v06990, maskMove226), (EN.Certificate.SharedKeys.v13379,
       maskMove433)]⟩,
     ⟨(blockIndex 22), (blockIndex 102), mark22, mark102, template95, [
       (EN.Certificate.SharedKeys.v06906, maskMove227), (EN.Certificate.SharedKeys.v13283,
       maskMove434)]⟩,
     ⟨(blockIndex 22), (blockIndex 103), mark22, mark103, template95, [
       (EN.Certificate.SharedKeys.v06852, maskMove227), (EN.Certificate.SharedKeys.v13229,
       maskMove434)]⟩,
     ⟨(blockIndex 22), (blockIndex 104), mark22, mark104, template95, [
       (EN.Certificate.SharedKeys.v06938, maskMove227), (EN.Certificate.SharedKeys.v13185,
       maskMove434)]⟩,
     ⟨(blockIndex 22), (blockIndex 105), mark22, mark105, template95, [
       (EN.Certificate.SharedKeys.v06989, maskMove227), (EN.Certificate.SharedKeys.v13378,
       maskMove434)]⟩,
     ⟨(blockIndex 22), (blockIndex 106), mark22, mark106, template95, [
       (EN.Certificate.SharedKeys.v07002, maskMove227), (EN.Certificate.SharedKeys.v13340,
       maskMove434)]⟩,
     ⟨(blockIndex 22), (blockIndex 107), mark22, mark107, template96, [
       (EN.Certificate.SharedKeys.v09393, maskMove230), (EN.Certificate.SharedKeys.v14161,
       maskMove437)]⟩,
     ⟨(blockIndex 22), (blockIndex 108), mark22, mark108, template96, [
       (EN.Certificate.SharedKeys.v09473, maskMove230), (EN.Certificate.SharedKeys.v14318,
       maskMove437)]⟩,
     ⟨(blockIndex 22), (blockIndex 109), mark22, mark109, template96, [
       (EN.Certificate.SharedKeys.v09466, maskMove230), (EN.Certificate.SharedKeys.v14311,
       maskMove437)]⟩,
     ⟨(blockIndex 22), (blockIndex 110), mark22, mark110, template96, [
       (EN.Certificate.SharedKeys.v09479, maskMove230), (EN.Certificate.SharedKeys.v14272,
       maskMove437)]⟩,
     ⟨(blockIndex 22), (blockIndex 111), mark22, mark111, template96, [
       (EN.Certificate.SharedKeys.v09430, maskMove230), (EN.Certificate.SharedKeys.v14206,
       maskMove437)]⟩,
     ⟨(blockIndex 22), (blockIndex 112), mark22, mark112, template96, [
       (EN.Certificate.SharedKeys.v09399, maskMove232), (EN.Certificate.SharedKeys.v14167,
       maskMove438)]⟩,
     ⟨(blockIndex 22), (blockIndex 113), mark22, mark113, template96, [
       (EN.Certificate.SharedKeys.v09437, maskMove231), (EN.Certificate.SharedKeys.v14099,
       maskMove437)]⟩,
     ⟨(blockIndex 22), (blockIndex 114), mark22, mark114, template96, [
       (EN.Certificate.SharedKeys.v09485, maskMove232), (EN.Certificate.SharedKeys.v14324,
       maskMove438)]⟩,
     ⟨(blockIndex 22), (blockIndex 115), mark22, mark115, template96, [
       (EN.Certificate.SharedKeys.v09490, maskMove233), (EN.Certificate.SharedKeys.v14278,
       maskMove438)]⟩,
     ⟨(blockIndex 22), (blockIndex 116), mark22, mark116, template82, [
       (EN.Certificate.SharedKeys.v08991, maskMove247), (EN.Certificate.SharedKeys.v13928,
       maskMove464)]⟩,
     ⟨(blockIndex 22), (blockIndex 117), mark22, mark117, template82, [
       (EN.Certificate.SharedKeys.v09051, maskMove247), (EN.Certificate.SharedKeys.v14040,
       maskMove464)]⟩,
     ⟨(blockIndex 22), (blockIndex 118), mark22, mark118, template82, [
       (EN.Certificate.SharedKeys.v09065, maskMove247), (EN.Certificate.SharedKeys.v14047,
       maskMove464)]⟩,
     ⟨(blockIndex 22), (blockIndex 119), mark22, mark119, template82, [
       (EN.Certificate.SharedKeys.v08945, maskMove247), (EN.Certificate.SharedKeys.v13883,
       maskMove464)]⟩,
     ⟨(blockIndex 22), (blockIndex 120), mark22, mark120, template82, [
       (EN.Certificate.SharedKeys.v08959, maskMove248), (EN.Certificate.SharedKeys.v13890,
       maskMove465)]⟩,
     ⟨(blockIndex 22), (blockIndex 121), mark22, mark121, template82, [
       (EN.Certificate.SharedKeys.v09037, maskMove247), (EN.Certificate.SharedKeys.v14033,
       maskMove464)]⟩,
     ⟨(blockIndex 22), (blockIndex 122), mark22, mark122, template82, [
       (EN.Certificate.SharedKeys.v09058, maskMove247), (EN.Certificate.SharedKeys.v13994,
       maskMove464)]⟩,
     ⟨(blockIndex 22), (blockIndex 123), mark22, mark123, template82, [
       (EN.Certificate.SharedKeys.v09071, maskMove247), (EN.Certificate.SharedKeys.v14001,
       maskMove465)]⟩,
     ⟨(blockIndex 22), (blockIndex 124), mark22, mark124, template83, [
       (EN.Certificate.SharedKeys.v12160, maskMove254), (EN.Certificate.SharedKeys.v14365,
       maskMove471)]⟩,
     ⟨(blockIndex 22), (blockIndex 125), mark22, mark125, template83, [
       (EN.Certificate.SharedKeys.v12202, maskMove255), (EN.Certificate.SharedKeys.v14392,
       maskMove473)]⟩,
     ⟨(blockIndex 22), (blockIndex 126), mark22, mark126, template83, [
       (EN.Certificate.SharedKeys.v12208, maskMove254), (EN.Certificate.SharedKeys.v14397,
       maskMove471)]⟩,
     ⟨(blockIndex 22), (blockIndex 127), mark22, mark127, template83, [
       (EN.Certificate.SharedKeys.v12215, maskMove254), (EN.Certificate.SharedKeys.v14365,
       maskMove472)]⟩,
     ⟨(blockIndex 22), (blockIndex 128), mark22, mark128, template83, [
       (EN.Certificate.SharedKeys.v12159, maskMove255), (EN.Certificate.SharedKeys.v14364,
       maskMove473)]⟩,
     ⟨(blockIndex 22), (blockIndex 129), mark22, mark129, template83, [
       (EN.Certificate.SharedKeys.v12171, maskMove257), (EN.Certificate.SharedKeys.v14370,
       maskMove476)]⟩] (by checked_rfl)

end Representatives0928

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives0960


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 130), mark22, mark130, template83, [
      (EN.Certificate.SharedKeys.v12207, maskMove256), (EN.Certificate.SharedKeys.v14396,
      maskMove475)]⟩,
     ⟨(blockIndex 22), (blockIndex 131), mark22, mark131, template83, [
       (EN.Certificate.SharedKeys.v12214, maskMove255), (EN.Certificate.SharedKeys.v14364,
       maskMove474)]⟩,
     ⟨(blockIndex 22), (blockIndex 132), mark22, mark132, template83, [
       (EN.Certificate.SharedKeys.v12221, maskMove255), (EN.Certificate.SharedKeys.v14370,
       maskMove478)]⟩,
     ⟨(blockIndex 22), (blockIndex 133), mark22, mark133, template84, [
       (EN.Certificate.SharedKeys.v09428, maskMove267), (EN.Certificate.SharedKeys.v14204,
       maskMove492)]⟩,
     ⟨(blockIndex 22), (blockIndex 134), mark22, mark134, template84, [
       (EN.Certificate.SharedKeys.v09471, maskMove267), (EN.Certificate.SharedKeys.v14316,
       maskMove492)]⟩,
     ⟨(blockIndex 22), (blockIndex 135), mark22, mark135, template84, [
       (EN.Certificate.SharedKeys.v09484, maskMove267), (EN.Certificate.SharedKeys.v14323,
       maskMove492)]⟩,
     ⟨(blockIndex 22), (blockIndex 136), mark22, mark136, template84, [
       (EN.Certificate.SharedKeys.v09391, maskMove267), (EN.Certificate.SharedKeys.v14159,
       maskMove492)]⟩,
     ⟨(blockIndex 22), (blockIndex 137), mark22, mark137, template84, [
       (EN.Certificate.SharedKeys.v09398, maskMove268), (EN.Certificate.SharedKeys.v14166,
       maskMove493)]⟩,
     ⟨(blockIndex 22), (blockIndex 138), mark22, mark138, template84, [
       (EN.Certificate.SharedKeys.v09434, maskMove269), (EN.Certificate.SharedKeys.v14097,
       maskMove492)]⟩,
     ⟨(blockIndex 22), (blockIndex 139), mark22, mark139, template84, [
       (EN.Certificate.SharedKeys.v09464, maskMove267), (EN.Certificate.SharedKeys.v14309,
       maskMove492)]⟩,
     ⟨(blockIndex 22), (blockIndex 140), mark22, mark140, template84, [
       (EN.Certificate.SharedKeys.v09477, maskMove269), (EN.Certificate.SharedKeys.v14270,
       maskMove492)]⟩,
     ⟨(blockIndex 22), (blockIndex 141), mark22, mark141, template84, [
       (EN.Certificate.SharedKeys.v09489, maskMove270), (EN.Certificate.SharedKeys.v14277,
       maskMove493)]⟩,
     ⟨(blockIndex 22), (blockIndex 142), mark22, mark142, template85, [
       (EN.Certificate.SharedKeys.v12254, maskMove273), (EN.Certificate.SharedKeys.v14457,
       maskMove498)]⟩,
     ⟨(blockIndex 22), (blockIndex 143), mark22, mark143, template85, [
       (EN.Certificate.SharedKeys.v12274, maskMove276), (EN.Certificate.SharedKeys.v14484,
       maskMove500)]⟩,
     ⟨(blockIndex 22), (blockIndex 144), mark22, mark144, template85, [
       (EN.Certificate.SharedKeys.v12280, maskMove273), (EN.Certificate.SharedKeys.v14489,
       maskMove498)]⟩,
     ⟨(blockIndex 22), (blockIndex 145), mark22, mark145, template85, [
       (EN.Certificate.SharedKeys.v12280, maskMove274), (EN.Certificate.SharedKeys.v14457,
       maskMove499)]⟩,
     ⟨(blockIndex 22), (blockIndex 146), mark22, mark146, template85, [
       (EN.Certificate.SharedKeys.v12253, maskMove276), (EN.Certificate.SharedKeys.v14456,
       maskMove500)]⟩,
     ⟨(blockIndex 22), (blockIndex 147), mark22, mark147, template85, [
       (EN.Certificate.SharedKeys.v12259, maskMove280), (EN.Certificate.SharedKeys.v14462,
       maskMove503)]⟩,
     ⟨(blockIndex 22), (blockIndex 148), mark22, mark148, template85, [
       (EN.Certificate.SharedKeys.v12259, maskMove281), (EN.Certificate.SharedKeys.v14417,
       maskMove500)]⟩,
     ⟨(blockIndex 22), (blockIndex 149), mark22, mark149, template85, [
       (EN.Certificate.SharedKeys.v12279, maskMove278), (EN.Certificate.SharedKeys.v14488,
       maskMove502)]⟩,
     ⟨(blockIndex 22), (blockIndex 150), mark22, mark150, template85, [
       (EN.Certificate.SharedKeys.v12279, maskMove279), (EN.Certificate.SharedKeys.v14456,
       maskMove501)]⟩,
     ⟨(blockIndex 22), (blockIndex 151), mark22, mark151, template85, [
       (EN.Certificate.SharedKeys.v12284, maskMove286), (EN.Certificate.SharedKeys.v14462,
       maskMove505)]⟩,
     ⟨(blockIndex 22), (blockIndex 152), mark22, mark152, template86, [
       (EN.Certificate.SharedKeys.v02334, maskMove28)]⟩,
     ⟨(blockIndex 22), (blockIndex 153), mark22, mark153, template86, [
       (EN.Certificate.SharedKeys.v02394, maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 154), mark22, mark154, template86, [
       (EN.Certificate.SharedKeys.v02411, maskMove28)]⟩,
     ⟨(blockIndex 22), (blockIndex 155), mark22, mark155, template86, [
       (EN.Certificate.SharedKeys.v02330, maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 156), mark22, mark156, template86, [
       (EN.Certificate.SharedKeys.v02348, maskMove33)]⟩,
     ⟨(blockIndex 22), (blockIndex 157), mark22, mark157, template86, [
       (EN.Certificate.SharedKeys.v02407, maskMove32)]⟩,
     ⟨(blockIndex 25), (blockIndex 25), mark25, mark25, template61, [
       (EN.Certificate.SharedKeys.v00688, maskMove18)]⟩,
     ⟨(blockIndex 25), (blockIndex 26), mark25, mark26, template62, [
       (EN.Certificate.SharedKeys.v02289, maskMove32)]⟩,
     ⟨(blockIndex 25), (blockIndex 27), mark25, mark27, template61, [
       (EN.Certificate.SharedKeys.v00714, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 28), mark25, mark28, template62, [
       (EN.Certificate.SharedKeys.v02305, maskMove33)]⟩] (by checked_rfl)

end Representatives0960

namespace Representatives0992


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 29), mark25, mark29, template62, [
      (EN.Certificate.SharedKeys.v02321, maskMove32)]⟩,
     ⟨(blockIndex 25), (blockIndex 30), mark25, mark30, template61, [
       (EN.Certificate.SharedKeys.v00701, maskMove20)]⟩,
     ⟨(blockIndex 25), (blockIndex 31), mark25, mark31, template62, [
       (EN.Certificate.SharedKeys.v02341, maskMove32)]⟩,
     ⟨(blockIndex 25), (blockIndex 32), mark25, mark32, template63, [
       (EN.Certificate.SharedKeys.v03305, maskMove36)]⟩,
     ⟨(blockIndex 25), (blockIndex 33), mark25, mark33, template63, [
       (EN.Certificate.SharedKeys.v03408, maskMove34)]⟩,
     ⟨(blockIndex 25), (blockIndex 34), mark25, mark34, template63, [
       (EN.Certificate.SharedKeys.v03421, maskMove35)]⟩,
     ⟨(blockIndex 25), (blockIndex 35), mark25, mark35, template63, [
       (EN.Certificate.SharedKeys.v03441, maskMove36)]⟩,
     ⟨(blockIndex 25), (blockIndex 36), mark25, mark36, template63, [
       (EN.Certificate.SharedKeys.v03354, maskMove36)]⟩,
     ⟨(blockIndex 25), (blockIndex 37), mark25, mark37, template63, [
       (EN.Certificate.SharedKeys.v03370, maskMove36)]⟩,
     ⟨(blockIndex 25), (blockIndex 38), mark25, mark38, template63, [
       (EN.Certificate.SharedKeys.v03391, maskMove36)]⟩,
     ⟨(blockIndex 25), (blockIndex 39), mark25, mark39, template63, [
       (EN.Certificate.SharedKeys.v03462, maskMove36)]⟩,
     ⟨(blockIndex 25), (blockIndex 46), mark25, mark46, template64, [
       (EN.Certificate.SharedKeys.v00691, maskMove18)]⟩,
     ⟨(blockIndex 25), (blockIndex 47), mark25, mark47, template65, [
       (EN.Certificate.SharedKeys.v02285, maskMove42)]⟩,
     ⟨(blockIndex 25), (blockIndex 48), mark25, mark48, template64, [
       (EN.Certificate.SharedKeys.v00710, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 49), mark25, mark49, template65, [
       (EN.Certificate.SharedKeys.v02336, maskMove42)]⟩,
     ⟨(blockIndex 25), (blockIndex 50), mark25, mark50, template64, [
       (EN.Certificate.SharedKeys.v00710, maskMove20)]⟩,
     ⟨(blockIndex 25), (blockIndex 51), mark25, mark51, template65, [
       (EN.Certificate.SharedKeys.v02300, maskMove43)]⟩,
     ⟨(blockIndex 25), (blockIndex 52), mark25, mark52, template65, [
       (EN.Certificate.SharedKeys.v02317, maskMove42)]⟩,
     ⟨(blockIndex 25), (blockIndex 53), mark25, mark53, template66, [
       (EN.Certificate.SharedKeys.v03406, maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 54), mark25, mark54, template66, [
       (EN.Certificate.SharedKeys.v03299, maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 55), mark25, mark55, template66, [
       (EN.Certificate.SharedKeys.v03419, maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 56), mark25, mark56, template66, [
       (EN.Certificate.SharedKeys.v03435, maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 57), mark25, mark57, template66, [
       (EN.Certificate.SharedKeys.v03348, maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 58), mark25, mark58, template66, [
       (EN.Certificate.SharedKeys.v03456, maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 59), mark25, mark59, template66, [
       (EN.Certificate.SharedKeys.v03365, maskMove47)]⟩,
     ⟨(blockIndex 25), (blockIndex 60), mark25, mark60, template66, [
       (EN.Certificate.SharedKeys.v03385, maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 61), mark25, mark61, template67, [
       (EN.Certificate.SharedKeys.v03304, maskMove48)]⟩,
     ⟨(blockIndex 25), (blockIndex 62), mark25, mark62, template67, [
       (EN.Certificate.SharedKeys.v03299, maskMove49)]⟩,
     ⟨(blockIndex 25), (blockIndex 63), mark25, mark63, template67, [
       (EN.Certificate.SharedKeys.v03332, maskMove51)]⟩,
     ⟨(blockIndex 25), (blockIndex 64), mark25, mark64, template67, [
       (EN.Certificate.SharedKeys.v03283, maskMove51)]⟩,
     ⟨(blockIndex 25), (blockIndex 65), mark25, mark65, template67, [
       (EN.Certificate.SharedKeys.v03303, maskMove50)]⟩,
     ⟨(blockIndex 25), (blockIndex 66), mark25, mark66, template67, [
       (EN.Certificate.SharedKeys.v03320, maskMove50)]⟩] (by checked_rfl)

end Representatives0992

end EN.Certificate.ReplayFlagActions.Block340
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives1024


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 67), mark25, mark67, template67, [
      (EN.Certificate.SharedKeys.v03298, maskMove51)]⟩,
     ⟨(blockIndex 25), (blockIndex 68), mark25, mark68, template67, [
       (EN.Certificate.SharedKeys.v03316, maskMove51)]⟩,
     ⟨(blockIndex 25), (blockIndex 69), mark25, mark69, template68, [
       (EN.Certificate.SharedKeys.v03663, maskMove60)]⟩,
     ⟨(blockIndex 25), (blockIndex 70), mark25, mark70, template68, [
       (EN.Certificate.SharedKeys.v03660, maskMove58)]⟩,
     ⟨(blockIndex 25), (blockIndex 71), mark25, mark71, template68, [
       (EN.Certificate.SharedKeys.v03699, maskMove62)]⟩,
     ⟨(blockIndex 25), (blockIndex 72), mark25, mark72, template68, [
       (EN.Certificate.SharedKeys.v03699, maskMove63)]⟩,
     ⟨(blockIndex 25), (blockIndex 73), mark25, mark73, template68, [
       (EN.Certificate.SharedKeys.v03650, maskMove62)]⟩,
     ⟨(blockIndex 25), (blockIndex 74), mark25, mark74, template68, [
       (EN.Certificate.SharedKeys.v03683, maskMove60)]⟩,
     ⟨(blockIndex 25), (blockIndex 75), mark25, mark75, template68, [
       (EN.Certificate.SharedKeys.v03683, maskMove61)]⟩,
     ⟨(blockIndex 25), (blockIndex 76), mark25, mark76, template68, [
       (EN.Certificate.SharedKeys.v03678, maskMove62)]⟩,
     ⟨(blockIndex 25), (blockIndex 77), mark25, mark77, template68, [
       (EN.Certificate.SharedKeys.v03678, maskMove63)]⟩,
     ⟨(blockIndex 25), (blockIndex 84), mark25, mark84, template88, [
       (EN.Certificate.SharedKeys.v00686, maskMove12)]⟩,
     ⟨(blockIndex 25), (blockIndex 85), mark25, mark85, template87, [
       (EN.Certificate.SharedKeys.v02396, maskMove68)]⟩,
     ⟨(blockIndex 25), (blockIndex 87), mark25, mark87, template87, [
       (EN.Certificate.SharedKeys.v02336, maskMove67)]⟩,
     ⟨(blockIndex 25), (blockIndex 88), mark25, mark88, template88, [
       (EN.Certificate.SharedKeys.v00704, maskMove18)]⟩,
     ⟨(blockIndex 25), (blockIndex 89), mark25, mark89, template87, [
       (EN.Certificate.SharedKeys.v02332, maskMove68)]⟩,
     ⟨(blockIndex 25), (blockIndex 90), mark25, mark90, template87, [
       (EN.Certificate.SharedKeys.v02380, maskMove68)]⟩,
     ⟨(blockIndex 25), (blockIndex 91), mark25, mark91, template89, [
       (EN.Certificate.SharedKeys.v03461, maskMove69)]⟩,
     ⟨(blockIndex 25), (blockIndex 92), mark25, mark92, template89, [
       (EN.Certificate.SharedKeys.v03460, maskMove70)]⟩,
     ⟨(blockIndex 25), (blockIndex 93), mark25, mark93, template89, [
       (EN.Certificate.SharedKeys.v03332, maskMove72)]⟩,
     ⟨(blockIndex 25), (blockIndex 94), mark25, mark94, template89, [
       (EN.Certificate.SharedKeys.v03505, maskMove70)]⟩,
     ⟨(blockIndex 25), (blockIndex 95), mark25, mark95, template89, [
       (EN.Certificate.SharedKeys.v03517, maskMove72)]⟩,
     ⟨(blockIndex 25), (blockIndex 96), mark25, mark96, template89, [
       (EN.Certificate.SharedKeys.v03456, maskMove71)]⟩,
     ⟨(blockIndex 25), (blockIndex 97), mark25, mark97, template89, [
       (EN.Certificate.SharedKeys.v03455, maskMove72)]⟩,
     ⟨(blockIndex 25), (blockIndex 98), mark25, mark98, template89, [
       (EN.Certificate.SharedKeys.v03501, maskMove72)]⟩,
     ⟨(blockIndex 25), (blockIndex 99), mark25, mark99, template90, [
       (EN.Certificate.SharedKeys.v03369, maskMove75)]⟩,
     ⟨(blockIndex 25), (blockIndex 100), mark25, mark100, template90, [
       (EN.Certificate.SharedKeys.v03460, maskMove75)]⟩,
     ⟨(blockIndex 25), (blockIndex 101), mark25, mark101, template90, [
       (EN.Certificate.SharedKeys.v03419, maskMove74)]⟩,
     ⟨(blockIndex 25), (blockIndex 102), mark25, mark102, template90, [
       (EN.Certificate.SharedKeys.v03352, maskMove75)]⟩,
     ⟨(blockIndex 25), (blockIndex 103), mark25, mark103, template90, [
       (EN.Certificate.SharedKeys.v03303, maskMove75)]⟩,
     ⟨(blockIndex 25), (blockIndex 104), mark25, mark104, template90, [
       (EN.Certificate.SharedKeys.v03389, maskMove75)]⟩,
     ⟨(blockIndex 25), (blockIndex 105), mark25, mark105, template90, [
       (EN.Certificate.SharedKeys.v03405, maskMove76)]⟩] (by checked_rfl)

end Representatives1024

namespace Representatives1056


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 106), mark25, mark106, template90, [
      (EN.Certificate.SharedKeys.v03439, maskMove75)]⟩,
     ⟨(blockIndex 25), (blockIndex 107), mark25, mark107, template91, [
       (EN.Certificate.SharedKeys.v03684, maskMove80)]⟩,
     ⟨(blockIndex 25), (blockIndex 108), mark25, mark108, template91, [
       (EN.Certificate.SharedKeys.v03745, maskMove77)]⟩,
     ⟨(blockIndex 25), (blockIndex 109), mark25, mark109, template91, [
       (EN.Certificate.SharedKeys.v03699, maskMove81)]⟩,
     ⟨(blockIndex 25), (blockIndex 110), mark25, mark110, template91, [
       (EN.Certificate.SharedKeys.v03758, maskMove78)]⟩,
     ⟨(blockIndex 25), (blockIndex 111), mark25, mark111, template91, [
       (EN.Certificate.SharedKeys.v03716, maskMove83)]⟩,
     ⟨(blockIndex 25), (blockIndex 112), mark25, mark112, template91, [
       (EN.Certificate.SharedKeys.v03683, maskMove83)]⟩,
     ⟨(blockIndex 25), (blockIndex 113), mark25, mark113, template91, [
       (EN.Certificate.SharedKeys.v03728, maskMove83)]⟩,
     ⟨(blockIndex 25), (blockIndex 114), mark25, mark114, template91, [
       (EN.Certificate.SharedKeys.v03743, maskMove84)]⟩,
     ⟨(blockIndex 25), (blockIndex 115), mark25, mark115, template91, [
       (EN.Certificate.SharedKeys.v03756, maskMove85)]⟩,
     ⟨(blockIndex 25), (blockIndex 116), mark25, mark116, template69, [
       (EN.Certificate.SharedKeys.v03451, maskMove87)]⟩,
     ⟨(blockIndex 25), (blockIndex 117), mark25, mark117, template69, [
       (EN.Certificate.SharedKeys.v03362, maskMove86)]⟩,
     ⟨(blockIndex 25), (blockIndex 118), mark25, mark118, template69, [
       (EN.Certificate.SharedKeys.v03415, maskMove87)]⟩,
     ⟨(blockIndex 25), (blockIndex 119), mark25, mark119, template69, [
       (EN.Certificate.SharedKeys.v03343, maskMove87)]⟩,
     ⟨(blockIndex 25), (blockIndex 120), mark25, mark120, template69, [
       (EN.Certificate.SharedKeys.v03401, maskMove87)]⟩,
     ⟨(blockIndex 25), (blockIndex 121), mark25, mark121, template69, [
       (EN.Certificate.SharedKeys.v03294, maskMove87)]⟩,
     ⟨(blockIndex 25), (blockIndex 122), mark25, mark122, template69, [
       (EN.Certificate.SharedKeys.v03380, maskMove87)]⟩,
     ⟨(blockIndex 25), (blockIndex 123), mark25, mark123, template69, [
       (EN.Certificate.SharedKeys.v03430, maskMove87)]⟩,
     ⟨(blockIndex 25), (blockIndex 124), mark25, mark124, template70, [
       (EN.Certificate.SharedKeys.v03742, maskMove90)]⟩,
     ⟨(blockIndex 25), (blockIndex 125), mark25, mark125, template70, [
       (EN.Certificate.SharedKeys.v03677, maskMove90)]⟩,
     ⟨(blockIndex 25), (blockIndex 126), mark25, mark126, template70, [
       (EN.Certificate.SharedKeys.v03698, maskMove91)]⟩,
     ⟨(blockIndex 25), (blockIndex 127), mark25, mark127, template70, [
       (EN.Certificate.SharedKeys.v03755, maskMove90)]⟩,
     ⟨(blockIndex 25), (blockIndex 128), mark25, mark128, template70, [
       (EN.Certificate.SharedKeys.v03710, maskMove93)]⟩,
     ⟨(blockIndex 25), (blockIndex 129), mark25, mark129, template70, [
       (EN.Certificate.SharedKeys.v03738, maskMove94)]⟩,
     ⟨(blockIndex 25), (blockIndex 130), mark25, mark130, template70, [
       (EN.Certificate.SharedKeys.v03673, maskMove93)]⟩,
     ⟨(blockIndex 25), (blockIndex 131), mark25, mark131, template70, [
       (EN.Certificate.SharedKeys.v03723, maskMove95)]⟩,
     ⟨(blockIndex 25), (blockIndex 132), mark25, mark132, template70, [
       (EN.Certificate.SharedKeys.v03751, maskMove96)]⟩,
     ⟨(blockIndex 25), (blockIndex 133), mark25, mark133, template71, [
       (EN.Certificate.SharedKeys.v03682, maskMove97)]⟩,
     ⟨(blockIndex 25), (blockIndex 134), mark25, mark134, template71, [
       (EN.Certificate.SharedKeys.v03677, maskMove98)]⟩,
     ⟨(blockIndex 25), (blockIndex 135), mark25, mark135, template71, [
       (EN.Certificate.SharedKeys.v03698, maskMove98)]⟩,
     ⟨(blockIndex 25), (blockIndex 136), mark25, mark136, template71, [
       (EN.Certificate.SharedKeys.v03649, maskMove103)]⟩,
     ⟨(blockIndex 25), (blockIndex 137), mark25, mark137, template71, [
       (EN.Certificate.SharedKeys.v03662, maskMove102)]⟩] (by checked_rfl)

end Representatives1056

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives1088


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 138), mark25, mark138, template71, [
      (EN.Certificate.SharedKeys.v03681, maskMove102)]⟩,
     ⟨(blockIndex 25), (blockIndex 139), mark25, mark139, template71, [
       (EN.Certificate.SharedKeys.v03658, maskMove104)]⟩,
     ⟨(blockIndex 25), (blockIndex 140), mark25, mark140, template71, [
       (EN.Certificate.SharedKeys.v03676, maskMove103)]⟩,
     ⟨(blockIndex 25), (blockIndex 141), mark25, mark141, template71, [
       (EN.Certificate.SharedKeys.v03697, maskMove103)]⟩,
     ⟨(blockIndex 25), (blockIndex 142), mark25, mark142, template72, [
       (EN.Certificate.SharedKeys.v03777, maskMove119)]⟩,
     ⟨(blockIndex 25), (blockIndex 143), mark25, mark143, template72, [
       (EN.Certificate.SharedKeys.v03774, maskMove113)]⟩,
     ⟨(blockIndex 25), (blockIndex 144), mark25, mark144, template72, [
       (EN.Certificate.SharedKeys.v03786, maskMove116)]⟩,
     ⟨(blockIndex 25), (blockIndex 145), mark25, mark145, template72, [
       (EN.Certificate.SharedKeys.v03786, maskMove117)]⟩,
     ⟨(blockIndex 25), (blockIndex 146), mark25, mark146, template72, [
       (EN.Certificate.SharedKeys.v03764, maskMove135)]⟩,
     ⟨(blockIndex 25), (blockIndex 147), mark25, mark147, template72, [
       (EN.Certificate.SharedKeys.v03776, maskMove133)]⟩,
     ⟨(blockIndex 25), (blockIndex 148), mark25, mark148, template72, [
       (EN.Certificate.SharedKeys.v03776, maskMove134)]⟩,
     ⟨(blockIndex 25), (blockIndex 149), mark25, mark149, template72, [
       (EN.Certificate.SharedKeys.v03772, maskMove137)]⟩,
     ⟨(blockIndex 25), (blockIndex 150), mark25, mark150, template72, [
       (EN.Certificate.SharedKeys.v03772, maskMove138)]⟩,
     ⟨(blockIndex 25), (blockIndex 151), mark25, mark151, template72, [
       (EN.Certificate.SharedKeys.v03783, maskMove140)]⟩,
     ⟨(blockIndex 25), (blockIndex 152), mark25, mark152, template73, [
       (EN.Certificate.SharedKeys.v00709, maskMove10)]⟩,
     ⟨(blockIndex 25), (blockIndex 153), mark25, mark153, template73, [
       (EN.Certificate.SharedKeys.v00703, maskMove7)]⟩,
     ⟨(blockIndex 25), (blockIndex 154), mark25, mark154, template73, [
       (EN.Certificate.SharedKeys.v00723, maskMove9)]⟩,
     ⟨(blockIndex 25), (blockIndex 155), mark25, mark155, template73, [
       (EN.Certificate.SharedKeys.v00684, maskMove18)]⟩,
     ⟨(blockIndex 25), (blockIndex 156), mark25, mark156, template73, [
       (EN.Certificate.SharedKeys.v00707, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 157), mark25, mark157, template73, [
       (EN.Certificate.SharedKeys.v00698, maskMove20)]⟩,
     ⟨(blockIndex 26), (blockIndex 26), mark26, mark26, template74, [
       (EN.Certificate.SharedKeys.v04644, maskMove151), (EN.Certificate.SharedKeys.v12473,
       maskMove362)]⟩,
     ⟨(blockIndex 26), (blockIndex 28), mark26, mark28, template74, [
       (EN.Certificate.SharedKeys.v04649, maskMove153), (EN.Certificate.SharedKeys.v12478,
       maskMove364)]⟩,
     ⟨(blockIndex 26), (blockIndex 29), mark26, mark29, template74, [
       (EN.Certificate.SharedKeys.v04655, maskMove152), (EN.Certificate.SharedKeys.v12452,
       maskMove363)]⟩,
     ⟨(blockIndex 26), (blockIndex 30), mark26, mark30, template75, [
       (EN.Certificate.SharedKeys.v02341, maskMove32)]⟩,
     ⟨(blockIndex 26), (blockIndex 31), mark26, mark31, template74, [
       (EN.Certificate.SharedKeys.v04660, maskMove151), (EN.Certificate.SharedKeys.v12488,
       maskMove362)]⟩,
     ⟨(blockIndex 26), (blockIndex 32), mark26, mark32, template76, [
       (EN.Certificate.SharedKeys.v06822, maskMove154), (EN.Certificate.SharedKeys.v13199,
       maskMove365)]⟩,
     ⟨(blockIndex 26), (blockIndex 33), mark26, mark33, template76, [
       (EN.Certificate.SharedKeys.v06887, maskMove154), (EN.Certificate.SharedKeys.v13271,
       maskMove365)]⟩,
     ⟨(blockIndex 26), (blockIndex 34), mark26, mark34, template76, [
       (EN.Certificate.SharedKeys.v06894, maskMove154), (EN.Certificate.SharedKeys.v13278,
       maskMove365)]⟩,
     ⟨(blockIndex 26), (blockIndex 35), mark26, mark35, template76, [
       (EN.Certificate.SharedKeys.v06901, maskMove154), (EN.Certificate.SharedKeys.v13257,
       maskMove365)]⟩,
     ⟨(blockIndex 26), (blockIndex 36), mark26, mark36, template76, [
       (EN.Certificate.SharedKeys.v06860, maskMove154), (EN.Certificate.SharedKeys.v13237,
       maskMove365)]⟩,
     ⟨(blockIndex 26), (blockIndex 37), mark26, mark37, template76, [
       (EN.Certificate.SharedKeys.v06866, maskMove154), (EN.Certificate.SharedKeys.v13243,
       maskMove365)]⟩,
     ⟨(blockIndex 26), (blockIndex 38), mark26, mark38, template76, [
       (EN.Certificate.SharedKeys.v06873, maskMove154), (EN.Certificate.SharedKeys.v13155,
       maskMove365)]⟩] (by checked_rfl)

end Representatives1088

namespace Representatives1120


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 39), mark26, mark39, template76, [
      (EN.Certificate.SharedKeys.v06908, maskMove154), (EN.Certificate.SharedKeys.v13285,
      maskMove365)]⟩,
     ⟨(blockIndex 26), (blockIndex 47), mark26, mark47, template78, [
       (EN.Certificate.SharedKeys.v05886, maskMove167), (EN.Certificate.SharedKeys.v13032,
       maskMove383)]⟩,
     ⟨(blockIndex 26), (blockIndex 48), mark26, mark48, template77, [
       (EN.Certificate.SharedKeys.v02300, maskMove33)]⟩,
     ⟨(blockIndex 26), (blockIndex 49), mark26, mark49, template78, [
       (EN.Certificate.SharedKeys.v05891, maskMove167), (EN.Certificate.SharedKeys.v13036,
       maskMove382)]⟩,
     ⟨(blockIndex 26), (blockIndex 51), mark26, mark51, template78, [
       (EN.Certificate.SharedKeys.v05891, maskMove168), (EN.Certificate.SharedKeys.v13036,
       maskMove383)]⟩,
     ⟨(blockIndex 26), (blockIndex 52), mark26, mark52, template78, [
       (EN.Certificate.SharedKeys.v05898, maskMove168), (EN.Certificate.SharedKeys.v13043,
       maskMove383)]⟩,
     ⟨(blockIndex 26), (blockIndex 53), mark26, mark53, template79, [
       (EN.Certificate.SharedKeys.v08919, maskMove170), (EN.Certificate.SharedKeys.v13836,
       maskMove385)]⟩,
     ⟨(blockIndex 26), (blockIndex 54), mark26, mark54, template79, [
       (EN.Certificate.SharedKeys.v08939, maskMove170), (EN.Certificate.SharedKeys.v13877,
       maskMove385)]⟩,
     ⟨(blockIndex 26), (blockIndex 55), mark26, mark55, template79, [
       (EN.Certificate.SharedKeys.v08960, maskMove170), (EN.Certificate.SharedKeys.v13891,
       maskMove385)]⟩,
     ⟨(blockIndex 26), (blockIndex 56), mark26, mark56, template79, [
       (EN.Certificate.SharedKeys.v08967, maskMove170), (EN.Certificate.SharedKeys.v13863,
       maskMove385)]⟩,
     ⟨(blockIndex 26), (blockIndex 57), mark26, mark57, template79, [
       (EN.Certificate.SharedKeys.v08912, maskMove170), (EN.Certificate.SharedKeys.v13829,
       maskMove385)]⟩,
     ⟨(blockIndex 26), (blockIndex 58), mark26, mark58, template79, [
       (EN.Certificate.SharedKeys.v08925, maskMove170), (EN.Certificate.SharedKeys.v13842,
       maskMove385)]⟩,
     ⟨(blockIndex 26), (blockIndex 59), mark26, mark59, template79, [
       (EN.Certificate.SharedKeys.v08946, maskMove170), (EN.Certificate.SharedKeys.v13884,
       maskMove385)]⟩,
     ⟨(blockIndex 26), (blockIndex 60), mark26, mark60, template79, [
       (EN.Certificate.SharedKeys.v08953, maskMove170), (EN.Certificate.SharedKeys.v13856,
       maskMove385)]⟩,
     ⟨(blockIndex 26), (blockIndex 61), mark26, mark61, template80, [
       (EN.Certificate.SharedKeys.v06821, maskMove176), (EN.Certificate.SharedKeys.v13198,
       maskMove390)]⟩,
     ⟨(blockIndex 26), (blockIndex 62), mark26, mark62, template80, [
       (EN.Certificate.SharedKeys.v06840, maskMove176), (EN.Certificate.SharedKeys.v13223,
       maskMove390)]⟩,
     ⟨(blockIndex 26), (blockIndex 63), mark26, mark63, template80, [
       (EN.Certificate.SharedKeys.v06852, maskMove177), (EN.Certificate.SharedKeys.v13229,
       maskMove391)]⟩,
     ⟨(blockIndex 26), (blockIndex 64), mark26, mark64, template80, [
       (EN.Certificate.SharedKeys.v06814, maskMove177), (EN.Certificate.SharedKeys.v13191,
       maskMove391)]⟩,
     ⟨(blockIndex 26), (blockIndex 65), mark26, mark65, template80, [
       (EN.Certificate.SharedKeys.v06820, maskMove177), (EN.Certificate.SharedKeys.v13197,
       maskMove391)]⟩,
     ⟨(blockIndex 26), (blockIndex 66), mark26, mark66, template80, [
       (EN.Certificate.SharedKeys.v06827, maskMove177), (EN.Certificate.SharedKeys.v13147,
       maskMove391)]⟩,
     ⟨(blockIndex 26), (blockIndex 67), mark26, mark67, template80, [
       (EN.Certificate.SharedKeys.v06839, maskMove177), (EN.Certificate.SharedKeys.v13222,
       maskMove391)]⟩,
     ⟨(blockIndex 26), (blockIndex 68), mark26, mark68, template80, [
       (EN.Certificate.SharedKeys.v06846, maskMove177), (EN.Certificate.SharedKeys.v13210,
       maskMove391)]⟩,
     ⟨(blockIndex 26), (blockIndex 69), mark26, mark69, template81, [
       (EN.Certificate.SharedKeys.v09367, maskMove182), (EN.Certificate.SharedKeys.v14112,
       maskMove395)]⟩,
     ⟨(blockIndex 26), (blockIndex 70), mark26, mark70, template81, [
       (EN.Certificate.SharedKeys.v09385, maskMove182), (EN.Certificate.SharedKeys.v14153,
       maskMove395)]⟩,
     ⟨(blockIndex 26), (blockIndex 71), mark26, mark71, template81, [
       (EN.Certificate.SharedKeys.v09399, maskMove182), (EN.Certificate.SharedKeys.v14167,
       maskMove395)]⟩,
     ⟨(blockIndex 26), (blockIndex 72), mark26, mark72, template81, [
       (EN.Certificate.SharedKeys.v09399, maskMove183), (EN.Certificate.SharedKeys.v14139,
       maskMove395)]⟩,
     ⟨(blockIndex 26), (blockIndex 73), mark26, mark73, template81, [
       (EN.Certificate.SharedKeys.v09361, maskMove182), (EN.Certificate.SharedKeys.v14105,
       maskMove395)]⟩,
     ⟨(blockIndex 26), (blockIndex 74), mark26, mark74, template81, [
       (EN.Certificate.SharedKeys.v09373, maskMove182), (EN.Certificate.SharedKeys.v14118,
       maskMove395)]⟩,
     ⟨(blockIndex 26), (blockIndex 75), mark26, mark75, template81, [
       (EN.Certificate.SharedKeys.v09373, maskMove183), (EN.Certificate.SharedKeys.v14060,
       maskMove395)]⟩,
     ⟨(blockIndex 26), (blockIndex 76), mark26, mark76, template81, [
       (EN.Certificate.SharedKeys.v09392, maskMove182), (EN.Certificate.SharedKeys.v14160,
       maskMove395)]⟩,
     ⟨(blockIndex 26), (blockIndex 77), mark26, mark77, template81, [
       (EN.Certificate.SharedKeys.v09392, maskMove183), (EN.Certificate.SharedKeys.v14132,
       maskMove395)]⟩,
     ⟨(blockIndex 26), (blockIndex 84), mark26, mark84, template93, [
       (EN.Certificate.SharedKeys.v02282, maskMove30)]⟩] (by checked_rfl)

end Representatives1120

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives1152


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 85), mark26, mark85, template92, [
      (EN.Certificate.SharedKeys.v05908, maskMove215), (EN.Certificate.SharedKeys.v13057,
      maskMove423)]⟩,
     ⟨(blockIndex 26), (blockIndex 89), mark26, mark89, template92, [
       (EN.Certificate.SharedKeys.v05927, maskMove215), (EN.Certificate.SharedKeys.v13091,
       maskMove424)]⟩,
     ⟨(blockIndex 26), (blockIndex 90), mark26, mark90, template92, [
       (EN.Certificate.SharedKeys.v05937, maskMove215), (EN.Certificate.SharedKeys.v13077,
       maskMove423)]⟩,
     ⟨(blockIndex 26), (blockIndex 91), mark26, mark91, template94, [
       (EN.Certificate.SharedKeys.v08926, maskMove217), (EN.Certificate.SharedKeys.v13843,
       maskMove425)]⟩,
     ⟨(blockIndex 26), (blockIndex 92), mark26, mark92, template94, [
       (EN.Certificate.SharedKeys.v08993, maskMove217), (EN.Certificate.SharedKeys.v13930,
       maskMove425)]⟩,
     ⟨(blockIndex 26), (blockIndex 93), mark26, mark93, template94, [
       (EN.Certificate.SharedKeys.v08986, maskMove218), (EN.Certificate.SharedKeys.v13923,
       maskMove426)]⟩,
     ⟨(blockIndex 26), (blockIndex 94), mark26, mark94, template94, [
       (EN.Certificate.SharedKeys.v09000, maskMove217), (EN.Certificate.SharedKeys.v13911,
       maskMove425)]⟩,
     ⟨(blockIndex 26), (blockIndex 95), mark26, mark95, template94, [
       (EN.Certificate.SharedKeys.v08974, maskMove218), (EN.Certificate.SharedKeys.v13898,
       maskMove426)]⟩,
     ⟨(blockIndex 26), (blockIndex 96), mark26, mark96, template94, [
       (EN.Certificate.SharedKeys.v08925, maskMove218), (EN.Certificate.SharedKeys.v13842,
       maskMove426)]⟩,
     ⟨(blockIndex 26), (blockIndex 97), mark26, mark97, template94, [
       (EN.Certificate.SharedKeys.v08992, maskMove218), (EN.Certificate.SharedKeys.v13929,
       maskMove426)]⟩,
     ⟨(blockIndex 26), (blockIndex 98), mark26, mark98, template94, [
       (EN.Certificate.SharedKeys.v08999, maskMove218), (EN.Certificate.SharedKeys.v13910,
       maskMove426)]⟩,
     ⟨(blockIndex 26), (blockIndex 99), mark26, mark99, template95, [
       (EN.Certificate.SharedKeys.v06865, maskMove227), (EN.Certificate.SharedKeys.v13242,
       maskMove434)]⟩,
     ⟨(blockIndex 26), (blockIndex 100), mark26, mark100, template95, [
       (EN.Certificate.SharedKeys.v06906, maskMove227), (EN.Certificate.SharedKeys.v13283,
       maskMove434)]⟩,
     ⟨(blockIndex 26), (blockIndex 101), mark26, mark101, template95, [
       (EN.Certificate.SharedKeys.v06892, maskMove227), (EN.Certificate.SharedKeys.v13276,
       maskMove434)]⟩,
     ⟨(blockIndex 26), (blockIndex 102), mark26, mark102, template95, [
       (EN.Certificate.SharedKeys.v06858, maskMove227), (EN.Certificate.SharedKeys.v13235,
       maskMove434)]⟩,
     ⟨(blockIndex 26), (blockIndex 103), mark26, mark103, template95, [
       (EN.Certificate.SharedKeys.v06820, maskMove227), (EN.Certificate.SharedKeys.v13197,
       maskMove434)]⟩,
     ⟨(blockIndex 26), (blockIndex 104), mark26, mark104, template95, [
       (EN.Certificate.SharedKeys.v06871, maskMove227), (EN.Certificate.SharedKeys.v13153,
       maskMove434)]⟩,
     ⟨(blockIndex 26), (blockIndex 105), mark26, mark105, template95, [
       (EN.Certificate.SharedKeys.v06885, maskMove227), (EN.Certificate.SharedKeys.v13269,
       maskMove434)]⟩,
     ⟨(blockIndex 26), (blockIndex 106), mark26, mark106, template95, [
       (EN.Certificate.SharedKeys.v06899, maskMove227), (EN.Certificate.SharedKeys.v13255,
       maskMove434)]⟩,
     ⟨(blockIndex 26), (blockIndex 107), mark26, mark107, template96, [
       (EN.Certificate.SharedKeys.v09374, maskMove230), (EN.Certificate.SharedKeys.v14119,
       maskMove437)]⟩,
     ⟨(blockIndex 26), (blockIndex 108), mark26, mark108, template96, [
       (EN.Certificate.SharedKeys.v09430, maskMove230), (EN.Certificate.SharedKeys.v14206,
       maskMove437)]⟩,
     ⟨(blockIndex 26), (blockIndex 109), mark26, mark109, template96, [
       (EN.Certificate.SharedKeys.v09423, maskMove232), (EN.Certificate.SharedKeys.v14199,
       maskMove438)]⟩,
     ⟨(blockIndex 26), (blockIndex 110), mark26, mark110, template96, [
       (EN.Certificate.SharedKeys.v09437, maskMove230), (EN.Certificate.SharedKeys.v14187,
       maskMove437)]⟩,
     ⟨(blockIndex 26), (blockIndex 111), mark26, mark111, template96, [
       (EN.Certificate.SharedKeys.v09406, maskMove232), (EN.Certificate.SharedKeys.v14174,
       maskMove438)]⟩,
     ⟨(blockIndex 26), (blockIndex 112), mark26, mark112, template96, [
       (EN.Certificate.SharedKeys.v09373, maskMove232), (EN.Certificate.SharedKeys.v14118,
       maskMove438)]⟩,
     ⟨(blockIndex 26), (blockIndex 113), mark26, mark113, template96, [
       (EN.Certificate.SharedKeys.v09411, maskMove232), (EN.Certificate.SharedKeys.v14067,
       maskMove438)]⟩,
     ⟨(blockIndex 26), (blockIndex 114), mark26, mark114, template96, [
       (EN.Certificate.SharedKeys.v09429, maskMove232), (EN.Certificate.SharedKeys.v14205,
       maskMove438)]⟩,
     ⟨(blockIndex 26), (blockIndex 115), mark26, mark115, template96, [
       (EN.Certificate.SharedKeys.v09436, maskMove232), (EN.Certificate.SharedKeys.v14186,
       maskMove438)]⟩,
     ⟨(blockIndex 26), (blockIndex 116), mark26, mark116, template82, [
       (EN.Certificate.SharedKeys.v08924, maskMove247), (EN.Certificate.SharedKeys.v13841,
       maskMove464)]⟩,
     ⟨(blockIndex 26), (blockIndex 117), mark26, mark117, template82, [
       (EN.Certificate.SharedKeys.v08945, maskMove247), (EN.Certificate.SharedKeys.v13883,
       maskMove464)]⟩,
     ⟨(blockIndex 26), (blockIndex 118), mark26, mark118, template82, [
       (EN.Certificate.SharedKeys.v08959, maskMove247), (EN.Certificate.SharedKeys.v13890,
       maskMove464)]⟩,
     ⟨(blockIndex 26), (blockIndex 119), mark26, mark119, template82, [
       (EN.Certificate.SharedKeys.v08911, maskMove247), (EN.Certificate.SharedKeys.v13828,
       maskMove464)]⟩] (by checked_rfl)

end Representatives1152

namespace Representatives1184


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 120), mark26, mark120, template82, [
      (EN.Certificate.SharedKeys.v08918, maskMove247), (EN.Certificate.SharedKeys.v13835,
      maskMove464)]⟩,
     ⟨(blockIndex 26), (blockIndex 121), mark26, mark121, template82, [
       (EN.Certificate.SharedKeys.v08938, maskMove247), (EN.Certificate.SharedKeys.v13876,
       maskMove464)]⟩,
     ⟨(blockIndex 26), (blockIndex 122), mark26, mark122, template82, [
       (EN.Certificate.SharedKeys.v08952, maskMove247), (EN.Certificate.SharedKeys.v13855,
       maskMove464)]⟩,
     ⟨(blockIndex 26), (blockIndex 123), mark26, mark123, template82, [
       (EN.Certificate.SharedKeys.v08966, maskMove247), (EN.Certificate.SharedKeys.v13862,
       maskMove464)]⟩,
     ⟨(blockIndex 26), (blockIndex 124), mark26, mark124, template83, [
       (EN.Certificate.SharedKeys.v12147, maskMove255), (EN.Certificate.SharedKeys.v14336,
       maskMove473)]⟩,
     ⟨(blockIndex 26), (blockIndex 125), mark26, mark125, template83, [
       (EN.Certificate.SharedKeys.v12159, maskMove255), (EN.Certificate.SharedKeys.v14364,
       maskMove473)]⟩,
     ⟨(blockIndex 26), (blockIndex 126), mark26, mark126, template83, [
       (EN.Certificate.SharedKeys.v12171, maskMove256), (EN.Certificate.SharedKeys.v14370,
       maskMove475)]⟩,
     ⟨(blockIndex 26), (blockIndex 127), mark26, mark127, template83, [
       (EN.Certificate.SharedKeys.v12178, maskMove255), (EN.Certificate.SharedKeys.v14353,
       maskMove473)]⟩,
     ⟨(blockIndex 26), (blockIndex 128), mark26, mark128, template83, [
       (EN.Certificate.SharedKeys.v12140, maskMove256), (EN.Certificate.SharedKeys.v14329,
       maskMove475)]⟩,
     ⟨(blockIndex 26), (blockIndex 129), mark26, mark129, template83, [
       (EN.Certificate.SharedKeys.v12146, maskMove257), (EN.Certificate.SharedKeys.v14335,
       maskMove476)]⟩,
     ⟨(blockIndex 26), (blockIndex 130), mark26, mark130, template83, [
       (EN.Certificate.SharedKeys.v12158, maskMove256), (EN.Certificate.SharedKeys.v14363,
       maskMove475)]⟩,
     ⟨(blockIndex 26), (blockIndex 131), mark26, mark131, template83, [
       (EN.Certificate.SharedKeys.v12165, maskMove256), (EN.Certificate.SharedKeys.v14347,
       maskMove475)]⟩,
     ⟨(blockIndex 26), (blockIndex 132), mark26, mark132, template83, [
       (EN.Certificate.SharedKeys.v12177, maskMove256), (EN.Certificate.SharedKeys.v14352,
       maskMove475)]⟩,
     ⟨(blockIndex 26), (blockIndex 133), mark26, mark133, template84, [
       (EN.Certificate.SharedKeys.v09372, maskMove267), (EN.Certificate.SharedKeys.v14117,
       maskMove492)]⟩,
     ⟨(blockIndex 26), (blockIndex 134), mark26, mark134, template84, [
       (EN.Certificate.SharedKeys.v09391, maskMove267), (EN.Certificate.SharedKeys.v14159,
       maskMove492)]⟩,
     ⟨(blockIndex 26), (blockIndex 135), mark26, mark135, template84, [
       (EN.Certificate.SharedKeys.v09398, maskMove267), (EN.Certificate.SharedKeys.v14166,
       maskMove492)]⟩,
     ⟨(blockIndex 26), (blockIndex 136), mark26, mark136, template84, [
       (EN.Certificate.SharedKeys.v09360, maskMove269), (EN.Certificate.SharedKeys.v14104,
       maskMove492)]⟩,
     ⟨(blockIndex 26), (blockIndex 137), mark26, mark137, template84, [
       (EN.Certificate.SharedKeys.v09366, maskMove269), (EN.Certificate.SharedKeys.v14111,
       maskMove492)]⟩,
     ⟨(blockIndex 26), (blockIndex 138), mark26, mark138, template84, [
       (EN.Certificate.SharedKeys.v09371, maskMove269), (EN.Certificate.SharedKeys.v14059,
       maskMove492)]⟩,
     ⟨(blockIndex 26), (blockIndex 139), mark26, mark139, template84, [
       (EN.Certificate.SharedKeys.v09384, maskMove269), (EN.Certificate.SharedKeys.v14152,
       maskMove492)]⟩,
     ⟨(blockIndex 26), (blockIndex 140), mark26, mark140, template84, [
       (EN.Certificate.SharedKeys.v09390, maskMove269), (EN.Certificate.SharedKeys.v14131,
       maskMove492)]⟩,
     ⟨(blockIndex 26), (blockIndex 141), mark26, mark141, template84, [
       (EN.Certificate.SharedKeys.v09397, maskMove269), (EN.Certificate.SharedKeys.v14138,
       maskMove492)]⟩,
     ⟨(blockIndex 26), (blockIndex 142), mark26, mark142, template85, [
       (EN.Certificate.SharedKeys.v12243, maskMove276), (EN.Certificate.SharedKeys.v14428,
       maskMove500)]⟩,
     ⟨(blockIndex 26), (blockIndex 143), mark26, mark143, template85, [
       (EN.Certificate.SharedKeys.v12253, maskMove276), (EN.Certificate.SharedKeys.v14456,
       maskMove500)]⟩,
     ⟨(blockIndex 26), (blockIndex 144), mark26, mark144, template85, [
       (EN.Certificate.SharedKeys.v12259, maskMove278), (EN.Certificate.SharedKeys.v14462,
       maskMove502)]⟩,
     ⟨(blockIndex 26), (blockIndex 145), mark26, mark145, template85, [
       (EN.Certificate.SharedKeys.v12259, maskMove279), (EN.Certificate.SharedKeys.v14445,
       maskMove500)]⟩,
     ⟨(blockIndex 26), (blockIndex 146), mark26, mark146, template85, [
       (EN.Certificate.SharedKeys.v12237, maskMove283), (EN.Certificate.SharedKeys.v14421,
       maskMove502)]⟩,
     ⟨(blockIndex 26), (blockIndex 147), mark26, mark147, template85, [
       (EN.Certificate.SharedKeys.v12242, maskMove284), (EN.Certificate.SharedKeys.v14427,
       maskMove503)]⟩,
     ⟨(blockIndex 26), (blockIndex 148), mark26, mark148, template85, [
       (EN.Certificate.SharedKeys.v12242, maskMove285), (EN.Certificate.SharedKeys.v14405,
       maskMove502)]⟩,
     ⟨(blockIndex 26), (blockIndex 149), mark26, mark149, template85, [
       (EN.Certificate.SharedKeys.v12252, maskMove282), (EN.Certificate.SharedKeys.v14455,
       maskMove502)]⟩,
     ⟨(blockIndex 26), (blockIndex 150), mark26, mark150, template85, [
       (EN.Certificate.SharedKeys.v12252, maskMove283), (EN.Certificate.SharedKeys.v14439,
       maskMove502)]⟩,
     ⟨(blockIndex 26), (blockIndex 151), mark26, mark151, template85, [
       (EN.Certificate.SharedKeys.v12258, maskMove283), (EN.Certificate.SharedKeys.v14444,
       maskMove502)]⟩] (by checked_rfl)

end Representatives1184

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives1216


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 152), mark26, mark152, template86, [
      (EN.Certificate.SharedKeys.v02298, maskMove30)]⟩,
     ⟨(blockIndex 26), (blockIndex 153), mark26, mark153, template86, [
       (EN.Certificate.SharedKeys.v02330, maskMove30)]⟩,
     ⟨(blockIndex 26), (blockIndex 154), mark26, mark154, template86, [
       (EN.Certificate.SharedKeys.v02348, maskMove32)]⟩,
     ⟨(blockIndex 26), (blockIndex 155), mark26, mark155, template86, [
       (EN.Certificate.SharedKeys.v02279, maskMove32)]⟩,
     ⟨(blockIndex 26), (blockIndex 156), mark26, mark156, template86, [
       (EN.Certificate.SharedKeys.v02295, maskMove33)]⟩,
     ⟨(blockIndex 26), (blockIndex 157), mark26, mark157, template86, [
       (EN.Certificate.SharedKeys.v02327, maskMove32)]⟩,
     ⟨(blockIndex 29), (blockIndex 29), mark29, mark29, template74, [
       (EN.Certificate.SharedKeys.v04676, maskMove153), (EN.Certificate.SharedKeys.v12458,
       maskMove364)]⟩,
     ⟨(blockIndex 29), (blockIndex 30), mark29, mark30, template75, [
       (EN.Certificate.SharedKeys.v02385, maskMove33)]⟩,
     ⟨(blockIndex 29), (blockIndex 31), mark29, mark31, template74, [
       (EN.Certificate.SharedKeys.v04681, maskMove153), (EN.Certificate.SharedKeys.v12467,
       maskMove364)]⟩,
     ⟨(blockIndex 29), (blockIndex 32), mark29, mark32, template76, [
       (EN.Certificate.SharedKeys.v06834, maskMove154), (EN.Certificate.SharedKeys.v13205,
       maskMove365)]⟩,
     ⟨(blockIndex 29), (blockIndex 33), mark29, mark33, template76, [
       (EN.Certificate.SharedKeys.v06952, maskMove154), (EN.Certificate.SharedKeys.v13310,
       maskMove365)]⟩,
     ⟨(blockIndex 29), (blockIndex 35), mark29, mark35, template76, [
       (EN.Certificate.SharedKeys.v06958, maskMove154), (EN.Certificate.SharedKeys.v13297,
       maskMove365)]⟩,
     ⟨(blockIndex 29), (blockIndex 36), mark29, mark36, template76, [
       (EN.Certificate.SharedKeys.v06880, maskMove154), (EN.Certificate.SharedKeys.v13250,
       maskMove365)]⟩,
     ⟨(blockIndex 29), (blockIndex 38), mark29, mark38, template76, [
       (EN.Certificate.SharedKeys.v06920, maskMove154), (EN.Certificate.SharedKeys.v13161,
       maskMove365)]⟩,
     ⟨(blockIndex 29), (blockIndex 39), mark29, mark39, template76, [
       (EN.Certificate.SharedKeys.v06964, maskMove154), (EN.Certificate.SharedKeys.v13316,
       maskMove365)]⟩,
     ⟨(blockIndex 29), (blockIndex 48), mark29, mark48, template77, [
       (EN.Certificate.SharedKeys.v02314, maskMove31)]⟩,
     ⟨(blockIndex 29), (blockIndex 49), mark29, mark49, template78, [
       (EN.Certificate.SharedKeys.v05921, maskMove167), (EN.Certificate.SharedKeys.v13070,
       maskMove382)]⟩,
     ⟨(blockIndex 29), (blockIndex 52), mark29, mark52, template78, [
       (EN.Certificate.SharedKeys.v05956, maskMove167), (EN.Certificate.SharedKeys.v13113,
       maskMove383)]⟩,
     ⟨(blockIndex 29), (blockIndex 53), mark29, mark53, template79, [
       (EN.Certificate.SharedKeys.v08933, maskMove169), (EN.Certificate.SharedKeys.v13850,
       maskMove384)]⟩,
     ⟨(blockIndex 29), (blockIndex 54), mark29, mark54, template79, [
       (EN.Certificate.SharedKeys.v09012, maskMove170), (EN.Certificate.SharedKeys.v13955,
       maskMove385)]⟩,
     ⟨(blockIndex 29), (blockIndex 55), mark29, mark55, template79, [
       (EN.Certificate.SharedKeys.v09019, maskMove169), (EN.Certificate.SharedKeys.v13962,
       maskMove384)]⟩,
     ⟨(blockIndex 29), (blockIndex 56), mark29, mark56, template79, [
       (EN.Certificate.SharedKeys.v09026, maskMove169), (EN.Certificate.SharedKeys.v13943,
       maskMove384)]⟩,
     ⟨(blockIndex 29), (blockIndex 57), mark29, mark57, template79, [
       (EN.Certificate.SharedKeys.v08932, maskMove170), (EN.Certificate.SharedKeys.v13849,
       maskMove385)]⟩,
     ⟨(blockIndex 29), (blockIndex 58), mark29, mark58, template79, [
       (EN.Certificate.SharedKeys.v08980, maskMove170), (EN.Certificate.SharedKeys.v13904,
       maskMove385)]⟩,
     ⟨(blockIndex 29), (blockIndex 59), mark29, mark59, template79, [
       (EN.Certificate.SharedKeys.v09018, maskMove170), (EN.Certificate.SharedKeys.v13961,
       maskMove385)]⟩,
     ⟨(blockIndex 29), (blockIndex 60), mark29, mark60, template79, [
       (EN.Certificate.SharedKeys.v09025, maskMove170), (EN.Certificate.SharedKeys.v13942,
       maskMove385)]⟩,
     ⟨(blockIndex 29), (blockIndex 61), mark29, mark61, template80, [
       (EN.Certificate.SharedKeys.v06879, maskMove176), (EN.Certificate.SharedKeys.v13249,
       maskMove390)]⟩,
     ⟨(blockIndex 29), (blockIndex 62), mark29, mark62, template80, [
       (EN.Certificate.SharedKeys.v06951, maskMove176), (EN.Certificate.SharedKeys.v13309,
       maskMove390)]⟩,
     ⟨(blockIndex 29), (blockIndex 63), mark29, mark63, template80, [
       (EN.Certificate.SharedKeys.v06963, maskMove177), (EN.Certificate.SharedKeys.v13315,
       maskMove391)]⟩,
     ⟨(blockIndex 29), (blockIndex 64), mark29, mark64, template80, [
       (EN.Certificate.SharedKeys.v06833, maskMove177), (EN.Certificate.SharedKeys.v13204,
       maskMove391)]⟩,
     ⟨(blockIndex 29), (blockIndex 65), mark29, mark65, template80, [
       (EN.Certificate.SharedKeys.v06878, maskMove177), (EN.Certificate.SharedKeys.v13248,
       maskMove391)]⟩,
     ⟨(blockIndex 29), (blockIndex 66), mark29, mark66, template80, [
       (EN.Certificate.SharedKeys.v06919, maskMove177), (EN.Certificate.SharedKeys.v13160,
       maskMove391)]⟩] (by checked_rfl)

end Representatives1216

namespace Representatives1248


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 67), mark29, mark67, template80, [
      (EN.Certificate.SharedKeys.v06950, maskMove177), (EN.Certificate.SharedKeys.v13308,
      maskMove391)]⟩,
     ⟨(blockIndex 29), (blockIndex 68), mark29, mark68, template80, [
       (EN.Certificate.SharedKeys.v06957, maskMove177), (EN.Certificate.SharedKeys.v13296,
       maskMove391)]⟩,
     ⟨(blockIndex 29), (blockIndex 69), mark29, mark69, template81, [
       (EN.Certificate.SharedKeys.v09380, maskMove180), (EN.Certificate.SharedKeys.v14126,
       maskMove394)]⟩,
     ⟨(blockIndex 29), (blockIndex 70), mark29, mark70, template81, [
       (EN.Certificate.SharedKeys.v09447, maskMove182), (EN.Certificate.SharedKeys.v14231,
       maskMove395)]⟩,
     ⟨(blockIndex 29), (blockIndex 71), mark29, mark71, template81, [
       (EN.Certificate.SharedKeys.v09454, maskMove180), (EN.Certificate.SharedKeys.v14238,
       maskMove394)]⟩,
     ⟨(blockIndex 29), (blockIndex 72), mark29, mark72, template81, [
       (EN.Certificate.SharedKeys.v09454, maskMove181), (EN.Certificate.SharedKeys.v14219,
       maskMove394)]⟩,
     ⟨(blockIndex 29), (blockIndex 73), mark29, mark73, template81, [
       (EN.Certificate.SharedKeys.v09379, maskMove182), (EN.Certificate.SharedKeys.v14125,
       maskMove395)]⟩,
     ⟨(blockIndex 29), (blockIndex 74), mark29, mark74, template81, [
       (EN.Certificate.SharedKeys.v09417, maskMove182), (EN.Certificate.SharedKeys.v14180,
       maskMove395)]⟩,
     ⟨(blockIndex 29), (blockIndex 75), mark29, mark75, template81, [
       (EN.Certificate.SharedKeys.v09417, maskMove183), (EN.Certificate.SharedKeys.v14073,
       maskMove395)]⟩,
     ⟨(blockIndex 29), (blockIndex 76), mark29, mark76, template81, [
       (EN.Certificate.SharedKeys.v09453, maskMove182), (EN.Certificate.SharedKeys.v14237,
       maskMove395)]⟩,
     ⟨(blockIndex 29), (blockIndex 77), mark29, mark77, template81, [
       (EN.Certificate.SharedKeys.v09453, maskMove183), (EN.Certificate.SharedKeys.v14218,
       maskMove395)]⟩,
     ⟨(blockIndex 29), (blockIndex 116), mark29, mark116, template82, [
       (EN.Certificate.SharedKeys.v08979, maskMove247), (EN.Certificate.SharedKeys.v13903,
       maskMove464)]⟩,
     ⟨(blockIndex 29), (blockIndex 117), mark29, mark117, template82, [
       (EN.Certificate.SharedKeys.v09017, maskMove247), (EN.Certificate.SharedKeys.v13960,
       maskMove464)]⟩,
     ⟨(blockIndex 29), (blockIndex 119), mark29, mark119, template82, [
       (EN.Certificate.SharedKeys.v08931, maskMove247), (EN.Certificate.SharedKeys.v13848,
       maskMove464)]⟩,
     ⟨(blockIndex 29), (blockIndex 121), mark29, mark121, template82, [
       (EN.Certificate.SharedKeys.v09011, maskMove247), (EN.Certificate.SharedKeys.v13954,
       maskMove464)]⟩,
     ⟨(blockIndex 29), (blockIndex 122), mark29, mark122, template82, [
       (EN.Certificate.SharedKeys.v09024, maskMove247), (EN.Certificate.SharedKeys.v13941,
       maskMove464)]⟩,
     ⟨(blockIndex 29), (blockIndex 124), mark29, mark124, template83, [
       (EN.Certificate.SharedKeys.v12153, maskMove254), (EN.Certificate.SharedKeys.v14342,
       maskMove471)]⟩,
     ⟨(blockIndex 29), (blockIndex 125), mark29, mark125, template83, [
       (EN.Certificate.SharedKeys.v12190, maskMove255), (EN.Certificate.SharedKeys.v14386,
       maskMove473)]⟩,
     ⟨(blockIndex 29), (blockIndex 127), mark29, mark127, template83, [
       (EN.Certificate.SharedKeys.v12196, maskMove254), (EN.Certificate.SharedKeys.v14358,
       maskMove472)]⟩,
     ⟨(blockIndex 29), (blockIndex 128), mark29, mark128, template83, [
       (EN.Certificate.SharedKeys.v12152, maskMove256), (EN.Certificate.SharedKeys.v14341,
       maskMove475)]⟩,
     ⟨(blockIndex 29), (blockIndex 130), mark29, mark130, template83, [
       (EN.Certificate.SharedKeys.v12189, maskMove257), (EN.Certificate.SharedKeys.v14385,
       maskMove476)]⟩,
     ⟨(blockIndex 29), (blockIndex 131), mark29, mark131, template83, [
       (EN.Certificate.SharedKeys.v12195, maskMove256), (EN.Certificate.SharedKeys.v14357,
       maskMove477)]⟩,
     ⟨(blockIndex 29), (blockIndex 133), mark29, mark133, template84, [
       (EN.Certificate.SharedKeys.v09416, maskMove267), (EN.Certificate.SharedKeys.v14179,
       maskMove492)]⟩,
     ⟨(blockIndex 29), (blockIndex 134), mark29, mark134, template84, [
       (EN.Certificate.SharedKeys.v09452, maskMove267), (EN.Certificate.SharedKeys.v14236,
       maskMove492)]⟩,
     ⟨(blockIndex 29), (blockIndex 136), mark29, mark136, template84, [
       (EN.Certificate.SharedKeys.v09378, maskMove269), (EN.Certificate.SharedKeys.v14124,
       maskMove492)]⟩,
     ⟨(blockIndex 29), (blockIndex 138), mark29, mark138, template84, [
       (EN.Certificate.SharedKeys.v09415, maskMove269), (EN.Certificate.SharedKeys.v14072,
       maskMove492)]⟩,
     ⟨(blockIndex 29), (blockIndex 139), mark29, mark139, template84, [
       (EN.Certificate.SharedKeys.v09446, maskMove269), (EN.Certificate.SharedKeys.v14230,
       maskMove492)]⟩,
     ⟨(blockIndex 29), (blockIndex 140), mark29, mark140, template84, [
       (EN.Certificate.SharedKeys.v09451, maskMove269), (EN.Certificate.SharedKeys.v14217,
       maskMove492)]⟩,
     ⟨(blockIndex 29), (blockIndex 142), mark29, mark142, template85, [
       (EN.Certificate.SharedKeys.v12248, maskMove273), (EN.Certificate.SharedKeys.v14434,
       maskMove498)]⟩,
     ⟨(blockIndex 29), (blockIndex 143), mark29, mark143, template85, [
       (EN.Certificate.SharedKeys.v12269, maskMove276), (EN.Certificate.SharedKeys.v14478,
       maskMove500)]⟩,
     ⟨(blockIndex 29), (blockIndex 145), mark29, mark145, template85, [
       (EN.Certificate.SharedKeys.v12269, maskMove277), (EN.Certificate.SharedKeys.v14450,
       maskMove499)]⟩,
     ⟨(blockIndex 29), (blockIndex 146), mark29, mark146, template85, [
       (EN.Certificate.SharedKeys.v12247, maskMove283), (EN.Certificate.SharedKeys.v14433,
       maskMove502)]⟩] (by checked_rfl)

end Representatives1248

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives1280


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 148), mark29, mark148, template85, [
      (EN.Certificate.SharedKeys.v12247, maskMove285), (EN.Certificate.SharedKeys.v14411,
      maskMove503)]⟩,
     ⟨(blockIndex 29), (blockIndex 149), mark29, mark149, template85, [
       (EN.Certificate.SharedKeys.v12268, maskMove284), (EN.Certificate.SharedKeys.v14477,
       maskMove503)]⟩,
     ⟨(blockIndex 29), (blockIndex 150), mark29, mark150, template85, [
       (EN.Certificate.SharedKeys.v12268, maskMove285), (EN.Certificate.SharedKeys.v14449,
       maskMove504)]⟩,
     ⟨(blockIndex 29), (blockIndex 152), mark29, mark152, template86, [
       (EN.Certificate.SharedKeys.v02315, maskMove28)]⟩,
     ⟨(blockIndex 29), (blockIndex 153), mark29, mark153, template86, [
       (EN.Certificate.SharedKeys.v02378, maskMove30)]⟩,
     ⟨(blockIndex 29), (blockIndex 155), mark29, mark155, template86, [
       (EN.Certificate.SharedKeys.v02311, maskMove32)]⟩,
     ⟨(blockIndex 29), (blockIndex 157), mark29, mark157, template86, [
       (EN.Certificate.SharedKeys.v02375, maskMove33)]⟩,
     ⟨(blockIndex 30), (blockIndex 30), mark30, mark30, template61, [
       (EN.Certificate.SharedKeys.v00682, maskMove14)]⟩,
     ⟨(blockIndex 30), (blockIndex 31), mark30, mark31, template62, [
       (EN.Certificate.SharedKeys.v02401, maskMove33)]⟩,
     ⟨(blockIndex 30), (blockIndex 32), mark30, mark32, template63, [
       (EN.Certificate.SharedKeys.v03334, maskMove34)]⟩,
     ⟨(blockIndex 30), (blockIndex 33), mark30, mark33, template63, [
       (EN.Certificate.SharedKeys.v03462, maskMove34)]⟩,
     ⟨(blockIndex 30), (blockIndex 35), mark30, mark35, template63, [
       (EN.Certificate.SharedKeys.v03506, maskMove34)]⟩,
     ⟨(blockIndex 30), (blockIndex 36), mark30, mark36, template63, [
       (EN.Certificate.SharedKeys.v03462, maskMove36)]⟩,
     ⟨(blockIndex 30), (blockIndex 38), mark30, mark38, template63, [
       (EN.Certificate.SharedKeys.v03506, maskMove36)]⟩,
     ⟨(blockIndex 30), (blockIndex 39), mark30, mark39, template63, [
       (EN.Certificate.SharedKeys.v03519, maskMove34)]⟩,
     ⟨(blockIndex 30), (blockIndex 48), mark30, mark48, template64, [
       (EN.Certificate.SharedKeys.v00704, maskMove19)]⟩,
     ⟨(blockIndex 30), (blockIndex 49), mark30, mark49, template65, [
       (EN.Certificate.SharedKeys.v02332, maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 53), mark30, mark53, template66, [
       (EN.Certificate.SharedKeys.v03418, maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 54), mark30, mark54, template66, [
       (EN.Certificate.SharedKeys.v03298, maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 55), mark30, mark55, template66, [
       (EN.Certificate.SharedKeys.v03405, maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 56), mark30, mark56, template66, [
       (EN.Certificate.SharedKeys.v03434, maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 57), mark30, mark57, template66, [
       (EN.Certificate.SharedKeys.v03365, maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 58), mark30, mark58, template66, [
       (EN.Certificate.SharedKeys.v03455, maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 59), mark30, mark59, template66, [
       (EN.Certificate.SharedKeys.v03347, maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 60), mark30, mark60, template66, [
       (EN.Certificate.SharedKeys.v03384, maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 61), mark30, mark61, template67, [
       (EN.Certificate.SharedKeys.v03418, maskMove51)]⟩,
     ⟨(blockIndex 30), (blockIndex 62), mark30, mark62, template67, [
       (EN.Certificate.SharedKeys.v03365, maskMove51)]⟩,
     ⟨(blockIndex 30), (blockIndex 63), mark30, mark63, template67, [
       (EN.Certificate.SharedKeys.v03455, maskMove51)]⟩,
     ⟨(blockIndex 30), (blockIndex 64), mark30, mark64, template67, [
       (EN.Certificate.SharedKeys.v03298, maskMove51)]⟩,
     ⟨(blockIndex 30), (blockIndex 65), mark30, mark65, template67, [
       (EN.Certificate.SharedKeys.v03405, maskMove51)]⟩,
     ⟨(blockIndex 30), (blockIndex 66), mark30, mark66, template67, [
       (EN.Certificate.SharedKeys.v03434, maskMove51)]⟩,
     ⟨(blockIndex 30), (blockIndex 67), mark30, mark67, template67, [
       (EN.Certificate.SharedKeys.v03347, maskMove51)]⟩] (by checked_rfl)

end Representatives1280

namespace Representatives1312


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 68), mark30, mark68, template67, [
      (EN.Certificate.SharedKeys.v03384, maskMove51)]⟩,
     ⟨(blockIndex 30), (blockIndex 69), mark30, mark69, template68, [
       (EN.Certificate.SharedKeys.v03701, maskMove52)]⟩,
     ⟨(blockIndex 30), (blockIndex 70), mark30, mark70, template68, [
       (EN.Certificate.SharedKeys.v03678, maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 71), mark30, mark71, template68, [
       (EN.Certificate.SharedKeys.v03743, maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 72), mark30, mark72, template68, [
       (EN.Certificate.SharedKeys.v03756, maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 73), mark30, mark73, template68, [
       (EN.Certificate.SharedKeys.v03678, maskMove62)]⟩,
     ⟨(blockIndex 30), (blockIndex 74), mark30, mark74, template68, [
       (EN.Certificate.SharedKeys.v03743, maskMove62)]⟩,
     ⟨(blockIndex 30), (blockIndex 75), mark30, mark75, template68, [
       (EN.Certificate.SharedKeys.v03756, maskMove62)]⟩,
     ⟨(blockIndex 30), (blockIndex 76), mark30, mark76, template68, [
       (EN.Certificate.SharedKeys.v03712, maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 77), mark30, mark77, template68, [
       (EN.Certificate.SharedKeys.v03725, maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 116), mark30, mark116, template69, [
       (EN.Certificate.SharedKeys.v03329, maskMove86)]⟩,
     ⟨(blockIndex 30), (blockIndex 117), mark30, mark117, template69, [
       (EN.Certificate.SharedKeys.v03294, maskMove86)]⟩,
     ⟨(blockIndex 30), (blockIndex 119), mark30, mark119, template69, [
       (EN.Certificate.SharedKeys.v03294, maskMove87)]⟩,
     ⟨(blockIndex 30), (blockIndex 121), mark30, mark121, template69, [
       (EN.Certificate.SharedKeys.v03280, maskMove86)]⟩,
     ⟨(blockIndex 30), (blockIndex 122), mark30, mark122, template69, [
       (EN.Certificate.SharedKeys.v03313, maskMove86)]⟩,
     ⟨(blockIndex 30), (blockIndex 124), mark30, mark124, template70, [
       (EN.Certificate.SharedKeys.v03694, maskMove94)]⟩,
     ⟨(blockIndex 30), (blockIndex 125), mark30, mark125, template70, [
       (EN.Certificate.SharedKeys.v03658, maskMove95)]⟩,
     ⟨(blockIndex 30), (blockIndex 127), mark30, mark127, template70, [
       (EN.Certificate.SharedKeys.v03693, maskMove96)]⟩,
     ⟨(blockIndex 30), (blockIndex 128), mark30, mark128, template70, [
       (EN.Certificate.SharedKeys.v03673, maskMove93)]⟩,
     ⟨(blockIndex 30), (blockIndex 130), mark30, mark130, template70, [
       (EN.Certificate.SharedKeys.v03646, maskMove96)]⟩,
     ⟨(blockIndex 30), (blockIndex 131), mark30, mark131, template70, [
       (EN.Certificate.SharedKeys.v03672, maskMove95)]⟩,
     ⟨(blockIndex 30), (blockIndex 133), mark30, mark133, template71, [
       (EN.Certificate.SharedKeys.v03694, maskMove101)]⟩,
     ⟨(blockIndex 30), (blockIndex 134), mark30, mark134, template71, [
       (EN.Certificate.SharedKeys.v03673, maskMove100)]⟩,
     ⟨(blockIndex 30), (blockIndex 136), mark30, mark136, template71, [
       (EN.Certificate.SharedKeys.v03658, maskMove104)]⟩,
     ⟨(blockIndex 30), (blockIndex 138), mark30, mark138, template71, [
       (EN.Certificate.SharedKeys.v03693, maskMove105)]⟩,
     ⟨(blockIndex 30), (blockIndex 139), mark30, mark139, template71, [
       (EN.Certificate.SharedKeys.v03646, maskMove105)]⟩,
     ⟨(blockIndex 30), (blockIndex 140), mark30, mark140, template71, [
       (EN.Certificate.SharedKeys.v03672, maskMove104)]⟩,
     ⟨(blockIndex 30), (blockIndex 142), mark30, mark142, template72, [
       (EN.Certificate.SharedKeys.v03785, maskMove121)]⟩,
     ⟨(blockIndex 30), (blockIndex 143), mark30, mark143, template72, [
       (EN.Certificate.SharedKeys.v03772, maskMove123)]⟩,
     ⟨(blockIndex 30), (blockIndex 145), mark30, mark145, template72, [
       (EN.Certificate.SharedKeys.v03783, maskMove130)]⟩,
     ⟨(blockIndex 30), (blockIndex 146), mark30, mark146, template72, [
       (EN.Certificate.SharedKeys.v03772, maskMove137)]⟩,
     ⟨(blockIndex 30), (blockIndex 148), mark30, mark148, template72, [
       (EN.Certificate.SharedKeys.v03783, maskMove139)]⟩] (by checked_rfl)

end Representatives1312

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives1344


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 149), mark30, mark149, template72, [
      (EN.Certificate.SharedKeys.v03762, maskMove130)]⟩,
     ⟨(blockIndex 30), (blockIndex 150), mark30, mark150, template72, [
       (EN.Certificate.SharedKeys.v03770, maskMove131)]⟩,
     ⟨(blockIndex 30), (blockIndex 152), mark30, mark152, template73, [
       (EN.Certificate.SharedKeys.v00721, maskMove14)]⟩,
     ⟨(blockIndex 30), (blockIndex 153), mark30, mark153, template73, [
       (EN.Certificate.SharedKeys.v00698, maskMove14)]⟩,
     ⟨(blockIndex 30), (blockIndex 155), mark30, mark155, template73, [
       (EN.Certificate.SharedKeys.v00698, maskMove20)]⟩,
     ⟨(blockIndex 30), (blockIndex 157), mark30, mark157, template73, [
       (EN.Certificate.SharedKeys.v00681, maskMove14)]⟩,
     ⟨(blockIndex 31), (blockIndex 31), mark31, mark31, template74, [
       (EN.Certificate.SharedKeys.v04686, maskMove153), (EN.Certificate.SharedKeys.v12508,
       maskMove364)]⟩,
     ⟨(blockIndex 31), (blockIndex 32), mark31, mark32, template76, [
       (EN.Certificate.SharedKeys.v06853, maskMove154), (EN.Certificate.SharedKeys.v13230,
       maskMove365)]⟩,
     ⟨(blockIndex 31), (blockIndex 33), mark31, mark33, template76, [
       (EN.Certificate.SharedKeys.v06991, maskMove154), (EN.Certificate.SharedKeys.v13380,
       maskMove365)]⟩,
     ⟨(blockIndex 31), (blockIndex 35), mark31, mark35, template76, [
       (EN.Certificate.SharedKeys.v07003, maskMove154), (EN.Certificate.SharedKeys.v13341,
       maskMove365)]⟩,
     ⟨(blockIndex 31), (blockIndex 36), mark31, mark36, template76, [
       (EN.Certificate.SharedKeys.v06908, maskMove154), (EN.Certificate.SharedKeys.v13285,
       maskMove365)]⟩,
     ⟨(blockIndex 31), (blockIndex 38), mark31, mark38, template76, [
       (EN.Certificate.SharedKeys.v06939, maskMove154), (EN.Certificate.SharedKeys.v13186,
       maskMove365)]⟩,
     ⟨(blockIndex 31), (blockIndex 39), mark31, mark39, template76, [
       (EN.Certificate.SharedKeys.v07009, maskMove154), (EN.Certificate.SharedKeys.v13386,
       maskMove365)]⟩,
     ⟨(blockIndex 31), (blockIndex 49), mark31, mark49, template78, [
       (EN.Certificate.SharedKeys.v05927, maskMove167), (EN.Certificate.SharedKeys.v13091,
       maskMove383)]⟩,
     ⟨(blockIndex 31), (blockIndex 53), mark31, mark53, template79, [
       (EN.Certificate.SharedKeys.v08961, maskMove169), (EN.Certificate.SharedKeys.v13892,
       maskMove384)]⟩,
     ⟨(blockIndex 31), (blockIndex 54), mark31, mark54, template79, [
       (EN.Certificate.SharedKeys.v09038, maskMove170), (EN.Certificate.SharedKeys.v14034,
       maskMove385)]⟩,
     ⟨(blockIndex 31), (blockIndex 55), mark31, mark55, template79, [
       (EN.Certificate.SharedKeys.v09066, maskMove170), (EN.Certificate.SharedKeys.v14048,
       maskMove385)]⟩,
     ⟨(blockIndex 31), (blockIndex 56), mark31, mark56, template79, [
       (EN.Certificate.SharedKeys.v09072, maskMove170), (EN.Certificate.SharedKeys.v14003,
       maskMove384)]⟩,
     ⟨(blockIndex 31), (blockIndex 57), mark31, mark57, template79, [
       (EN.Certificate.SharedKeys.v08946, maskMove170), (EN.Certificate.SharedKeys.v13884,
       maskMove385)]⟩,
     ⟨(blockIndex 31), (blockIndex 58), mark31, mark58, template79, [
       (EN.Certificate.SharedKeys.v08992, maskMove170), (EN.Certificate.SharedKeys.v13929,
       maskMove385)]⟩,
     ⟨(blockIndex 31), (blockIndex 59), mark31, mark59, template79, [
       (EN.Certificate.SharedKeys.v09052, maskMove170), (EN.Certificate.SharedKeys.v14041,
       maskMove385)]⟩,
     ⟨(blockIndex 31), (blockIndex 60), mark31, mark60, template79, [
       (EN.Certificate.SharedKeys.v09059, maskMove170), (EN.Certificate.SharedKeys.v13995,
       maskMove385)]⟩,
     ⟨(blockIndex 31), (blockIndex 61), mark31, mark61, template80, [
       (EN.Certificate.SharedKeys.v06893, maskMove176), (EN.Certificate.SharedKeys.v13277,
       maskMove390)]⟩,
     ⟨(blockIndex 31), (blockIndex 62), mark31, mark62, template80, [
       (EN.Certificate.SharedKeys.v06976, maskMove177), (EN.Certificate.SharedKeys.v13372,
       maskMove391)]⟩,
     ⟨(blockIndex 31), (blockIndex 63), mark31, mark63, template80, [
       (EN.Certificate.SharedKeys.v06989, maskMove177), (EN.Certificate.SharedKeys.v13378,
       maskMove391)]⟩,
     ⟨(blockIndex 31), (blockIndex 64), mark31, mark64, template80, [
       (EN.Certificate.SharedKeys.v06839, maskMove177), (EN.Certificate.SharedKeys.v13222,
       maskMove391)]⟩,
     ⟨(blockIndex 31), (blockIndex 65), mark31, mark65, template80, [
       (EN.Certificate.SharedKeys.v06885, maskMove177), (EN.Certificate.SharedKeys.v13269,
       maskMove391)]⟩,
     ⟨(blockIndex 31), (blockIndex 66), mark31, mark66, template80, [
       (EN.Certificate.SharedKeys.v06925, maskMove177), (EN.Certificate.SharedKeys.v13178,
       maskMove391)]⟩,
     ⟨(blockIndex 31), (blockIndex 67), mark31, mark67, template80, [
       (EN.Certificate.SharedKeys.v06969, maskMove177), (EN.Certificate.SharedKeys.v13365,
       maskMove391)]⟩,
     ⟨(blockIndex 31), (blockIndex 68), mark31, mark68, template80, [
       (EN.Certificate.SharedKeys.v06982, maskMove177), (EN.Certificate.SharedKeys.v13333,
       maskMove391)]⟩,
     ⟨(blockIndex 31), (blockIndex 69), mark31, mark69, template81, [
       (EN.Certificate.SharedKeys.v09400, maskMove180), (EN.Certificate.SharedKeys.v14168,
       maskMove394)]⟩,
     ⟨(blockIndex 31), (blockIndex 70), mark31, mark70, template81, [
       (EN.Certificate.SharedKeys.v09465, maskMove182), (EN.Certificate.SharedKeys.v14310,
       maskMove395)]⟩] (by checked_rfl)

end Representatives1344

namespace Representatives1376


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 71), mark31, mark71, template81, [
      (EN.Certificate.SharedKeys.v09485, maskMove182), (EN.Certificate.SharedKeys.v14324,
      maskMove395)]⟩,
     ⟨(blockIndex 31), (blockIndex 72), mark31, mark72, template81, [
       (EN.Certificate.SharedKeys.v09490, maskMove182), (EN.Certificate.SharedKeys.v14279,
       maskMove394)]⟩,
     ⟨(blockIndex 31), (blockIndex 73), mark31, mark73, template81, [
       (EN.Certificate.SharedKeys.v09392, maskMove182), (EN.Certificate.SharedKeys.v14160,
       maskMove395)]⟩,
     ⟨(blockIndex 31), (blockIndex 74), mark31, mark74, template81, [
       (EN.Certificate.SharedKeys.v09429, maskMove182), (EN.Certificate.SharedKeys.v14205,
       maskMove395)]⟩,
     ⟨(blockIndex 31), (blockIndex 75), mark31, mark75, template81, [
       (EN.Certificate.SharedKeys.v09436, maskMove183), (EN.Certificate.SharedKeys.v14098,
       maskMove395)]⟩,
     ⟨(blockIndex 31), (blockIndex 76), mark31, mark76, template81, [
       (EN.Certificate.SharedKeys.v09472, maskMove182), (EN.Certificate.SharedKeys.v14317,
       maskMove395)]⟩,
     ⟨(blockIndex 31), (blockIndex 77), mark31, mark77, template81, [
       (EN.Certificate.SharedKeys.v09478, maskMove182), (EN.Certificate.SharedKeys.v14271,
       maskMove395)]⟩,
     ⟨(blockIndex 31), (blockIndex 116), mark31, mark116, template82, [
       (EN.Certificate.SharedKeys.v08985, maskMove247), (EN.Certificate.SharedKeys.v13922,
       maskMove464)]⟩,
     ⟨(blockIndex 31), (blockIndex 117), mark31, mark117, template82, [
       (EN.Certificate.SharedKeys.v09037, maskMove247), (EN.Certificate.SharedKeys.v14033,
       maskMove464)]⟩,
     ⟨(blockIndex 31), (blockIndex 119), mark31, mark119, template82, [
       (EN.Certificate.SharedKeys.v08938, maskMove247), (EN.Certificate.SharedKeys.v13876,
       maskMove464)]⟩,
     ⟨(blockIndex 31), (blockIndex 121), mark31, mark121, template82, [
       (EN.Certificate.SharedKeys.v09031, maskMove247), (EN.Certificate.SharedKeys.v14027,
       maskMove464)]⟩,
     ⟨(blockIndex 31), (blockIndex 122), mark31, mark122, template82, [
       (EN.Certificate.SharedKeys.v09044, maskMove247), (EN.Certificate.SharedKeys.v13987,
       maskMove464)]⟩,
     ⟨(blockIndex 31), (blockIndex 124), mark31, mark124, template83, [
       (EN.Certificate.SharedKeys.v12172, maskMove254), (EN.Certificate.SharedKeys.v14371,
       maskMove471)]⟩,
     ⟨(blockIndex 31), (blockIndex 125), mark31, mark125, template83, [
       (EN.Certificate.SharedKeys.v12207, maskMove256), (EN.Certificate.SharedKeys.v14396,
       maskMove475)]⟩,
     ⟨(blockIndex 31), (blockIndex 127), mark31, mark127, template83, [
       (EN.Certificate.SharedKeys.v12220, maskMove257), (EN.Certificate.SharedKeys.v14371,
       maskMove472)]⟩,
     ⟨(blockIndex 31), (blockIndex 128), mark31, mark128, template83, [
       (EN.Certificate.SharedKeys.v12158, maskMove256), (EN.Certificate.SharedKeys.v14363,
       maskMove475)]⟩,
     ⟨(blockIndex 31), (blockIndex 130), mark31, mark130, template83, [
       (EN.Certificate.SharedKeys.v12201, maskMove257), (EN.Certificate.SharedKeys.v14391,
       maskMove476)]⟩,
     ⟨(blockIndex 31), (blockIndex 131), mark31, mark131, template83, [
       (EN.Certificate.SharedKeys.v12213, maskMove256), (EN.Certificate.SharedKeys.v14363,
       maskMove477)]⟩,
     ⟨(blockIndex 31), (blockIndex 133), mark31, mark133, template84, [
       (EN.Certificate.SharedKeys.v09422, maskMove267), (EN.Certificate.SharedKeys.v14198,
       maskMove492)]⟩,
     ⟨(blockIndex 31), (blockIndex 134), mark31, mark134, template84, [
       (EN.Certificate.SharedKeys.v09464, maskMove267), (EN.Certificate.SharedKeys.v14309,
       maskMove492)]⟩,
     ⟨(blockIndex 31), (blockIndex 136), mark31, mark136, template84, [
       (EN.Certificate.SharedKeys.v09384, maskMove269), (EN.Certificate.SharedKeys.v14152,
       maskMove492)]⟩,
     ⟨(blockIndex 31), (blockIndex 138), mark31, mark138, template84, [
       (EN.Certificate.SharedKeys.v09421, maskMove269), (EN.Certificate.SharedKeys.v14091,
       maskMove492)]⟩,
     ⟨(blockIndex 31), (blockIndex 139), mark31, mark139, template84, [
       (EN.Certificate.SharedKeys.v09458, maskMove269), (EN.Certificate.SharedKeys.v14303,
       maskMove492)]⟩,
     ⟨(blockIndex 31), (blockIndex 140), mark31, mark140, template84, [
       (EN.Certificate.SharedKeys.v09463, maskMove269), (EN.Certificate.SharedKeys.v14263,
       maskMove492)]⟩,
     ⟨(blockIndex 31), (blockIndex 142), mark31, mark142, template85, [
       (EN.Certificate.SharedKeys.v12260, maskMove273), (EN.Certificate.SharedKeys.v14463,
       maskMove498)]⟩,
     ⟨(blockIndex 31), (blockIndex 143), mark31, mark143, template85, [
       (EN.Certificate.SharedKeys.v12279, maskMove278), (EN.Certificate.SharedKeys.v14488,
       maskMove502)]⟩,
     ⟨(blockIndex 31), (blockIndex 145), mark31, mark145, template85, [
       (EN.Certificate.SharedKeys.v12284, maskMove284), (EN.Certificate.SharedKeys.v14463,
       maskMove499)]⟩,
     ⟨(blockIndex 31), (blockIndex 146), mark31, mark146, template85, [
       (EN.Certificate.SharedKeys.v12252, maskMove282), (EN.Certificate.SharedKeys.v14455,
       maskMove502)]⟩,
     ⟨(blockIndex 31), (blockIndex 148), mark31, mark148, template85, [
       (EN.Certificate.SharedKeys.v12258, maskMove285), (EN.Certificate.SharedKeys.v14416,
       maskMove503)]⟩,
     ⟨(blockIndex 31), (blockIndex 149), mark31, mark149, template85, [
       (EN.Certificate.SharedKeys.v12273, maskMove284), (EN.Certificate.SharedKeys.v14483,
       maskMove503)]⟩,
     ⟨(blockIndex 31), (blockIndex 150), mark31, mark150, template85, [
       (EN.Certificate.SharedKeys.v12278, maskMove283), (EN.Certificate.SharedKeys.v14455,
       maskMove504)]⟩,
     ⟨(blockIndex 31), (blockIndex 152), mark31, mark152, template86, [
       (EN.Certificate.SharedKeys.v02352, maskMove28)]⟩] (by checked_rfl)

end Representatives1376

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives1408


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 153), mark31, mark153, template86, [
      (EN.Certificate.SharedKeys.v02407, maskMove32)]⟩,
     ⟨(blockIndex 31), (blockIndex 155), mark31, mark155, template86, [
       (EN.Certificate.SharedKeys.v02327, maskMove32)]⟩,
     ⟨(blockIndex 31), (blockIndex 157), mark31, mark157, template86, [
       (EN.Certificate.SharedKeys.v02391, maskMove33)]⟩,
     ⟨(blockIndex 32), (blockIndex 32), mark32, mark32, template97, [
       (EN.Certificate.SharedKeys.v08140, maskMove158), (EN.Certificate.SharedKeys.v14541,
       maskMove373)]⟩,
     ⟨(blockIndex 32), (blockIndex 33), mark32, mark33, template97, [
       (EN.Certificate.SharedKeys.v08146, maskMove156), (EN.Certificate.SharedKeys.v14547,
       maskMove367)]⟩,
     ⟨(blockIndex 32), (blockIndex 35), mark32, mark35, template97, [
       (EN.Certificate.SharedKeys.v08152, maskMove157), (EN.Certificate.SharedKeys.v14547,
       maskMove370)]⟩,
     ⟨(blockIndex 32), (blockIndex 36), mark32, mark36, template97, [
       (EN.Certificate.SharedKeys.v08145, maskMove158), (EN.Certificate.SharedKeys.v14546,
       maskMove371)]⟩,
     ⟨(blockIndex 32), (blockIndex 38), mark32, mark38, template97, [
       (EN.Certificate.SharedKeys.v08151, maskMove159), (EN.Certificate.SharedKeys.v14546,
       maskMove374)]⟩,
     ⟨(blockIndex 32), (blockIndex 39), mark32, mark39, template97, [
       (EN.Certificate.SharedKeys.v08156, maskMove158), (EN.Certificate.SharedKeys.v14551,
       maskMove371)]⟩,
     ⟨(blockIndex 32), (blockIndex 53), mark32, mark53, template98, [
       (EN.Certificate.SharedKeys.v10732, maskMove171), (EN.Certificate.SharedKeys.v14886,
       maskMove386)]⟩,
     ⟨(blockIndex 32), (blockIndex 54), mark32, mark54, template98, [
       (EN.Certificate.SharedKeys.v10737, maskMove171), (EN.Certificate.SharedKeys.v14891,
       maskMove386)]⟩,
     ⟨(blockIndex 32), (blockIndex 55), mark32, mark55, template98, [
       (EN.Certificate.SharedKeys.v10744, maskMove171), (EN.Certificate.SharedKeys.v14912,
       maskMove386)]⟩,
     ⟨(blockIndex 32), (blockIndex 56), mark32, mark56, template98, [
       (EN.Certificate.SharedKeys.v10751, maskMove171), (EN.Certificate.SharedKeys.v14898,
       maskMove386)]⟩,
     ⟨(blockIndex 32), (blockIndex 57), mark32, mark57, template98, [
       (EN.Certificate.SharedKeys.v10765, maskMove171), (EN.Certificate.SharedKeys.v14919,
       maskMove386)]⟩,
     ⟨(blockIndex 32), (blockIndex 58), mark32, mark58, template98, [
       (EN.Certificate.SharedKeys.v10772, maskMove171), (EN.Certificate.SharedKeys.v14933,
       maskMove386)]⟩,
     ⟨(blockIndex 32), (blockIndex 59), mark32, mark59, template98, [
       (EN.Certificate.SharedKeys.v10786, maskMove171), (EN.Certificate.SharedKeys.v14947,
       maskMove386)]⟩,
     ⟨(blockIndex 32), (blockIndex 60), mark32, mark60, template98, [
       (EN.Certificate.SharedKeys.v10793, maskMove171), (EN.Certificate.SharedKeys.v14940,
       maskMove386)]⟩,
     ⟨(blockIndex 32), (blockIndex 61), mark32, mark61, template99, [
       (EN.Certificate.SharedKeys.v10731, maskMove178), (EN.Certificate.SharedKeys.v14885,
       maskMove392)]⟩,
     ⟨(blockIndex 32), (blockIndex 62), mark32, mark62, template99, [
       (EN.Certificate.SharedKeys.v10764, maskMove178), (EN.Certificate.SharedKeys.v14918,
       maskMove392)]⟩,
     ⟨(blockIndex 32), (blockIndex 63), mark32, mark63, template99, [
       (EN.Certificate.SharedKeys.v10771, maskMove178), (EN.Certificate.SharedKeys.v14932,
       maskMove392)]⟩,
     ⟨(blockIndex 32), (blockIndex 64), mark32, mark64, template99, [
       (EN.Certificate.SharedKeys.v10736, maskMove179), (EN.Certificate.SharedKeys.v14890,
       maskMove393)]⟩,
     ⟨(blockIndex 32), (blockIndex 65), mark32, mark65, template99, [
       (EN.Certificate.SharedKeys.v10743, maskMove178), (EN.Certificate.SharedKeys.v14911,
       maskMove392)]⟩,
     ⟨(blockIndex 32), (blockIndex 66), mark32, mark66, template99, [
       (EN.Certificate.SharedKeys.v10750, maskMove178), (EN.Certificate.SharedKeys.v14897,
       maskMove392)]⟩,
     ⟨(blockIndex 32), (blockIndex 67), mark32, mark67, template99, [
       (EN.Certificate.SharedKeys.v10785, maskMove178), (EN.Certificate.SharedKeys.v14946,
       maskMove392)]⟩,
     ⟨(blockIndex 32), (blockIndex 68), mark32, mark68, template99, [
       (EN.Certificate.SharedKeys.v10792, maskMove178), (EN.Certificate.SharedKeys.v14939,
       maskMove392)]⟩,
     ⟨(blockIndex 32), (blockIndex 69), mark32, mark69, template100, [
       (EN.Certificate.SharedKeys.v11610, maskMove186), (EN.Certificate.SharedKeys.v15263,
       maskMove398)]⟩,
     ⟨(blockIndex 32), (blockIndex 70), mark32, mark70, template100, [
       (EN.Certificate.SharedKeys.v11616, maskMove184), (EN.Certificate.SharedKeys.v15270,
       maskMove396)]⟩,
     ⟨(blockIndex 32), (blockIndex 71), mark32, mark71, template100, [
       (EN.Certificate.SharedKeys.v11623, maskMove184), (EN.Certificate.SharedKeys.v15277,
       maskMove397)]⟩,
     ⟨(blockIndex 32), (blockIndex 72), mark32, mark72, template100, [
       (EN.Certificate.SharedKeys.v11623, maskMove185), (EN.Certificate.SharedKeys.v15270,
       maskMove397)]⟩,
     ⟨(blockIndex 32), (blockIndex 73), mark32, mark73, template100, [
       (EN.Certificate.SharedKeys.v11615, maskMove186), (EN.Certificate.SharedKeys.v15269,
       maskMove398)]⟩,
     ⟨(blockIndex 32), (blockIndex 74), mark32, mark74, template100, [
       (EN.Certificate.SharedKeys.v11622, maskMove186), (EN.Certificate.SharedKeys.v15276,
       maskMove399)]⟩,
     ⟨(blockIndex 32), (blockIndex 75), mark32, mark75, template100, [
       (EN.Certificate.SharedKeys.v11622, maskMove187), (EN.Certificate.SharedKeys.v15269,
       maskMove399)]⟩] (by checked_rfl)

end Representatives1408

namespace Representatives1440


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 76), mark32, mark76, template100, [
      (EN.Certificate.SharedKeys.v11635, maskMove186), (EN.Certificate.SharedKeys.v15287,
      maskMove398)]⟩,
     ⟨(blockIndex 32), (blockIndex 77), mark32, mark77, template100, [
       (EN.Certificate.SharedKeys.v11635, maskMove187), (EN.Certificate.SharedKeys.v15281,
       maskMove398)]⟩,
     ⟨(blockIndex 32), (blockIndex 116), mark32, mark116, template101, [
       (EN.Certificate.SharedKeys.v13393, maskMove250), (EN.Certificate.SharedKeys.v15426,
       maskMove467)]⟩,
     ⟨(blockIndex 32), (blockIndex 117), mark32, mark117, template101, [
       (EN.Certificate.SharedKeys.v13400, maskMove249), (EN.Certificate.SharedKeys.v15433,
       maskMove466)]⟩,
     ⟨(blockIndex 32), (blockIndex 119), mark32, mark119, template101, [
       (EN.Certificate.SharedKeys.v13399, maskMove250), (EN.Certificate.SharedKeys.v15432,
       maskMove467)]⟩,
     ⟨(blockIndex 32), (blockIndex 121), mark32, mark121, template101, [
       (EN.Certificate.SharedKeys.v13409, maskMove253), (EN.Certificate.SharedKeys.v15453,
       maskMove470)]⟩,
     ⟨(blockIndex 32), (blockIndex 122), mark32, mark122, template101, [
       (EN.Certificate.SharedKeys.v13415, maskMove250), (EN.Certificate.SharedKeys.v15445,
       maskMove467)]⟩,
     ⟨(blockIndex 32), (blockIndex 124), mark32, mark124, template102, [
       (EN.Certificate.SharedKeys.v14056, maskMove258), (EN.Certificate.SharedKeys.v15514,
       maskMove479)]⟩,
     ⟨(blockIndex 32), (blockIndex 125), mark32, mark125, template102, [
       (EN.Certificate.SharedKeys.v14063, maskMove258), (EN.Certificate.SharedKeys.v15526,
       maskMove479)]⟩,
     ⟨(blockIndex 32), (blockIndex 127), mark32, mark127, template102, [
       (EN.Certificate.SharedKeys.v14069, maskMove258), (EN.Certificate.SharedKeys.v15519,
       maskMove479)]⟩,
     ⟨(blockIndex 32), (blockIndex 128), mark32, mark128, template102, [
       (EN.Certificate.SharedKeys.v14082, maskMove258), (EN.Certificate.SharedKeys.v15539,
       maskMove479)]⟩,
     ⟨(blockIndex 32), (blockIndex 130), mark32, mark130, template102, [
       (EN.Certificate.SharedKeys.v14094, maskMove258), (EN.Certificate.SharedKeys.v15564,
       maskMove479)]⟩,
     ⟨(blockIndex 32), (blockIndex 131), mark32, mark131, template102, [
       (EN.Certificate.SharedKeys.v14101, maskMove258), (EN.Certificate.SharedKeys.v15552,
       maskMove479)]⟩,
     ⟨(blockIndex 32), (blockIndex 133), mark32, mark133, template103, [
       (EN.Certificate.SharedKeys.v14055, maskMove271), (EN.Certificate.SharedKeys.v15513,
       maskMove494)]⟩,
     ⟨(blockIndex 32), (blockIndex 134), mark32, mark134, template103, [
       (EN.Certificate.SharedKeys.v14081, maskMove271), (EN.Certificate.SharedKeys.v15538,
       maskMove494)]⟩,
     ⟨(blockIndex 32), (blockIndex 136), mark32, mark136, template103, [
       (EN.Certificate.SharedKeys.v14062, maskMove271), (EN.Certificate.SharedKeys.v15525,
       maskMove494)]⟩,
     ⟨(blockIndex 32), (blockIndex 138), mark32, mark138, template103, [
       (EN.Certificate.SharedKeys.v14068, maskMove271), (EN.Certificate.SharedKeys.v15518,
       maskMove496)]⟩,
     ⟨(blockIndex 32), (blockIndex 139), mark32, mark139, template103, [
       (EN.Certificate.SharedKeys.v14093, maskMove271), (EN.Certificate.SharedKeys.v15563,
       maskMove494)]⟩,
     ⟨(blockIndex 32), (blockIndex 140), mark32, mark140, template103, [
       (EN.Certificate.SharedKeys.v14100, maskMove271), (EN.Certificate.SharedKeys.v15551,
       maskMove494)]⟩,
     ⟨(blockIndex 32), (blockIndex 142), mark32, mark142, template104, [
       (EN.Certificate.SharedKeys.v14402, maskMove290), (EN.Certificate.SharedKeys.v15703,
       maskMove508)]⟩,
     ⟨(blockIndex 32), (blockIndex 143), mark32, mark143, template104, [
       (EN.Certificate.SharedKeys.v14408, maskMove287), (EN.Certificate.SharedKeys.v15715,
       maskMove506)]⟩,
     ⟨(blockIndex 32), (blockIndex 145), mark32, mark145, template104, [
       (EN.Certificate.SharedKeys.v14408, maskMove289), (EN.Certificate.SharedKeys.v15708,
       maskMove506)]⟩,
     ⟨(blockIndex 32), (blockIndex 146), mark32, mark146, template104, [
       (EN.Certificate.SharedKeys.v14407, maskMove290), (EN.Certificate.SharedKeys.v15714,
       maskMove508)]⟩,
     ⟨(blockIndex 32), (blockIndex 148), mark32, mark148, template104, [
       (EN.Certificate.SharedKeys.v14407, maskMove293), (EN.Certificate.SharedKeys.v15707,
       maskMove512)]⟩,
     ⟨(blockIndex 32), (blockIndex 149), mark32, mark149, template104, [
       (EN.Certificate.SharedKeys.v14418, maskMove290), (EN.Certificate.SharedKeys.v15737,
       maskMove508)]⟩,
     ⟨(blockIndex 32), (blockIndex 150), mark32, mark150, template104, [
       (EN.Certificate.SharedKeys.v14418, maskMove291), (EN.Certificate.SharedKeys.v15727,
       maskMove508)]⟩,
     ⟨(blockIndex 32), (blockIndex 152), mark32, mark152, template105, [
       (EN.Certificate.SharedKeys.v03281, maskMove36)]⟩,
     ⟨(blockIndex 32), (blockIndex 153), mark32, mark153, template105, [
       (EN.Certificate.SharedKeys.v03301, maskMove34)]⟩,
     ⟨(blockIndex 32), (blockIndex 155), mark32, mark155, template105, [
       (EN.Certificate.SharedKeys.v03296, maskMove36)]⟩,
     ⟨(blockIndex 32), (blockIndex 157), mark32, mark157, template105, [
       (EN.Certificate.SharedKeys.v03330, maskMove36)]⟩,
     ⟨(blockIndex 33), (blockIndex 33), mark33, mark33, template97, [
       (EN.Certificate.SharedKeys.v08162, maskMove156), (EN.Certificate.SharedKeys.v14557,
       maskMove367)]⟩,
     ⟨(blockIndex 33), (blockIndex 34), mark33, mark34, template97, [
       (EN.Certificate.SharedKeys.v08167, maskMove156), (EN.Certificate.SharedKeys.v14567,
       maskMove367)]⟩] (by checked_rfl)

end Representatives1440

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives1472


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 35), mark33, mark35, template97, [
      (EN.Certificate.SharedKeys.v08174, maskMove157), (EN.Certificate.SharedKeys.v14562,
      maskMove368)]⟩,
     ⟨(blockIndex 33), (blockIndex 36), mark33, mark36, template97, [
       (EN.Certificate.SharedKeys.v08179, maskMove158), (EN.Certificate.SharedKeys.v14572,
       maskMove371)]⟩,
     ⟨(blockIndex 33), (blockIndex 37), mark33, mark37, template97, [
       (EN.Certificate.SharedKeys.v08183, maskMove160), (EN.Certificate.SharedKeys.v14580,
       maskMove375)]⟩,
     ⟨(blockIndex 33), (blockIndex 38), mark33, mark38, template97, [
       (EN.Certificate.SharedKeys.v08190, maskMove157), (EN.Certificate.SharedKeys.v14576,
       maskMove374)]⟩,
     ⟨(blockIndex 33), (blockIndex 39), mark33, mark39, template97, [
       (EN.Certificate.SharedKeys.v08196, maskMove156), (EN.Certificate.SharedKeys.v14586,
       maskMove367)]⟩,
     ⟨(blockIndex 33), (blockIndex 53), mark33, mark53, template98, [
       (EN.Certificate.SharedKeys.v10737, maskMove171), (EN.Certificate.SharedKeys.v14891,
       maskMove386)]⟩,
     ⟨(blockIndex 33), (blockIndex 55), mark33, mark55, template98, [
       (EN.Certificate.SharedKeys.v10744, maskMove172), (EN.Certificate.SharedKeys.v14912,
       maskMove387)]⟩,
     ⟨(blockIndex 33), (blockIndex 56), mark33, mark56, template98, [
       (EN.Certificate.SharedKeys.v10758, maskMove172), (EN.Certificate.SharedKeys.v14905,
       maskMove387)]⟩,
     ⟨(blockIndex 33), (blockIndex 57), mark33, mark57, template98, [
       (EN.Certificate.SharedKeys.v10765, maskMove172), (EN.Certificate.SharedKeys.v14919,
       maskMove387)]⟩,
     ⟨(blockIndex 33), (blockIndex 58), mark33, mark58, template98, [
       (EN.Certificate.SharedKeys.v10786, maskMove172), (EN.Certificate.SharedKeys.v14947,
       maskMove387)]⟩,
     ⟨(blockIndex 33), (blockIndex 59), mark33, mark59, template98, [
       (EN.Certificate.SharedKeys.v10772, maskMove172), (EN.Certificate.SharedKeys.v14933,
       maskMove387)]⟩,
     ⟨(blockIndex 33), (blockIndex 60), mark33, mark60, template98, [
       (EN.Certificate.SharedKeys.v10779, maskMove172), (EN.Certificate.SharedKeys.v14926,
       maskMove387)]⟩,
     ⟨(blockIndex 33), (blockIndex 61), mark33, mark61, template99, [
       (EN.Certificate.SharedKeys.v10764, maskMove178), (EN.Certificate.SharedKeys.v14918,
       maskMove392)]⟩,
     ⟨(blockIndex 33), (blockIndex 62), mark33, mark62, template99, [
       (EN.Certificate.SharedKeys.v10875, maskMove179), (EN.Certificate.SharedKeys.v15048,
       maskMove393)]⟩,
     ⟨(blockIndex 33), (blockIndex 63), mark33, mark63, template99, [
       (EN.Certificate.SharedKeys.v10882, maskMove178), (EN.Certificate.SharedKeys.v15062,
       maskMove392)]⟩,
     ⟨(blockIndex 33), (blockIndex 64), mark33, mark64, template99, [
       (EN.Certificate.SharedKeys.v10763, maskMove179), (EN.Certificate.SharedKeys.v14917,
       maskMove393)]⟩,
     ⟨(blockIndex 33), (blockIndex 65), mark33, mark65, template99, [
       (EN.Certificate.SharedKeys.v10809, maskMove179), (EN.Certificate.SharedKeys.v15024,
       maskMove393)]⟩,
     ⟨(blockIndex 33), (blockIndex 66), mark33, mark66, template99, [
       (EN.Certificate.SharedKeys.v10842, maskMove178), (EN.Certificate.SharedKeys.v14979,
       maskMove392)]⟩,
     ⟨(blockIndex 33), (blockIndex 67), mark33, mark67, template99, [
       (EN.Certificate.SharedKeys.v10881, maskMove179), (EN.Certificate.SharedKeys.v15061,
       maskMove393)]⟩,
     ⟨(blockIndex 33), (blockIndex 68), mark33, mark68, template99, [
       (EN.Certificate.SharedKeys.v10888, maskMove179), (EN.Certificate.SharedKeys.v15054,
       maskMove393)]⟩,
     ⟨(blockIndex 33), (blockIndex 69), mark33, mark69, template100, [
       (EN.Certificate.SharedKeys.v11616, maskMove184), (EN.Certificate.SharedKeys.v15270,
       maskMove396)]⟩,
     ⟨(blockIndex 33), (blockIndex 70), mark33, mark70, template100, [
       (EN.Certificate.SharedKeys.v11641, maskMove184), (EN.Certificate.SharedKeys.v15294,
       maskMove396)]⟩,
     ⟨(blockIndex 33), (blockIndex 71), mark33, mark71, template100, [
       (EN.Certificate.SharedKeys.v11648, maskMove184), (EN.Certificate.SharedKeys.v15313,
       maskMove396)]⟩,
     ⟨(blockIndex 33), (blockIndex 72), mark33, mark72, template100, [
       (EN.Certificate.SharedKeys.v11648, maskMove185), (EN.Certificate.SharedKeys.v15299,
       maskMove396)]⟩,
     ⟨(blockIndex 33), (blockIndex 73), mark33, mark73, template100, [
       (EN.Certificate.SharedKeys.v11659, maskMove186), (EN.Certificate.SharedKeys.v15319,
       maskMove398)]⟩,
     ⟨(blockIndex 33), (blockIndex 74), mark33, mark74, template100, [
       (EN.Certificate.SharedKeys.v11666, maskMove184), (EN.Certificate.SharedKeys.v15337,
       maskMove396)]⟩,
     ⟨(blockIndex 33), (blockIndex 75), mark33, mark75, template100, [
       (EN.Certificate.SharedKeys.v11666, maskMove185), (EN.Certificate.SharedKeys.v15323,
       maskMove399)]⟩,
     ⟨(blockIndex 33), (blockIndex 76), mark33, mark76, template100, [
       (EN.Certificate.SharedKeys.v11679, maskMove184), (EN.Certificate.SharedKeys.v15351,
       maskMove396)]⟩,
     ⟨(blockIndex 33), (blockIndex 77), mark33, mark77, template100, [
       (EN.Certificate.SharedKeys.v11679, maskMove185), (EN.Certificate.SharedKeys.v15344,
       maskMove396)]⟩,
     ⟨(blockIndex 33), (blockIndex 92), mark33, mark92, template106, [
       (EN.Certificate.SharedKeys.v10798, maskMove219), (EN.Certificate.SharedKeys.v15020,
       maskMove427)]⟩,
     ⟨(blockIndex 33), (blockIndex 94), mark33, mark94, template106, [
       (EN.Certificate.SharedKeys.v10805, maskMove219), (EN.Certificate.SharedKeys.v14973,
       maskMove427)]⟩,
     ⟨(blockIndex 33), (blockIndex 95), mark33, mark95, template106, [
       (EN.Certificate.SharedKeys.v10817, maskMove219), (EN.Certificate.SharedKeys.v15039,
       maskMove427)]⟩] (by checked_rfl)

end Representatives1472

namespace Representatives1504


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 96), mark33, mark96, template106, [
      (EN.Certificate.SharedKeys.v10810, maskMove219), (EN.Certificate.SharedKeys.v15025,
      maskMove427)]⟩,
     ⟨(blockIndex 33), (blockIndex 97), mark33, mark97, template106, [
       (EN.Certificate.SharedKeys.v10817, maskMove220), (EN.Certificate.SharedKeys.v15039,
       maskMove428)]⟩,
     ⟨(blockIndex 33), (blockIndex 98), mark33, mark98, template106, [
       (EN.Certificate.SharedKeys.v10824, maskMove220), (EN.Certificate.SharedKeys.v15032,
       maskMove428)]⟩,
     ⟨(blockIndex 33), (blockIndex 99), mark33, mark99, template107, [
       (EN.Certificate.SharedKeys.v10771, maskMove228), (EN.Certificate.SharedKeys.v14932,
       maskMove435)]⟩,
     ⟨(blockIndex 33), (blockIndex 100), mark33, mark100, template107, [
       (EN.Certificate.SharedKeys.v10896, maskMove228), (EN.Certificate.SharedKeys.v15107,
       maskMove435)]⟩,
     ⟨(blockIndex 33), (blockIndex 101), mark33, mark101, template107, [
       (EN.Certificate.SharedKeys.v10882, maskMove228), (EN.Certificate.SharedKeys.v15062,
       maskMove435)]⟩,
     ⟨(blockIndex 33), (blockIndex 102), mark33, mark102, template107, [
       (EN.Certificate.SharedKeys.v10816, maskMove228), (EN.Certificate.SharedKeys.v15038,
       maskMove435)]⟩,
     ⟨(blockIndex 33), (blockIndex 103), mark33, mark103, template107, [
       (EN.Certificate.SharedKeys.v10784, maskMove229), (EN.Certificate.SharedKeys.v14945,
       maskMove436)]⟩,
     ⟨(blockIndex 33), (blockIndex 104), mark33, mark104, template107, [
       (EN.Certificate.SharedKeys.v10849, maskMove228), (EN.Certificate.SharedKeys.v14993,
       maskMove435)]⟩,
     ⟨(blockIndex 33), (blockIndex 105), mark33, mark105, template107, [
       (EN.Certificate.SharedKeys.v10908, maskMove229), (EN.Certificate.SharedKeys.v15112,
       maskMove436)]⟩,
     ⟨(blockIndex 33), (blockIndex 106), mark33, mark106, template107, [
       (EN.Certificate.SharedKeys.v10915, maskMove228), (EN.Certificate.SharedKeys.v15092,
       maskMove436)]⟩,
     ⟨(blockIndex 33), (blockIndex 107), mark33, mark107, template108, [
       (EN.Certificate.SharedKeys.v11623, maskMove234), (EN.Certificate.SharedKeys.v15277,
       maskMove439)]⟩,
     ⟨(blockIndex 33), (blockIndex 108), mark33, mark108, template108, [
       (EN.Certificate.SharedKeys.v11686, maskMove234), (EN.Certificate.SharedKeys.v15365,
       maskMove439)]⟩,
     ⟨(blockIndex 33), (blockIndex 109), mark33, mark109, template108, [
       (EN.Certificate.SharedKeys.v11648, maskMove234), (EN.Certificate.SharedKeys.v15313,
       maskMove440)]⟩,
     ⟨(blockIndex 33), (blockIndex 110), mark33, mark110, template108, [
       (EN.Certificate.SharedKeys.v11692, maskMove234), (EN.Certificate.SharedKeys.v15306,
       maskMove439)]⟩,
     ⟨(blockIndex 33), (blockIndex 111), mark33, mark111, template108, [
       (EN.Certificate.SharedKeys.v11705, maskMove235), (EN.Certificate.SharedKeys.v15376,
       maskMove441)]⟩,
     ⟨(blockIndex 33), (blockIndex 112), mark33, mark112, template108, [
       (EN.Certificate.SharedKeys.v11665, maskMove235), (EN.Certificate.SharedKeys.v15336,
       maskMove442)]⟩,
     ⟨(blockIndex 33), (blockIndex 113), mark33, mark113, template108, [
       (EN.Certificate.SharedKeys.v11710, maskMove236), (EN.Certificate.SharedKeys.v15329,
       maskMove441)]⟩,
     ⟨(blockIndex 33), (blockIndex 114), mark33, mark114, template108, [
       (EN.Certificate.SharedKeys.v11724, maskMove234), (EN.Certificate.SharedKeys.v15401,
       maskMove439)]⟩,
     ⟨(blockIndex 33), (blockIndex 115), mark33, mark115, template108, [
       (EN.Certificate.SharedKeys.v11731, maskMove234), (EN.Certificate.SharedKeys.v15387,
       maskMove439)]⟩,
     ⟨(blockIndex 33), (blockIndex 116), mark33, mark116, template101, [
       (EN.Certificate.SharedKeys.v13400, maskMove249), (EN.Certificate.SharedKeys.v15433,
       maskMove466)]⟩,
     ⟨(blockIndex 33), (blockIndex 117), mark33, mark117, template101, [
       (EN.Certificate.SharedKeys.v13419, maskMove251), (EN.Certificate.SharedKeys.v15457,
       maskMove468)]⟩,
     ⟨(blockIndex 33), (blockIndex 118), mark33, mark118, template101, [
       (EN.Certificate.SharedKeys.v13425, maskMove249), (EN.Certificate.SharedKeys.v15463,
       maskMove466)]⟩,
     ⟨(blockIndex 33), (blockIndex 119), mark33, mark119, template101, [
       (EN.Certificate.SharedKeys.v13423, maskMove252), (EN.Certificate.SharedKeys.v15460,
       maskMove469)]⟩,
     ⟨(blockIndex 33), (blockIndex 120), mark33, mark120, template101, [
       (EN.Certificate.SharedKeys.v13435, maskMove253), (EN.Certificate.SharedKeys.v15473,
       maskMove470)]⟩,
     ⟨(blockIndex 33), (blockIndex 121), mark33, mark121, template101, [
       (EN.Certificate.SharedKeys.v13398, maskMove251), (EN.Certificate.SharedKeys.v15430,
       maskMove468)]⟩,
     ⟨(blockIndex 33), (blockIndex 122), mark33, mark122, template101, [
       (EN.Certificate.SharedKeys.v13430, maskMove251), (EN.Certificate.SharedKeys.v15467,
       maskMove468)]⟩,
     ⟨(blockIndex 33), (blockIndex 123), mark33, mark123, template101, [
       (EN.Certificate.SharedKeys.v13440, maskMove251), (EN.Certificate.SharedKeys.v15477,
       maskMove468)]⟩,
     ⟨(blockIndex 33), (blockIndex 124), mark33, mark124, template102, [
       (EN.Certificate.SharedKeys.v14063, maskMove258), (EN.Certificate.SharedKeys.v15526,
       maskMove479)]⟩,
     ⟨(blockIndex 33), (blockIndex 125), mark33, mark125, template102, [
       (EN.Certificate.SharedKeys.v14108, maskMove258), (EN.Certificate.SharedKeys.v15570,
       maskMove479)]⟩,
     ⟨(blockIndex 33), (blockIndex 126), mark33, mark126, template102, [
       (EN.Certificate.SharedKeys.v14114, maskMove258), (EN.Certificate.SharedKeys.v15575,
       maskMove479)]⟩,
     ⟨(blockIndex 33), (blockIndex 127), mark33, mark127, template102, [
       (EN.Certificate.SharedKeys.v14121, maskMove258), (EN.Certificate.SharedKeys.v15526,
       maskMove481)]⟩] (by checked_rfl)

end Representatives1504

end EN.Certificate.ReplayFlagActions.Block340
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock340.B0003 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives1536


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 128), mark33, mark128, template102, [
      (EN.Certificate.SharedKeys.v14135, maskMove258), (EN.Certificate.SharedKeys.v15588,
      maskMove479)]⟩,
     ⟨(blockIndex 33), (blockIndex 129), mark33, mark129, template102, [
       (EN.Certificate.SharedKeys.v14142, maskMove258), (EN.Certificate.SharedKeys.v15595,
       maskMove479)]⟩,
     ⟨(blockIndex 33), (blockIndex 130), mark33, mark130, template102, [
       (EN.Certificate.SharedKeys.v14156, maskMove258), (EN.Certificate.SharedKeys.v15608,
       maskMove479)]⟩,
     ⟨(blockIndex 33), (blockIndex 131), mark33, mark131, template102, [
       (EN.Certificate.SharedKeys.v14163, maskMove258), (EN.Certificate.SharedKeys.v15588,
       maskMove481)]⟩,
     ⟨(blockIndex 33), (blockIndex 132), mark33, mark132, template102, [
       (EN.Certificate.SharedKeys.v14170, maskMove258), (EN.Certificate.SharedKeys.v15595,
       maskMove481)]⟩,
     ⟨(blockIndex 33), (blockIndex 133), mark33, mark133, template103, [
       (EN.Certificate.SharedKeys.v14081, maskMove271), (EN.Certificate.SharedKeys.v15538,
       maskMove494)]⟩,
     ⟨(blockIndex 33), (blockIndex 134), mark33, mark134, template103, [
       (EN.Certificate.SharedKeys.v14246, maskMove271), (EN.Certificate.SharedKeys.v15637,
       maskMove494)]⟩,
     ⟨(blockIndex 33), (blockIndex 135), mark33, mark135, template103, [
       (EN.Certificate.SharedKeys.v14252, maskMove271), (EN.Certificate.SharedKeys.v15643,
       maskMove494)]⟩,
     ⟨(blockIndex 33), (blockIndex 136), mark33, mark136, template103, [
       (EN.Certificate.SharedKeys.v14134, maskMove271), (EN.Certificate.SharedKeys.v15587,
       maskMove494)]⟩,
     ⟨(blockIndex 33), (blockIndex 137), mark33, mark137, template103, [
       (EN.Certificate.SharedKeys.v14141, maskMove272), (EN.Certificate.SharedKeys.v15594,
       maskMove495)]⟩,
     ⟨(blockIndex 33), (blockIndex 138), mark33, mark138, template103, [
       (EN.Certificate.SharedKeys.v14188, maskMove271), (EN.Certificate.SharedKeys.v15550,
       maskMove496)]⟩,
     ⟨(blockIndex 33), (blockIndex 139), mark33, mark139, template103, [
       (EN.Certificate.SharedKeys.v14266, maskMove271), (EN.Certificate.SharedKeys.v15675,
       maskMove494)]⟩,
     ⟨(blockIndex 33), (blockIndex 140), mark33, mark140, template103, [
       (EN.Certificate.SharedKeys.v14273, maskMove271), (EN.Certificate.SharedKeys.v15656,
       maskMove496)]⟩,
     ⟨(blockIndex 33), (blockIndex 141), mark33, mark141, template103, [
       (EN.Certificate.SharedKeys.v14280, maskMove271), (EN.Certificate.SharedKeys.v15661,
       maskMove497)]⟩,
     ⟨(blockIndex 33), (blockIndex 142), mark33, mark142, template104, [
       (EN.Certificate.SharedKeys.v14408, maskMove287), (EN.Certificate.SharedKeys.v15715,
       maskMove506)]⟩,
     ⟨(blockIndex 33), (blockIndex 143), mark33, mark143, template104, [
       (EN.Certificate.SharedKeys.v14424, maskMove287), (EN.Certificate.SharedKeys.v15743,
       maskMove506)]⟩,
     ⟨(blockIndex 33), (blockIndex 144), mark33, mark144, template104, [
       (EN.Certificate.SharedKeys.v14430, maskMove287), (EN.Certificate.SharedKeys.v15748,
       maskMove506)]⟩,
     ⟨(blockIndex 33), (blockIndex 145), mark33, mark145, template104, [
       (EN.Certificate.SharedKeys.v14430, maskMove288), (EN.Certificate.SharedKeys.v15715,
       maskMove507)]⟩,
     ⟨(blockIndex 33), (blockIndex 146), mark33, mark146, template104, [
       (EN.Certificate.SharedKeys.v14441, maskMove290), (EN.Certificate.SharedKeys.v15760,
       maskMove508)]⟩,
     ⟨(blockIndex 33), (blockIndex 147), mark33, mark147, template104, [
       (EN.Certificate.SharedKeys.v14446, maskMove292), (EN.Certificate.SharedKeys.v15765,
       maskMove509)]⟩,
     ⟨(blockIndex 33), (blockIndex 148), mark33, mark148, template104, [
       (EN.Certificate.SharedKeys.v14446, maskMove293), (EN.Certificate.SharedKeys.v15726,
       maskMove513)]⟩,
     ⟨(blockIndex 33), (blockIndex 149), mark33, mark149, template104, [
       (EN.Certificate.SharedKeys.v14459, maskMove287), (EN.Certificate.SharedKeys.v15778,
       maskMove506)]⟩,
     ⟨(blockIndex 33), (blockIndex 150), mark33, mark150, template104, [
       (EN.Certificate.SharedKeys.v14459, maskMove288), (EN.Certificate.SharedKeys.v15760,
       maskMove510)]⟩,
     ⟨(blockIndex 33), (blockIndex 151), mark33, mark151, template104, [
       (EN.Certificate.SharedKeys.v14465, maskMove287), (EN.Certificate.SharedKeys.v15765,
       maskMove511)]⟩,
     ⟨(blockIndex 33), (blockIndex 152), mark33, mark152, template105, [
       (EN.Certificate.SharedKeys.v03301, maskMove34)]⟩,
     ⟨(blockIndex 33), (blockIndex 153), mark33, mark153, template105, [
       (EN.Certificate.SharedKeys.v03350, maskMove34)]⟩,
     ⟨(blockIndex 33), (blockIndex 154), mark33, mark154, template105, [
       (EN.Certificate.SharedKeys.v03367, maskMove34)]⟩,
     ⟨(blockIndex 33), (blockIndex 155), mark33, mark155, template105, [
       (EN.Certificate.SharedKeys.v03403, maskMove36)]⟩,
     ⟨(blockIndex 33), (blockIndex 156), mark33, mark156, template105, [
       (EN.Certificate.SharedKeys.v03416, maskMove37)]⟩,
     ⟨(blockIndex 33), (blockIndex 157), mark33, mark157, template105, [
       (EN.Certificate.SharedKeys.v03458, maskMove34)]⟩,
     ⟨(blockIndex 35), (blockIndex 35), mark35, mark35, template97, [
       (EN.Certificate.SharedKeys.v08207, maskMove156), (EN.Certificate.SharedKeys.v14567,
       maskMove369)]⟩,
     ⟨(blockIndex 35), (blockIndex 36), mark35, mark36, template97, [
       (EN.Certificate.SharedKeys.v08189, maskMove158), (EN.Certificate.SharedKeys.v14576,
       maskMove371)]⟩] (by checked_rfl)

end Representatives1536

namespace Representatives1568


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 38), mark35, mark38, template97, [
      (EN.Certificate.SharedKeys.v08216, maskMove159), (EN.Certificate.SharedKeys.v14580,
      maskMove374)]⟩,
     ⟨(blockIndex 35), (blockIndex 39), mark35, mark39, template97, [
       (EN.Certificate.SharedKeys.v08222, maskMove156), (EN.Certificate.SharedKeys.v14592,
       maskMove369)]⟩,
     ⟨(blockIndex 35), (blockIndex 56), mark35, mark56, template98, [
       (EN.Certificate.SharedKeys.v10836, maskMove171), (EN.Certificate.SharedKeys.v14966,
       maskMove386)]⟩,
     ⟨(blockIndex 35), (blockIndex 57), mark35, mark57, template98, [
       (EN.Certificate.SharedKeys.v10843, maskMove172), (EN.Certificate.SharedKeys.v14980,
       maskMove387)]⟩,
     ⟨(blockIndex 35), (blockIndex 58), mark35, mark58, template98, [
       (EN.Certificate.SharedKeys.v10864, maskMove172), (EN.Certificate.SharedKeys.v15008,
       maskMove387)]⟩,
     ⟨(blockIndex 35), (blockIndex 59), mark35, mark59, template98, [
       (EN.Certificate.SharedKeys.v10850, maskMove172), (EN.Certificate.SharedKeys.v14994,
       maskMove387)]⟩,
     ⟨(blockIndex 35), (blockIndex 60), mark35, mark60, template98, [
       (EN.Certificate.SharedKeys.v10857, maskMove172), (EN.Certificate.SharedKeys.v14987,
       maskMove387)]⟩,
     ⟨(blockIndex 35), (blockIndex 61), mark35, mark61, template99, [
       (EN.Certificate.SharedKeys.v10778, maskMove178), (EN.Certificate.SharedKeys.v14925,
       maskMove392)]⟩,
     ⟨(blockIndex 35), (blockIndex 62), mark35, mark62, template99, [
       (EN.Certificate.SharedKeys.v10889, maskMove178), (EN.Certificate.SharedKeys.v15055,
       maskMove392)]⟩,
     ⟨(blockIndex 35), (blockIndex 63), mark35, mark63, template99, [
       (EN.Certificate.SharedKeys.v10903, maskMove178), (EN.Certificate.SharedKeys.v15081,
       maskMove392)]⟩,
     ⟨(blockIndex 35), (blockIndex 64), mark35, mark64, template99, [
       (EN.Certificate.SharedKeys.v10791, maskMove179), (EN.Certificate.SharedKeys.v14938,
       maskMove393)]⟩,
     ⟨(blockIndex 35), (blockIndex 65), mark35, mark65, template99, [
       (EN.Certificate.SharedKeys.v10823, maskMove178), (EN.Certificate.SharedKeys.v15031,
       maskMove392)]⟩,
     ⟨(blockIndex 35), (blockIndex 66), mark35, mark66, template99, [
       (EN.Certificate.SharedKeys.v10856, maskMove178), (EN.Certificate.SharedKeys.v14986,
       maskMove392)]⟩,
     ⟨(blockIndex 35), (blockIndex 67), mark35, mark67, template99, [
       (EN.Certificate.SharedKeys.v10914, maskMove179), (EN.Certificate.SharedKeys.v15093,
       maskMove392)]⟩,
     ⟨(blockIndex 35), (blockIndex 68), mark35, mark68, template99, [
       (EN.Certificate.SharedKeys.v10927, maskMove179), (EN.Certificate.SharedKeys.v15086,
       maskMove393)]⟩,
     ⟨(blockIndex 35), (blockIndex 69), mark35, mark69, template100, [
       (EN.Certificate.SharedKeys.v11629, maskMove184), (EN.Certificate.SharedKeys.v15277,
       maskMove396)]⟩,
     ⟨(blockIndex 35), (blockIndex 70), mark35, mark70, template100, [
       (EN.Certificate.SharedKeys.v11654, maskMove184), (EN.Certificate.SharedKeys.v15306,
       maskMove396)]⟩,
     ⟨(blockIndex 35), (blockIndex 71), mark35, mark71, template100, [
       (EN.Certificate.SharedKeys.v11699, maskMove184), (EN.Certificate.SharedKeys.v15370,
       maskMove396)]⟩,
     ⟨(blockIndex 35), (blockIndex 72), mark35, mark72, template100, [
       (EN.Certificate.SharedKeys.v11699, maskMove185), (EN.Certificate.SharedKeys.v15313,
       maskMove397)]⟩,
     ⟨(blockIndex 35), (blockIndex 73), mark35, mark73, template100, [
       (EN.Certificate.SharedKeys.v11671, maskMove186), (EN.Certificate.SharedKeys.v15329,
       maskMove398)]⟩,
     ⟨(blockIndex 35), (blockIndex 74), mark35, mark74, template100, [
       (EN.Certificate.SharedKeys.v11716, maskMove186), (EN.Certificate.SharedKeys.v15380,
       maskMove399)]⟩,
     ⟨(blockIndex 35), (blockIndex 75), mark35, mark75, template100, [
       (EN.Certificate.SharedKeys.v11716, maskMove187), (EN.Certificate.SharedKeys.v15336,
       maskMove399)]⟩,
     ⟨(blockIndex 35), (blockIndex 76), mark35, mark76, template100, [
       (EN.Certificate.SharedKeys.v11749, maskMove184), (EN.Certificate.SharedKeys.v15394,
       maskMove396)]⟩,
     ⟨(blockIndex 35), (blockIndex 77), mark35, mark77, template100, [
       (EN.Certificate.SharedKeys.v11749, maskMove185), (EN.Certificate.SharedKeys.v15387,
       maskMove396)]⟩,
     ⟨(blockIndex 35), (blockIndex 116), mark35, mark116, template101, [
       (EN.Certificate.SharedKeys.v13406, maskMove249), (EN.Certificate.SharedKeys.v15439,
       maskMove466)]⟩,
     ⟨(blockIndex 35), (blockIndex 117), mark35, mark117, template101, [
       (EN.Certificate.SharedKeys.v13432, maskMove249), (EN.Certificate.SharedKeys.v15470,
       maskMove466)]⟩,
     ⟨(blockIndex 35), (blockIndex 119), mark35, mark119, template101, [
       (EN.Certificate.SharedKeys.v13441, maskMove250), (EN.Certificate.SharedKeys.v15479,
       maskMove467)]⟩,
     ⟨(blockIndex 35), (blockIndex 121), mark35, mark121, template101, [
       (EN.Certificate.SharedKeys.v13414, maskMove251), (EN.Certificate.SharedKeys.v15443,
       maskMove468)]⟩,
     ⟨(blockIndex 35), (blockIndex 122), mark35, mark122, template101, [
       (EN.Certificate.SharedKeys.v13457, maskMove251), (EN.Certificate.SharedKeys.v15499,
       maskMove468)]⟩,
     ⟨(blockIndex 35), (blockIndex 124), mark35, mark124, template102, [
       (EN.Certificate.SharedKeys.v14075, maskMove258), (EN.Certificate.SharedKeys.v15532,
       maskMove479)]⟩,
     ⟨(blockIndex 35), (blockIndex 125), mark35, mark125, template102, [
       (EN.Certificate.SharedKeys.v14128, maskMove258), (EN.Certificate.SharedKeys.v15581,
       maskMove479)]⟩,
     ⟨(blockIndex 35), (blockIndex 127), mark35, mark127, template102, [
       (EN.Certificate.SharedKeys.v14182, maskMove258), (EN.Certificate.SharedKeys.v15532,
       maskMove481)]⟩] (by checked_rfl)

end Representatives1568

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives1600


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 128), mark35, mark128, template102, [
      (EN.Certificate.SharedKeys.v14221, maskMove258), (EN.Certificate.SharedKeys.v15620,
      maskMove479)]⟩,
     ⟨(blockIndex 35), (blockIndex 130), mark35, mark130, template102, [
       (EN.Certificate.SharedKeys.v14233, maskMove258), (EN.Certificate.SharedKeys.v15631,
       maskMove479)]⟩,
     ⟨(blockIndex 35), (blockIndex 131), mark35, mark131, template102, [
       (EN.Certificate.SharedKeys.v14240, maskMove258), (EN.Certificate.SharedKeys.v15620,
       maskMove481)]⟩,
     ⟨(blockIndex 35), (blockIndex 133), mark35, mark133, template103, [
       (EN.Certificate.SharedKeys.v14087, maskMove271), (EN.Certificate.SharedKeys.v15544,
       maskMove494)]⟩,
     ⟨(blockIndex 35), (blockIndex 134), mark35, mark134, template103, [
       (EN.Certificate.SharedKeys.v14259, maskMove271), (EN.Certificate.SharedKeys.v15650,
       maskMove494)]⟩,
     ⟨(blockIndex 35), (blockIndex 136), mark35, mark136, template103, [
       (EN.Certificate.SharedKeys.v14148, maskMove271), (EN.Certificate.SharedKeys.v15601,
       maskMove494)]⟩,
     ⟨(blockIndex 35), (blockIndex 138), mark35, mark138, template103, [
       (EN.Certificate.SharedKeys.v14194, maskMove271), (EN.Certificate.SharedKeys.v15556,
       maskMove496)]⟩,
     ⟨(blockIndex 35), (blockIndex 139), mark35, mark139, template103, [
       (EN.Certificate.SharedKeys.v14292, maskMove271), (EN.Certificate.SharedKeys.v15692,
       maskMove494)]⟩,
     ⟨(blockIndex 35), (blockIndex 140), mark35, mark140, template103, [
       (EN.Certificate.SharedKeys.v14299, maskMove271), (EN.Certificate.SharedKeys.v15667,
       maskMove496)]⟩,
     ⟨(blockIndex 35), (blockIndex 142), mark35, mark142, template104, [
       (EN.Certificate.SharedKeys.v14413, maskMove287), (EN.Certificate.SharedKeys.v15721,
       maskMove506)]⟩,
     ⟨(blockIndex 35), (blockIndex 143), mark35, mark143, template104, [
       (EN.Certificate.SharedKeys.v14436, maskMove287), (EN.Certificate.SharedKeys.v15754,
       maskMove506)]⟩,
     ⟨(blockIndex 35), (blockIndex 145), mark35, mark145, template104, [
       (EN.Certificate.SharedKeys.v14436, maskMove289), (EN.Certificate.SharedKeys.v15721,
       maskMove507)]⟩,
     ⟨(blockIndex 35), (blockIndex 146), mark35, mark146, template104, [
       (EN.Certificate.SharedKeys.v14451, maskMove290), (EN.Certificate.SharedKeys.v15771,
       maskMove508)]⟩,
     ⟨(blockIndex 35), (blockIndex 148), mark35, mark148, template104, [
       (EN.Certificate.SharedKeys.v14451, maskMove293), (EN.Certificate.SharedKeys.v15731,
       maskMove513)]⟩,
     ⟨(blockIndex 35), (blockIndex 149), mark35, mark149, template104, [
       (EN.Certificate.SharedKeys.v14480, maskMove287), (EN.Certificate.SharedKeys.v15793,
       maskMove506)]⟩,
     ⟨(blockIndex 35), (blockIndex 150), mark35, mark150, template104, [
       (EN.Certificate.SharedKeys.v14480, maskMove288), (EN.Certificate.SharedKeys.v15771,
       maskMove510)]⟩,
     ⟨(blockIndex 35), (blockIndex 152), mark35, mark152, template105, [
       (EN.Certificate.SharedKeys.v03318, maskMove34)]⟩,
     ⟨(blockIndex 35), (blockIndex 153), mark35, mark153, template105, [
       (EN.Certificate.SharedKeys.v03387, maskMove34)]⟩,
     ⟨(blockIndex 35), (blockIndex 155), mark35, mark155, template105, [
       (EN.Certificate.SharedKeys.v03432, maskMove36)]⟩,
     ⟨(blockIndex 35), (blockIndex 157), mark35, mark157, template105, [
       (EN.Certificate.SharedKeys.v03503, maskMove34)]⟩,
     ⟨(blockIndex 36), (blockIndex 36), mark36, mark36, template97, [
       (EN.Certificate.SharedKeys.v08161, maskMove158), (EN.Certificate.SharedKeys.v14556,
       maskMove371)]⟩,
     ⟨(blockIndex 36), (blockIndex 37), mark36, mark37, template97, [
       (EN.Certificate.SharedKeys.v08166, maskMove158), (EN.Certificate.SharedKeys.v14566,
       maskMove371)]⟩,
     ⟨(blockIndex 36), (blockIndex 38), mark36, mark38, template97, [
       (EN.Certificate.SharedKeys.v08173, maskMove159), (EN.Certificate.SharedKeys.v14561,
       maskMove372)]⟩,
     ⟨(blockIndex 36), (blockIndex 39), mark36, mark39, template97, [
       (EN.Certificate.SharedKeys.v08195, maskMove158), (EN.Certificate.SharedKeys.v14585,
       maskMove371)]⟩,
     ⟨(blockIndex 36), (blockIndex 57), mark36, mark57, template98, [
       (EN.Certificate.SharedKeys.v10876, maskMove171), (EN.Certificate.SharedKeys.v15049,
       maskMove386)]⟩,
     ⟨(blockIndex 36), (blockIndex 58), mark36, mark58, template98, [
       (EN.Certificate.SharedKeys.v10883, maskMove171), (EN.Certificate.SharedKeys.v15063,
       maskMove386)]⟩,
     ⟨(blockIndex 36), (blockIndex 59), mark36, mark59, template98, [
       (EN.Certificate.SharedKeys.v10883, maskMove172), (EN.Certificate.SharedKeys.v15063,
       maskMove387)]⟩,
     ⟨(blockIndex 36), (blockIndex 60), mark36, mark60, template98, [
       (EN.Certificate.SharedKeys.v10890, maskMove172), (EN.Certificate.SharedKeys.v15056,
       maskMove387)]⟩,
     ⟨(blockIndex 36), (blockIndex 61), mark36, mark61, template99, [
       (EN.Certificate.SharedKeys.v10736, maskMove179), (EN.Certificate.SharedKeys.v14890,
       maskMove393)]⟩,
     ⟨(blockIndex 36), (blockIndex 62), mark36, mark62, template99, [
       (EN.Certificate.SharedKeys.v10763, maskMove179), (EN.Certificate.SharedKeys.v14917,
       maskMove393)]⟩,
     ⟨(blockIndex 36), (blockIndex 63), mark36, mark63, template99, [
       (EN.Certificate.SharedKeys.v10784, maskMove179), (EN.Certificate.SharedKeys.v14945,
       maskMove393)]⟩,
     ⟨(blockIndex 36), (blockIndex 64), mark36, mark64, template99, [
       (EN.Certificate.SharedKeys.v10730, maskMove179), (EN.Certificate.SharedKeys.v14884,
       maskMove393)]⟩] (by checked_rfl)

end Representatives1600

namespace Representatives1632


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 65), mark36, mark65, template99, [
      (EN.Certificate.SharedKeys.v10742, maskMove179), (EN.Certificate.SharedKeys.v14910,
      maskMove393)]⟩,
     ⟨(blockIndex 36), (blockIndex 66), mark36, mark66, template99, [
       (EN.Certificate.SharedKeys.v10756, maskMove179), (EN.Certificate.SharedKeys.v14903,
       maskMove393)]⟩,
     ⟨(blockIndex 36), (blockIndex 67), mark36, mark67, template99, [
       (EN.Certificate.SharedKeys.v10770, maskMove179), (EN.Certificate.SharedKeys.v14931,
       maskMove393)]⟩,
     ⟨(blockIndex 36), (blockIndex 68), mark36, mark68, template99, [
       (EN.Certificate.SharedKeys.v10777, maskMove179), (EN.Certificate.SharedKeys.v14924,
       maskMove393)]⟩,
     ⟨(blockIndex 36), (blockIndex 69), mark36, mark69, template100, [
       (EN.Certificate.SharedKeys.v11615, maskMove186), (EN.Certificate.SharedKeys.v15269,
       maskMove398)]⟩,
     ⟨(blockIndex 36), (blockIndex 70), mark36, mark70, template100, [
       (EN.Certificate.SharedKeys.v11659, maskMove186), (EN.Certificate.SharedKeys.v15319,
       maskMove398)]⟩,
     ⟨(blockIndex 36), (blockIndex 71), mark36, mark71, template100, [
       (EN.Certificate.SharedKeys.v11665, maskMove186), (EN.Certificate.SharedKeys.v15336,
       maskMove398)]⟩,
     ⟨(blockIndex 36), (blockIndex 72), mark36, mark72, template100, [
       (EN.Certificate.SharedKeys.v11665, maskMove187), (EN.Certificate.SharedKeys.v15323,
       maskMove398)]⟩,
     ⟨(blockIndex 36), (blockIndex 73), mark36, mark73, template100, [
       (EN.Certificate.SharedKeys.v11640, maskMove186), (EN.Certificate.SharedKeys.v15293,
       maskMove398)]⟩,
     ⟨(blockIndex 36), (blockIndex 74), mark36, mark74, template100, [
       (EN.Certificate.SharedKeys.v11647, maskMove186), (EN.Certificate.SharedKeys.v15312,
       maskMove398)]⟩,
     ⟨(blockIndex 36), (blockIndex 75), mark36, mark75, template100, [
       (EN.Certificate.SharedKeys.v11647, maskMove187), (EN.Certificate.SharedKeys.v15298,
       maskMove398)]⟩,
     ⟨(blockIndex 36), (blockIndex 76), mark36, mark76, template100, [
       (EN.Certificate.SharedKeys.v11678, maskMove186), (EN.Certificate.SharedKeys.v15350,
       maskMove398)]⟩,
     ⟨(blockIndex 36), (blockIndex 77), mark36, mark77, template100, [
       (EN.Certificate.SharedKeys.v11678, maskMove187), (EN.Certificate.SharedKeys.v15343,
       maskMove398)]⟩,
     ⟨(blockIndex 36), (blockIndex 95), mark36, mark95, template106, [
       (EN.Certificate.SharedKeys.v10897, maskMove219), (EN.Certificate.SharedKeys.v15108,
       maskMove427)]⟩,
     ⟨(blockIndex 36), (blockIndex 97), mark36, mark97, template106, [
       (EN.Certificate.SharedKeys.v10909, maskMove219), (EN.Certificate.SharedKeys.v15113,
       maskMove427)]⟩,
     ⟨(blockIndex 36), (blockIndex 98), mark36, mark98, template106, [
       (EN.Certificate.SharedKeys.v10916, maskMove219), (EN.Certificate.SharedKeys.v15094,
       maskMove428)]⟩,
     ⟨(blockIndex 36), (blockIndex 99), mark36, mark99, template107, [
       (EN.Certificate.SharedKeys.v10743, maskMove228), (EN.Certificate.SharedKeys.v14911,
       maskMove435)]⟩,
     ⟨(blockIndex 36), (blockIndex 100), mark36, mark100, template107, [
       (EN.Certificate.SharedKeys.v10816, maskMove228), (EN.Certificate.SharedKeys.v15038,
       maskMove435)]⟩,
     ⟨(blockIndex 36), (blockIndex 101), mark36, mark101, template107, [
       (EN.Certificate.SharedKeys.v10809, maskMove229), (EN.Certificate.SharedKeys.v15024,
       maskMove436)]⟩,
     ⟨(blockIndex 36), (blockIndex 102), mark36, mark102, template107, [
       (EN.Certificate.SharedKeys.v10797, maskMove229), (EN.Certificate.SharedKeys.v15019,
       maskMove436)]⟩,
     ⟨(blockIndex 36), (blockIndex 103), mark36, mark103, template107, [
       (EN.Certificate.SharedKeys.v10742, maskMove229), (EN.Certificate.SharedKeys.v14910,
       maskMove436)]⟩,
     ⟨(blockIndex 36), (blockIndex 104), mark36, mark104, template107, [
       (EN.Certificate.SharedKeys.v10804, maskMove228), (EN.Certificate.SharedKeys.v14972,
       maskMove435)]⟩,
     ⟨(blockIndex 36), (blockIndex 105), mark36, mark105, template107, [
       (EN.Certificate.SharedKeys.v10815, maskMove229), (EN.Certificate.SharedKeys.v15037,
       maskMove436)]⟩,
     ⟨(blockIndex 36), (blockIndex 106), mark36, mark106, template107, [
       (EN.Certificate.SharedKeys.v10822, maskMove229), (EN.Certificate.SharedKeys.v15030,
       maskMove436)]⟩,
     ⟨(blockIndex 36), (blockIndex 107), mark36, mark107, template108, [
       (EN.Certificate.SharedKeys.v11622, maskMove235), (EN.Certificate.SharedKeys.v15276,
       maskMove441)]⟩,
     ⟨(blockIndex 36), (blockIndex 108), mark36, mark108, template108, [
       (EN.Certificate.SharedKeys.v11705, maskMove235), (EN.Certificate.SharedKeys.v15376,
       maskMove441)]⟩,
     ⟨(blockIndex 36), (blockIndex 109), mark36, mark109, template108, [
       (EN.Certificate.SharedKeys.v11666, maskMove234), (EN.Certificate.SharedKeys.v15337,
       maskMove440)]⟩,
     ⟨(blockIndex 36), (blockIndex 110), mark36, mark110, template108, [
       (EN.Certificate.SharedKeys.v11710, maskMove235), (EN.Certificate.SharedKeys.v15330,
       maskMove439)]⟩,
     ⟨(blockIndex 36), (blockIndex 111), mark36, mark111, template108, [
       (EN.Certificate.SharedKeys.v11685, maskMove235), (EN.Certificate.SharedKeys.v15364,
       maskMove441)]⟩,
     ⟨(blockIndex 36), (blockIndex 112), mark36, mark112, template108, [
       (EN.Certificate.SharedKeys.v11647, maskMove235), (EN.Certificate.SharedKeys.v15312,
       maskMove442)]⟩,
     ⟨(blockIndex 36), (blockIndex 113), mark36, mark113, template108, [
       (EN.Certificate.SharedKeys.v11691, maskMove235), (EN.Certificate.SharedKeys.v15305,
       maskMove441)]⟩,
     ⟨(blockIndex 36), (blockIndex 114), mark36, mark114, template108, [
       (EN.Certificate.SharedKeys.v11723, maskMove235), (EN.Certificate.SharedKeys.v15400,
       maskMove441)]⟩] (by checked_rfl)

end Representatives1632

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives1664


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 115), mark36, mark115, template108, [
      (EN.Certificate.SharedKeys.v11730, maskMove235), (EN.Certificate.SharedKeys.v15386,
      maskMove441)]⟩,
     ⟨(blockIndex 36), (blockIndex 116), mark36, mark116, template101, [
       (EN.Certificate.SharedKeys.v13399, maskMove250), (EN.Certificate.SharedKeys.v15432,
       maskMove467)]⟩,
     ⟨(blockIndex 36), (blockIndex 117), mark36, mark117, template101, [
       (EN.Certificate.SharedKeys.v13423, maskMove252), (EN.Certificate.SharedKeys.v15460,
       maskMove469)]⟩,
     ⟨(blockIndex 36), (blockIndex 118), mark36, mark118, template101, [
       (EN.Certificate.SharedKeys.v13435, maskMove252), (EN.Certificate.SharedKeys.v15473,
       maskMove469)]⟩,
     ⟨(blockIndex 36), (blockIndex 119), mark36, mark119, template101, [
       (EN.Certificate.SharedKeys.v13418, maskMove252), (EN.Certificate.SharedKeys.v15456,
       maskMove469)]⟩,
     ⟨(blockIndex 36), (blockIndex 120), mark36, mark120, template101, [
       (EN.Certificate.SharedKeys.v13424, maskMove250), (EN.Certificate.SharedKeys.v15462,
       maskMove467)]⟩,
     ⟨(blockIndex 36), (blockIndex 121), mark36, mark121, template101, [
       (EN.Certificate.SharedKeys.v13397, maskMove252), (EN.Certificate.SharedKeys.v15429,
       maskMove469)]⟩,
     ⟨(blockIndex 36), (blockIndex 122), mark36, mark122, template101, [
       (EN.Certificate.SharedKeys.v13429, maskMove252), (EN.Certificate.SharedKeys.v15466,
       maskMove469)]⟩,
     ⟨(blockIndex 36), (blockIndex 123), mark36, mark123, template101, [
       (EN.Certificate.SharedKeys.v13439, maskMove252), (EN.Certificate.SharedKeys.v15476,
       maskMove469)]⟩,
     ⟨(blockIndex 36), (blockIndex 124), mark36, mark124, template102, [
       (EN.Certificate.SharedKeys.v14082, maskMove258), (EN.Certificate.SharedKeys.v15539,
       maskMove479)]⟩,
     ⟨(blockIndex 36), (blockIndex 125), mark36, mark125, template102, [
       (EN.Certificate.SharedKeys.v14135, maskMove258), (EN.Certificate.SharedKeys.v15588,
       maskMove479)]⟩,
     ⟨(blockIndex 36), (blockIndex 126), mark36, mark126, template102, [
       (EN.Certificate.SharedKeys.v14142, maskMove259), (EN.Certificate.SharedKeys.v15595,
       maskMove480)]⟩,
     ⟨(blockIndex 36), (blockIndex 127), mark36, mark127, template102, [
       (EN.Certificate.SharedKeys.v14189, maskMove258), (EN.Certificate.SharedKeys.v15552,
       maskMove481)]⟩,
     ⟨(blockIndex 36), (blockIndex 128), mark36, mark128, template102, [
       (EN.Certificate.SharedKeys.v14247, maskMove258), (EN.Certificate.SharedKeys.v15638,
       maskMove479)]⟩,
     ⟨(blockIndex 36), (blockIndex 129), mark36, mark129, template102, [
       (EN.Certificate.SharedKeys.v14253, maskMove258), (EN.Certificate.SharedKeys.v15644,
       maskMove479)]⟩,
     ⟨(blockIndex 36), (blockIndex 130), mark36, mark130, template102, [
       (EN.Certificate.SharedKeys.v14267, maskMove258), (EN.Certificate.SharedKeys.v15676,
       maskMove479)]⟩,
     ⟨(blockIndex 36), (blockIndex 131), mark36, mark131, template102, [
       (EN.Certificate.SharedKeys.v14274, maskMove258), (EN.Certificate.SharedKeys.v15657,
       maskMove479)]⟩,
     ⟨(blockIndex 36), (blockIndex 132), mark36, mark132, template102, [
       (EN.Certificate.SharedKeys.v14281, maskMove258), (EN.Certificate.SharedKeys.v15662,
       maskMove479)]⟩,
     ⟨(blockIndex 36), (blockIndex 133), mark36, mark133, template103, [
       (EN.Certificate.SharedKeys.v14062, maskMove271), (EN.Certificate.SharedKeys.v15525,
       maskMove494)]⟩,
     ⟨(blockIndex 36), (blockIndex 134), mark36, mark134, template103, [
       (EN.Certificate.SharedKeys.v14134, maskMove271), (EN.Certificate.SharedKeys.v15587,
       maskMove494)]⟩,
     ⟨(blockIndex 36), (blockIndex 135), mark36, mark135, template103, [
       (EN.Certificate.SharedKeys.v14141, maskMove271), (EN.Certificate.SharedKeys.v15594,
       maskMove494)]⟩,
     ⟨(blockIndex 36), (blockIndex 136), mark36, mark136, template103, [
       (EN.Certificate.SharedKeys.v14107, maskMove271), (EN.Certificate.SharedKeys.v15569,
       maskMove496)]⟩,
     ⟨(blockIndex 36), (blockIndex 137), mark36, mark137, template103, [
       (EN.Certificate.SharedKeys.v14113, maskMove271), (EN.Certificate.SharedKeys.v15574,
       maskMove496)]⟩,
     ⟨(blockIndex 36), (blockIndex 138), mark36, mark138, template103, [
       (EN.Certificate.SharedKeys.v14120, maskMove271), (EN.Certificate.SharedKeys.v15524,
       maskMove496)]⟩,
     ⟨(blockIndex 36), (blockIndex 139), mark36, mark139, template103, [
       (EN.Certificate.SharedKeys.v14155, maskMove271), (EN.Certificate.SharedKeys.v15607,
       maskMove496)]⟩,
     ⟨(blockIndex 36), (blockIndex 140), mark36, mark140, template103, [
       (EN.Certificate.SharedKeys.v14162, maskMove271), (EN.Certificate.SharedKeys.v15586,
       maskMove496)]⟩,
     ⟨(blockIndex 36), (blockIndex 141), mark36, mark141, template103, [
       (EN.Certificate.SharedKeys.v14169, maskMove271), (EN.Certificate.SharedKeys.v15593,
       maskMove496)]⟩,
     ⟨(blockIndex 36), (blockIndex 142), mark36, mark142, template104, [
       (EN.Certificate.SharedKeys.v14407, maskMove290), (EN.Certificate.SharedKeys.v15714,
       maskMove508)]⟩,
     ⟨(blockIndex 36), (blockIndex 143), mark36, mark143, template104, [
       (EN.Certificate.SharedKeys.v14441, maskMove290), (EN.Certificate.SharedKeys.v15760,
       maskMove508)]⟩,
     ⟨(blockIndex 36), (blockIndex 144), mark36, mark144, template104, [
       (EN.Certificate.SharedKeys.v14446, maskMove290), (EN.Certificate.SharedKeys.v15765,
       maskMove508)]⟩,
     ⟨(blockIndex 36), (blockIndex 145), mark36, mark145, template104, [
       (EN.Certificate.SharedKeys.v14446, maskMove291), (EN.Certificate.SharedKeys.v15727,
       maskMove510)]⟩,
     ⟨(blockIndex 36), (blockIndex 146), mark36, mark146, template104, [
       (EN.Certificate.SharedKeys.v14423, maskMove290), (EN.Certificate.SharedKeys.v15742,
       maskMove512)]⟩] (by checked_rfl)

end Representatives1664

namespace Representatives1696


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 147), mark36, mark147, template104, [
      (EN.Certificate.SharedKeys.v14429, maskMove290), (EN.Certificate.SharedKeys.v15747,
      maskMove512)]⟩,
     ⟨(blockIndex 36), (blockIndex 148), mark36, mark148, template104, [
       (EN.Certificate.SharedKeys.v14429, maskMove291), (EN.Certificate.SharedKeys.v15713,
       maskMove512)]⟩,
     ⟨(blockIndex 36), (blockIndex 149), mark36, mark149, template104, [
       (EN.Certificate.SharedKeys.v14458, maskMove290), (EN.Certificate.SharedKeys.v15777,
       maskMove512)]⟩,
     ⟨(blockIndex 36), (blockIndex 150), mark36, mark150, template104, [
       (EN.Certificate.SharedKeys.v14458, maskMove291), (EN.Certificate.SharedKeys.v15759,
       maskMove513)]⟩,
     ⟨(blockIndex 36), (blockIndex 151), mark36, mark151, template104, [
       (EN.Certificate.SharedKeys.v14464, maskMove290), (EN.Certificate.SharedKeys.v15764,
       maskMove514)]⟩,
     ⟨(blockIndex 36), (blockIndex 152), mark36, mark152, template105, [
       (EN.Certificate.SharedKeys.v03296, maskMove36)]⟩,
     ⟨(blockIndex 36), (blockIndex 153), mark36, mark153, template105, [
       (EN.Certificate.SharedKeys.v03403, maskMove36)]⟩,
     ⟨(blockIndex 36), (blockIndex 154), mark36, mark154, template105, [
       (EN.Certificate.SharedKeys.v03416, maskMove36)]⟩,
     ⟨(blockIndex 36), (blockIndex 155), mark36, mark155, template105, [
       (EN.Certificate.SharedKeys.v03345, maskMove36)]⟩,
     ⟨(blockIndex 36), (blockIndex 156), mark36, mark156, template105, [
       (EN.Certificate.SharedKeys.v03363, maskMove36)]⟩,
     ⟨(blockIndex 36), (blockIndex 157), mark36, mark157, template105, [
       (EN.Certificate.SharedKeys.v03453, maskMove36)]⟩,
     ⟨(blockIndex 38), (blockIndex 38), mark38, mark38, template97, [
       (EN.Certificate.SharedKeys.v08206, maskMove158), (EN.Certificate.SharedKeys.v14566,
       maskMove373)]⟩,
     ⟨(blockIndex 38), (blockIndex 39), mark38, mark39, template97, [
       (EN.Certificate.SharedKeys.v08221, maskMove158), (EN.Certificate.SharedKeys.v14591,
       maskMove373)]⟩,
     ⟨(blockIndex 38), (blockIndex 58), mark38, mark58, template98, [
       (EN.Certificate.SharedKeys.v10904, maskMove171), (EN.Certificate.SharedKeys.v15082,
       maskMove386)]⟩,
     ⟨(blockIndex 38), (blockIndex 60), mark38, mark60, template98, [
       (EN.Certificate.SharedKeys.v10928, maskMove171), (EN.Certificate.SharedKeys.v15087,
       maskMove386)]⟩,
     ⟨(blockIndex 38), (blockIndex 61), mark38, mark61, template99, [
       (EN.Certificate.SharedKeys.v10757, maskMove178), (EN.Certificate.SharedKeys.v14904,
       maskMove392)]⟩,
     ⟨(blockIndex 38), (blockIndex 62), mark38, mark62, template99, [
       (EN.Certificate.SharedKeys.v10841, maskMove179), (EN.Certificate.SharedKeys.v14978,
       maskMove393)]⟩,
     ⟨(blockIndex 38), (blockIndex 63), mark38, mark63, template99, [
       (EN.Certificate.SharedKeys.v10862, maskMove179), (EN.Certificate.SharedKeys.v15006,
       maskMove393)]⟩,
     ⟨(blockIndex 38), (blockIndex 64), mark38, mark64, template99, [
       (EN.Certificate.SharedKeys.v10749, maskMove179), (EN.Certificate.SharedKeys.v14896,
       maskMove393)]⟩,
     ⟨(blockIndex 38), (blockIndex 65), mark38, mark65, template99, [
       (EN.Certificate.SharedKeys.v10803, maskMove179), (EN.Certificate.SharedKeys.v14971,
       maskMove393)]⟩,
     ⟨(blockIndex 38), (blockIndex 66), mark38, mark66, template99, [
       (EN.Certificate.SharedKeys.v10835, maskMove179), (EN.Certificate.SharedKeys.v14965,
       maskMove393)]⟩,
     ⟨(blockIndex 38), (blockIndex 67), mark38, mark67, template99, [
       (EN.Certificate.SharedKeys.v10848, maskMove179), (EN.Certificate.SharedKeys.v14992,
       maskMove393)]⟩,
     ⟨(blockIndex 38), (blockIndex 68), mark38, mark68, template99, [
       (EN.Certificate.SharedKeys.v10855, maskMove179), (EN.Certificate.SharedKeys.v14985,
       maskMove393)]⟩,
     ⟨(blockIndex 38), (blockIndex 69), mark38, mark69, template100, [
       (EN.Certificate.SharedKeys.v11628, maskMove186), (EN.Certificate.SharedKeys.v15276,
       maskMove398)]⟩,
     ⟨(blockIndex 38), (blockIndex 70), mark38, mark70, template100, [
       (EN.Certificate.SharedKeys.v11672, maskMove184), (EN.Certificate.SharedKeys.v15330,
       maskMove396)]⟩,
     ⟨(blockIndex 38), (blockIndex 71), mark38, mark71, template100, [
       (EN.Certificate.SharedKeys.v11717, maskMove184), (EN.Certificate.SharedKeys.v15380,
       maskMove398)]⟩,
     ⟨(blockIndex 38), (blockIndex 72), mark38, mark72, template100, [
       (EN.Certificate.SharedKeys.v11717, maskMove185), (EN.Certificate.SharedKeys.v15337,
       maskMove397)]⟩,
     ⟨(blockIndex 38), (blockIndex 73), mark38, mark73, template100, [
       (EN.Certificate.SharedKeys.v11653, maskMove186), (EN.Certificate.SharedKeys.v15305,
       maskMove398)]⟩,
     ⟨(blockIndex 38), (blockIndex 74), mark38, mark74, template100, [
       (EN.Certificate.SharedKeys.v11698, maskMove186), (EN.Certificate.SharedKeys.v15369,
       maskMove398)]⟩,
     ⟨(blockIndex 38), (blockIndex 75), mark38, mark75, template100, [
       (EN.Certificate.SharedKeys.v11698, maskMove187), (EN.Certificate.SharedKeys.v15312,
       maskMove399)]⟩,
     ⟨(blockIndex 38), (blockIndex 76), mark38, mark76, template100, [
       (EN.Certificate.SharedKeys.v11748, maskMove186), (EN.Certificate.SharedKeys.v15393,
       maskMove398)]⟩,
     ⟨(blockIndex 38), (blockIndex 77), mark38, mark77, template100, [
       (EN.Certificate.SharedKeys.v11748, maskMove187), (EN.Certificate.SharedKeys.v15386,
       maskMove398)]⟩] (by checked_rfl)

end Representatives1696

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives1728


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 116), mark38, mark116, template101, [
      (EN.Certificate.SharedKeys.v13405, maskMove250), (EN.Certificate.SharedKeys.v15438,
      maskMove467)]⟩,
     ⟨(blockIndex 38), (blockIndex 117), mark38, mark117, template101, [
       (EN.Certificate.SharedKeys.v13442, maskMove249), (EN.Certificate.SharedKeys.v15480,
       maskMove466)]⟩,
     ⟨(blockIndex 38), (blockIndex 119), mark38, mark119, template101, [
       (EN.Certificate.SharedKeys.v13431, maskMove250), (EN.Certificate.SharedKeys.v15469,
       maskMove467)]⟩,
     ⟨(blockIndex 38), (blockIndex 121), mark38, mark121, template101, [
       (EN.Certificate.SharedKeys.v13413, maskMove253), (EN.Certificate.SharedKeys.v15442,
       maskMove470)]⟩,
     ⟨(blockIndex 38), (blockIndex 122), mark38, mark122, template101, [
       (EN.Certificate.SharedKeys.v13456, maskMove252), (EN.Certificate.SharedKeys.v15498,
       maskMove469)]⟩,
     ⟨(blockIndex 38), (blockIndex 124), mark38, mark124, template102, [
       (EN.Certificate.SharedKeys.v14088, maskMove258), (EN.Certificate.SharedKeys.v15545,
       maskMove479)]⟩,
     ⟨(blockIndex 38), (blockIndex 125), mark38, mark125, template102, [
       (EN.Certificate.SharedKeys.v14149, maskMove258), (EN.Certificate.SharedKeys.v15602,
       maskMove479)]⟩,
     ⟨(blockIndex 38), (blockIndex 127), mark38, mark127, template102, [
       (EN.Certificate.SharedKeys.v14195, maskMove258), (EN.Certificate.SharedKeys.v15558,
       maskMove481)]⟩,
     ⟨(blockIndex 38), (blockIndex 128), mark38, mark128, template102, [
       (EN.Certificate.SharedKeys.v14260, maskMove258), (EN.Certificate.SharedKeys.v15651,
       maskMove479)]⟩,
     ⟨(blockIndex 38), (blockIndex 130), mark38, mark130, template102, [
       (EN.Certificate.SharedKeys.v14293, maskMove258), (EN.Certificate.SharedKeys.v15693,
       maskMove479)]⟩,
     ⟨(blockIndex 38), (blockIndex 131), mark38, mark131, template102, [
       (EN.Certificate.SharedKeys.v14300, maskMove258), (EN.Certificate.SharedKeys.v15669,
       maskMove481)]⟩,
     ⟨(blockIndex 38), (blockIndex 133), mark38, mark133, template103, [
       (EN.Certificate.SharedKeys.v14074, maskMove271), (EN.Certificate.SharedKeys.v15531,
       maskMove494)]⟩,
     ⟨(blockIndex 38), (blockIndex 134), mark38, mark134, template103, [
       (EN.Certificate.SharedKeys.v14220, maskMove271), (EN.Certificate.SharedKeys.v15619,
       maskMove494)]⟩,
     ⟨(blockIndex 38), (blockIndex 136), mark38, mark136, template103, [
       (EN.Certificate.SharedKeys.v14127, maskMove271), (EN.Certificate.SharedKeys.v15580,
       maskMove496)]⟩,
     ⟨(blockIndex 38), (blockIndex 138), mark38, mark138, template103, [
       (EN.Certificate.SharedKeys.v14181, maskMove271), (EN.Certificate.SharedKeys.v15530,
       maskMove496)]⟩,
     ⟨(blockIndex 38), (blockIndex 139), mark38, mark139, template103, [
       (EN.Certificate.SharedKeys.v14232, maskMove271), (EN.Certificate.SharedKeys.v15630,
       maskMove496)]⟩,
     ⟨(blockIndex 38), (blockIndex 140), mark38, mark140, template103, [
       (EN.Certificate.SharedKeys.v14239, maskMove271), (EN.Certificate.SharedKeys.v15618,
       maskMove496)]⟩,
     ⟨(blockIndex 38), (blockIndex 142), mark38, mark142, template104, [
       (EN.Certificate.SharedKeys.v14412, maskMove290), (EN.Certificate.SharedKeys.v15720,
       maskMove508)]⟩,
     ⟨(blockIndex 38), (blockIndex 143), mark38, mark143, template104, [
       (EN.Certificate.SharedKeys.v14452, maskMove287), (EN.Certificate.SharedKeys.v15772,
       maskMove506)]⟩,
     ⟨(blockIndex 38), (blockIndex 145), mark38, mark145, template104, [
       (EN.Certificate.SharedKeys.v14452, maskMove289), (EN.Certificate.SharedKeys.v15732,
       maskMove510)]⟩,
     ⟨(blockIndex 38), (blockIndex 146), mark38, mark146, template104, [
       (EN.Certificate.SharedKeys.v14435, maskMove290), (EN.Certificate.SharedKeys.v15753,
       maskMove512)]⟩,
     ⟨(blockIndex 38), (blockIndex 148), mark38, mark148, template104, [
       (EN.Certificate.SharedKeys.v14435, maskMove293), (EN.Certificate.SharedKeys.v15719,
       maskMove512)]⟩,
     ⟨(blockIndex 38), (blockIndex 149), mark38, mark149, template104, [
       (EN.Certificate.SharedKeys.v14479, maskMove290), (EN.Certificate.SharedKeys.v15792,
       maskMove512)]⟩,
     ⟨(blockIndex 38), (blockIndex 150), mark38, mark150, template104, [
       (EN.Certificate.SharedKeys.v14479, maskMove291), (EN.Certificate.SharedKeys.v15770,
       maskMove513)]⟩,
     ⟨(blockIndex 38), (blockIndex 152), mark38, mark152, template105, [
       (EN.Certificate.SharedKeys.v03314, maskMove36)]⟩,
     ⟨(blockIndex 38), (blockIndex 153), mark38, mark153, template105, [
       (EN.Certificate.SharedKeys.v03437, maskMove34)]⟩,
     ⟨(blockIndex 38), (blockIndex 155), mark38, mark155, template105, [
       (EN.Certificate.SharedKeys.v03382, maskMove36)]⟩,
     ⟨(blockIndex 38), (blockIndex 157), mark38, mark157, template105, [
       (EN.Certificate.SharedKeys.v03499, maskMove36)]⟩,
     ⟨(blockIndex 39), (blockIndex 39), mark39, mark39, template97, [
       (EN.Certificate.SharedKeys.v08226, maskMove158), (EN.Certificate.SharedKeys.v14596,
       maskMove371)]⟩,
     ⟨(blockIndex 39), (blockIndex 58), mark39, mark58, template98, [
       (EN.Certificate.SharedKeys.v10909, maskMove171), (EN.Certificate.SharedKeys.v15113,
       maskMove386)]⟩,
     ⟨(blockIndex 39), (blockIndex 61), mark39, mark61, template99, [
       (EN.Certificate.SharedKeys.v10785, maskMove178), (EN.Certificate.SharedKeys.v14946,
       maskMove392)]⟩,
     ⟨(blockIndex 39), (blockIndex 62), mark39, mark62, template99, [
       (EN.Certificate.SharedKeys.v10881, maskMove179), (EN.Certificate.SharedKeys.v15061,
       maskMove393)]⟩] (by checked_rfl)

end Representatives1728

namespace Representatives1760


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 63), mark39, mark63, template99, [
      (EN.Certificate.SharedKeys.v10908, maskMove179), (EN.Certificate.SharedKeys.v15112,
      maskMove393)]⟩,
     ⟨(blockIndex 39), (blockIndex 64), mark39, mark64, template99, [
       (EN.Certificate.SharedKeys.v10770, maskMove179), (EN.Certificate.SharedKeys.v14931,
       maskMove393)]⟩,
     ⟨(blockIndex 39), (blockIndex 65), mark39, mark65, template99, [
       (EN.Certificate.SharedKeys.v10815, maskMove179), (EN.Certificate.SharedKeys.v15037,
       maskMove393)]⟩,
     ⟨(blockIndex 39), (blockIndex 66), mark39, mark66, template99, [
       (EN.Certificate.SharedKeys.v10863, maskMove178), (EN.Certificate.SharedKeys.v15007,
       maskMove392)]⟩,
     ⟨(blockIndex 39), (blockIndex 67), mark39, mark67, template99, [
       (EN.Certificate.SharedKeys.v10895, maskMove179), (EN.Certificate.SharedKeys.v15106,
       maskMove393)]⟩,
     ⟨(blockIndex 39), (blockIndex 68), mark39, mark68, template99, [
       (EN.Certificate.SharedKeys.v10902, maskMove179), (EN.Certificate.SharedKeys.v15080,
       maskMove393)]⟩,
     ⟨(blockIndex 39), (blockIndex 69), mark39, mark69, template100, [
       (EN.Certificate.SharedKeys.v11635, maskMove186), (EN.Certificate.SharedKeys.v15287,
       maskMove398)]⟩,
     ⟨(blockIndex 39), (blockIndex 70), mark39, mark70, template100, [
       (EN.Certificate.SharedKeys.v11679, maskMove184), (EN.Certificate.SharedKeys.v15351,
       maskMove396)]⟩,
     ⟨(blockIndex 39), (blockIndex 71), mark39, mark71, template100, [
       (EN.Certificate.SharedKeys.v11724, maskMove184), (EN.Certificate.SharedKeys.v15401,
       maskMove397)]⟩,
     ⟨(blockIndex 39), (blockIndex 72), mark39, mark72, template100, [
       (EN.Certificate.SharedKeys.v11731, maskMove185), (EN.Certificate.SharedKeys.v15358,
       maskMove397)]⟩,
     ⟨(blockIndex 39), (blockIndex 73), mark39, mark73, template100, [
       (EN.Certificate.SharedKeys.v11678, maskMove186), (EN.Certificate.SharedKeys.v15350,
       maskMove398)]⟩,
     ⟨(blockIndex 39), (blockIndex 74), mark39, mark74, template100, [
       (EN.Certificate.SharedKeys.v11723, maskMove186), (EN.Certificate.SharedKeys.v15400,
       maskMove399)]⟩,
     ⟨(blockIndex 39), (blockIndex 75), mark39, mark75, template100, [
       (EN.Certificate.SharedKeys.v11730, maskMove187), (EN.Certificate.SharedKeys.v15357,
       maskMove399)]⟩,
     ⟨(blockIndex 39), (blockIndex 76), mark39, mark76, template100, [
       (EN.Certificate.SharedKeys.v11755, maskMove186), (EN.Certificate.SharedKeys.v15417,
       maskMove398)]⟩,
     ⟨(blockIndex 39), (blockIndex 77), mark39, mark77, template100, [
       (EN.Certificate.SharedKeys.v11760, maskMove186), (EN.Certificate.SharedKeys.v15411,
       maskMove398)]⟩,
     ⟨(blockIndex 39), (blockIndex 116), mark39, mark116, template101, [
       (EN.Certificate.SharedKeys.v13409, maskMove253), (EN.Certificate.SharedKeys.v15453,
       maskMove470)]⟩,
     ⟨(blockIndex 39), (blockIndex 117), mark39, mark117, template101, [
       (EN.Certificate.SharedKeys.v13398, maskMove251), (EN.Certificate.SharedKeys.v15430,
       maskMove468)]⟩,
     ⟨(blockIndex 39), (blockIndex 119), mark39, mark119, template101, [
       (EN.Certificate.SharedKeys.v13397, maskMove252), (EN.Certificate.SharedKeys.v15429,
       maskMove469)]⟩,
     ⟨(blockIndex 39), (blockIndex 121), mark39, mark121, template101, [
       (EN.Certificate.SharedKeys.v13392, maskMove253), (EN.Certificate.SharedKeys.v15424,
       maskMove470)]⟩,
     ⟨(blockIndex 39), (blockIndex 122), mark39, mark122, template101, [
       (EN.Certificate.SharedKeys.v13404, maskMove252), (EN.Certificate.SharedKeys.v15436,
       maskMove469)]⟩,
     ⟨(blockIndex 39), (blockIndex 124), mark39, mark124, template102, [
       (EN.Certificate.SharedKeys.v14094, maskMove258), (EN.Certificate.SharedKeys.v15564,
       maskMove479)]⟩,
     ⟨(blockIndex 39), (blockIndex 125), mark39, mark125, template102, [
       (EN.Certificate.SharedKeys.v14156, maskMove258), (EN.Certificate.SharedKeys.v15608,
       maskMove479)]⟩,
     ⟨(blockIndex 39), (blockIndex 127), mark39, mark127, template102, [
       (EN.Certificate.SharedKeys.v14201, maskMove258), (EN.Certificate.SharedKeys.v15564,
       maskMove481)]⟩,
     ⟨(blockIndex 39), (blockIndex 128), mark39, mark128, template102, [
       (EN.Certificate.SharedKeys.v14267, maskMove258), (EN.Certificate.SharedKeys.v15676,
       maskMove479)]⟩,
     ⟨(blockIndex 39), (blockIndex 130), mark39, mark130, template102, [
       (EN.Certificate.SharedKeys.v14306, maskMove258), (EN.Certificate.SharedKeys.v15698,
       maskMove479)]⟩,
     ⟨(blockIndex 39), (blockIndex 131), mark39, mark131, template102, [
       (EN.Certificate.SharedKeys.v14313, maskMove258), (EN.Certificate.SharedKeys.v15676,
       maskMove481)]⟩,
     ⟨(blockIndex 39), (blockIndex 133), mark39, mark133, template103, [
       (EN.Certificate.SharedKeys.v14093, maskMove271), (EN.Certificate.SharedKeys.v15563,
       maskMove494)]⟩,
     ⟨(blockIndex 39), (blockIndex 134), mark39, mark134, template103, [
       (EN.Certificate.SharedKeys.v14266, maskMove271), (EN.Certificate.SharedKeys.v15675,
       maskMove494)]⟩,
     ⟨(blockIndex 39), (blockIndex 136), mark39, mark136, template103, [
       (EN.Certificate.SharedKeys.v14155, maskMove271), (EN.Certificate.SharedKeys.v15607,
       maskMove496)]⟩,
     ⟨(blockIndex 39), (blockIndex 138), mark39, mark138, template103, [
       (EN.Certificate.SharedKeys.v14200, maskMove271), (EN.Certificate.SharedKeys.v15562,
       maskMove496)]⟩,
     ⟨(blockIndex 39), (blockIndex 139), mark39, mark139, template103, [
       (EN.Certificate.SharedKeys.v14305, maskMove271), (EN.Certificate.SharedKeys.v15697,
       maskMove496)]⟩,
     ⟨(blockIndex 39), (blockIndex 140), mark39, mark140, template103, [
       (EN.Certificate.SharedKeys.v14312, maskMove271), (EN.Certificate.SharedKeys.v15674,
       maskMove496)]⟩] (by checked_rfl)

end Representatives1760

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives1792


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 142), mark39, mark142, template104, [
      (EN.Certificate.SharedKeys.v14418, maskMove290), (EN.Certificate.SharedKeys.v15737,
      maskMove508)]⟩,
     ⟨(blockIndex 39), (blockIndex 143), mark39, mark143, template104, [
       (EN.Certificate.SharedKeys.v14459, maskMove287), (EN.Certificate.SharedKeys.v15778,
       maskMove506)]⟩,
     ⟨(blockIndex 39), (blockIndex 145), mark39, mark145, template104, [
       (EN.Certificate.SharedKeys.v14465, maskMove289), (EN.Certificate.SharedKeys.v15737,
       maskMove510)]⟩,
     ⟨(blockIndex 39), (blockIndex 146), mark39, mark146, template104, [
       (EN.Certificate.SharedKeys.v14458, maskMove290), (EN.Certificate.SharedKeys.v15777,
       maskMove512)]⟩,
     ⟨(blockIndex 39), (blockIndex 148), mark39, mark148, template104, [
       (EN.Certificate.SharedKeys.v14464, maskMove293), (EN.Certificate.SharedKeys.v15736,
       maskMove513)]⟩,
     ⟨(blockIndex 39), (blockIndex 149), mark39, mark149, template104, [
       (EN.Certificate.SharedKeys.v14485, maskMove290), (EN.Certificate.SharedKeys.v15797,
       maskMove513)]⟩,
     ⟨(blockIndex 39), (blockIndex 150), mark39, mark150, template104, [
       (EN.Certificate.SharedKeys.v14490, maskMove290), (EN.Certificate.SharedKeys.v15777,
       maskMove513)]⟩,
     ⟨(blockIndex 39), (blockIndex 152), mark39, mark152, template105, [
       (EN.Certificate.SharedKeys.v03330, maskMove36)]⟩,
     ⟨(blockIndex 39), (blockIndex 153), mark39, mark153, template105, [
       (EN.Certificate.SharedKeys.v03458, maskMove34)]⟩,
     ⟨(blockIndex 39), (blockIndex 155), mark39, mark155, template105, [
       (EN.Certificate.SharedKeys.v03453, maskMove36)]⟩,
     ⟨(blockIndex 39), (blockIndex 157), mark39, mark157, template105, [
       (EN.Certificate.SharedKeys.v03515, maskMove36)]⟩,
     ⟨(blockIndex 61), (blockIndex 61), mark61, mark61, template109, [
       (EN.Certificate.SharedKeys.v08160, maskMove188), (EN.Certificate.SharedKeys.v14555,
       maskMove400)]⟩,
     ⟨(blockIndex 61), (blockIndex 62), mark61, mark62, template109, [
       (EN.Certificate.SharedKeys.v08178, maskMove188), (EN.Certificate.SharedKeys.v14571,
       maskMove400)]⟩,
     ⟨(blockIndex 61), (blockIndex 63), mark61, mark63, template109, [
       (EN.Certificate.SharedKeys.v08194, maskMove188), (EN.Certificate.SharedKeys.v14584,
       maskMove400)]⟩,
     ⟨(blockIndex 61), (blockIndex 64), mark61, mark64, template109, [
       (EN.Certificate.SharedKeys.v08144, maskMove188), (EN.Certificate.SharedKeys.v14545,
       maskMove400)]⟩,
     ⟨(blockIndex 61), (blockIndex 65), mark61, mark65, template109, [
       (EN.Certificate.SharedKeys.v08165, maskMove190), (EN.Certificate.SharedKeys.v14564,
       maskMove405)]⟩,
     ⟨(blockIndex 61), (blockIndex 66), mark61, mark66, template109, [
       (EN.Certificate.SharedKeys.v08172, maskMove189), (EN.Certificate.SharedKeys.v14560,
       maskMove401)]⟩,
     ⟨(blockIndex 61), (blockIndex 67), mark61, mark67, template109, [
       (EN.Certificate.SharedKeys.v08182, maskMove192), (EN.Certificate.SharedKeys.v14578,
       maskMove407)]⟩,
     ⟨(blockIndex 61), (blockIndex 68), mark61, mark68, template109, [
       (EN.Certificate.SharedKeys.v08188, maskMove189), (EN.Certificate.SharedKeys.v14575,
       maskMove402)]⟩,
     ⟨(blockIndex 61), (blockIndex 69), mark61, mark69, template110, [
       (EN.Certificate.SharedKeys.v11639, maskMove193), (EN.Certificate.SharedKeys.v15292,
       maskMove408)]⟩,
     ⟨(blockIndex 61), (blockIndex 70), mark61, mark70, template110, [
       (EN.Certificate.SharedKeys.v11658, maskMove193), (EN.Certificate.SharedKeys.v15318,
       maskMove408)]⟩,
     ⟨(blockIndex 61), (blockIndex 71), mark61, mark71, template110, [
       (EN.Certificate.SharedKeys.v11677, maskMove193), (EN.Certificate.SharedKeys.v15349,
       maskMove408)]⟩,
     ⟨(blockIndex 61), (blockIndex 72), mark61, mark72, template110, [
       (EN.Certificate.SharedKeys.v11677, maskMove194), (EN.Certificate.SharedKeys.v15342,
       maskMove408)]⟩,
     ⟨(blockIndex 61), (blockIndex 73), mark61, mark73, template110, [
       (EN.Certificate.SharedKeys.v11614, maskMove193), (EN.Certificate.SharedKeys.v15268,
       maskMove408)]⟩,
     ⟨(blockIndex 61), (blockIndex 74), mark61, mark74, template110, [
       (EN.Certificate.SharedKeys.v11646, maskMove193), (EN.Certificate.SharedKeys.v15311,
       maskMove408)]⟩,
     ⟨(blockIndex 61), (blockIndex 75), mark61, mark75, template110, [
       (EN.Certificate.SharedKeys.v11646, maskMove194), (EN.Certificate.SharedKeys.v15297,
       maskMove410)]⟩,
     ⟨(blockIndex 61), (blockIndex 76), mark61, mark76, template110, [
       (EN.Certificate.SharedKeys.v11664, maskMove193), (EN.Certificate.SharedKeys.v15335,
       maskMove408)]⟩,
     ⟨(blockIndex 61), (blockIndex 77), mark61, mark77, template110, [
       (EN.Certificate.SharedKeys.v11664, maskMove194), (EN.Certificate.SharedKeys.v15322,
       maskMove411)]⟩,
     ⟨(blockIndex 61), (blockIndex 99), mark61, mark99, template111, [
       (EN.Certificate.SharedKeys.v10796, maskMove237), (EN.Certificate.SharedKeys.v15017,
       maskMove443)]⟩,
     ⟨(blockIndex 61), (blockIndex 100), mark61, mark100, template111, [
       (EN.Certificate.SharedKeys.v10814, maskMove237), (EN.Certificate.SharedKeys.v15034,
       maskMove443)]⟩,
     ⟨(blockIndex 61), (blockIndex 101), mark61, mark101, template111, [
       (EN.Certificate.SharedKeys.v10814, maskMove238), (EN.Certificate.SharedKeys.v15034,
       maskMove444)]⟩,
     ⟨(blockIndex 61), (blockIndex 102), mark61, mark102, template111, [
       (EN.Certificate.SharedKeys.v10741, maskMove237), (EN.Certificate.SharedKeys.v14907,
       maskMove443)]⟩] (by checked_rfl)

end Representatives1792

namespace Representatives1824


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 103), mark61, mark103, template111, [
      (EN.Certificate.SharedKeys.v10741, maskMove238), (EN.Certificate.SharedKeys.v14907,
      maskMove444)]⟩,
     ⟨(blockIndex 61), (blockIndex 104), mark61, mark104, template111, [
       (EN.Certificate.SharedKeys.v10802, maskMove237), (EN.Certificate.SharedKeys.v14968,
       maskMove443)]⟩,
     ⟨(blockIndex 61), (blockIndex 105), mark61, mark105, template111, [
       (EN.Certificate.SharedKeys.v10808, maskMove237), (EN.Certificate.SharedKeys.v15022,
       maskMove443)]⟩,
     ⟨(blockIndex 61), (blockIndex 106), mark61, mark106, template111, [
       (EN.Certificate.SharedKeys.v10821, maskMove238), (EN.Certificate.SharedKeys.v15027,
       maskMove444)]⟩,
     ⟨(blockIndex 61), (blockIndex 107), mark61, mark107, template112, [
       (EN.Certificate.SharedKeys.v14106, maskMove239), (EN.Certificate.SharedKeys.v15568,
       maskMove445)]⟩,
     ⟨(blockIndex 61), (blockIndex 108), mark61, mark108, template112, [
       (EN.Certificate.SharedKeys.v14133, maskMove239), (EN.Certificate.SharedKeys.v15585,
       maskMove445)]⟩,
     ⟨(blockIndex 61), (blockIndex 109), mark61, mark109, template112, [
       (EN.Certificate.SharedKeys.v14154, maskMove239), (EN.Certificate.SharedKeys.v15606,
       maskMove445)]⟩,
     ⟨(blockIndex 61), (blockIndex 110), mark61, mark110, template112, [
       (EN.Certificate.SharedKeys.v14161, maskMove239), (EN.Certificate.SharedKeys.v15585,
       maskMove446)]⟩,
     ⟨(blockIndex 61), (blockIndex 111), mark61, mark111, template112, [
       (EN.Certificate.SharedKeys.v14061, maskMove239), (EN.Certificate.SharedKeys.v15523,
       maskMove445)]⟩,
     ⟨(blockIndex 61), (blockIndex 112), mark61, mark112, template112, [
       (EN.Certificate.SharedKeys.v14112, maskMove240), (EN.Certificate.SharedKeys.v15573,
       maskMove447)]⟩,
     ⟨(blockIndex 61), (blockIndex 113), mark61, mark113, template112, [
       (EN.Certificate.SharedKeys.v14119, maskMove239), (EN.Certificate.SharedKeys.v15523,
       maskMove446)]⟩,
     ⟨(blockIndex 61), (blockIndex 114), mark61, mark114, template112, [
       (EN.Certificate.SharedKeys.v14140, maskMove239), (EN.Certificate.SharedKeys.v15592,
       maskMove445)]⟩,
     ⟨(blockIndex 61), (blockIndex 115), mark61, mark115, template112, [
       (EN.Certificate.SharedKeys.v14168, maskMove239), (EN.Certificate.SharedKeys.v15592,
       maskMove446)]⟩,
     ⟨(blockIndex 61), (blockIndex 116), mark61, mark116, template113, [
       (EN.Certificate.SharedKeys.v10894, maskMove294), (EN.Certificate.SharedKeys.v15103,
       maskMove515)]⟩,
     ⟨(blockIndex 61), (blockIndex 118), mark61, mark118, template113, [
       (EN.Certificate.SharedKeys.v10907, maskMove294), (EN.Certificate.SharedKeys.v15110,
       maskMove515)]⟩,
     ⟨(blockIndex 61), (blockIndex 119), mark61, mark119, template113, [
       (EN.Certificate.SharedKeys.v10769, maskMove294), (EN.Certificate.SharedKeys.v14928,
       maskMove515)]⟩,
     ⟨(blockIndex 61), (blockIndex 120), mark61, mark120, template113, [
       (EN.Certificate.SharedKeys.v10880, maskMove294), (EN.Certificate.SharedKeys.v15058,
       maskMove515)]⟩,
     ⟨(blockIndex 61), (blockIndex 121), mark61, mark121, template113, [
       (EN.Certificate.SharedKeys.v10783, maskMove295), (EN.Certificate.SharedKeys.v14942,
       maskMove516)]⟩,
     ⟨(blockIndex 61), (blockIndex 122), mark61, mark122, template113, [
       (EN.Certificate.SharedKeys.v10847, maskMove294), (EN.Certificate.SharedKeys.v14989,
       maskMove515)]⟩,
     ⟨(blockIndex 61), (blockIndex 123), mark61, mark123, template113, [
       (EN.Certificate.SharedKeys.v10913, maskMove294), (EN.Certificate.SharedKeys.v15089,
       maskMove516)]⟩,
     ⟨(blockIndex 61), (blockIndex 124), mark61, mark124, template114, [
       (EN.Certificate.SharedKeys.v14245, maskMove296), (EN.Certificate.SharedKeys.v15635,
       maskMove517)]⟩,
     ⟨(blockIndex 61), (blockIndex 125), mark61, mark125, template114, [
       (EN.Certificate.SharedKeys.v14133, maskMove296), (EN.Certificate.SharedKeys.v15585,
       maskMove517)]⟩,
     ⟨(blockIndex 61), (blockIndex 126), mark61, mark126, template114, [
       (EN.Certificate.SharedKeys.v14265, maskMove296), (EN.Certificate.SharedKeys.v15673,
       maskMove517)]⟩,
     ⟨(blockIndex 61), (blockIndex 127), mark61, mark127, template114, [
       (EN.Certificate.SharedKeys.v14272, maskMove296), (EN.Certificate.SharedKeys.v15655,
       maskMove517)]⟩,
     ⟨(blockIndex 61), (blockIndex 128), mark61, mark128, template114, [
       (EN.Certificate.SharedKeys.v14080, maskMove296), (EN.Certificate.SharedKeys.v15536,
       maskMove517)]⟩,
     ⟨(blockIndex 61), (blockIndex 129), mark61, mark129, template114, [
       (EN.Certificate.SharedKeys.v14251, maskMove297), (EN.Certificate.SharedKeys.v15641,
       maskMove519)]⟩,
     ⟨(blockIndex 61), (blockIndex 130), mark61, mark130, template114, [
       (EN.Certificate.SharedKeys.v14139, maskMove297), (EN.Certificate.SharedKeys.v15591,
       maskMove519)]⟩,
     ⟨(blockIndex 61), (blockIndex 131), mark61, mark131, template114, [
       (EN.Certificate.SharedKeys.v14187, maskMove296), (EN.Certificate.SharedKeys.v15549,
       maskMove518)]⟩,
     ⟨(blockIndex 61), (blockIndex 132), mark61, mark132, template114, [
       (EN.Certificate.SharedKeys.v14279, maskMove296), (EN.Certificate.SharedKeys.v15660,
       maskMove520)]⟩,
     ⟨(blockIndex 61), (blockIndex 133), mark61, mark133, template115, [
       (EN.Certificate.SharedKeys.v11683, maskMove301), (EN.Certificate.SharedKeys.v15361,
       maskMove527)]⟩,
     ⟨(blockIndex 61), (blockIndex 134), mark61, mark134, template115, [
       (EN.Certificate.SharedKeys.v11703, maskMove301), (EN.Certificate.SharedKeys.v15373,
       maskMove527)]⟩,
     ⟨(blockIndex 61), (blockIndex 135), mark61, mark135, template115, [
       (EN.Certificate.SharedKeys.v11721, maskMove301), (EN.Certificate.SharedKeys.v15397,
       maskMove527)]⟩] (by checked_rfl)

end Representatives1824

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives1856


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 136), mark61, mark136, template115, [
      (EN.Certificate.SharedKeys.v11620, maskMove301), (EN.Certificate.SharedKeys.v15273,
      maskMove527)]⟩,
     ⟨(blockIndex 61), (blockIndex 137), mark61, mark137, template115, [
       (EN.Certificate.SharedKeys.v11645, maskMove301), (EN.Certificate.SharedKeys.v15308,
       maskMove529)]⟩,
     ⟨(blockIndex 61), (blockIndex 138), mark61, mark138, template115, [
       (EN.Certificate.SharedKeys.v11689, maskMove303), (EN.Certificate.SharedKeys.v15302,
       maskMove527)]⟩,
     ⟨(blockIndex 61), (blockIndex 139), mark61, mark139, template115, [
       (EN.Certificate.SharedKeys.v11663, maskMove302), (EN.Certificate.SharedKeys.v15332,
       maskMove530)]⟩,
     ⟨(blockIndex 61), (blockIndex 140), mark61, mark140, template115, [
       (EN.Certificate.SharedKeys.v11708, maskMove304), (EN.Certificate.SharedKeys.v15326,
       maskMove528)]⟩,
     ⟨(blockIndex 61), (blockIndex 141), mark61, mark141, template115, [
       (EN.Certificate.SharedKeys.v11728, maskMove301), (EN.Certificate.SharedKeys.v15383,
       maskMove527)]⟩,
     ⟨(blockIndex 61), (blockIndex 142), mark61, mark142, template116, [
       (EN.Certificate.SharedKeys.v14422, maskMove309), (EN.Certificate.SharedKeys.v15741,
       maskMove541)]⟩,
     ⟨(blockIndex 61), (blockIndex 143), mark61, mark143, template116, [
       (EN.Certificate.SharedKeys.v14440, maskMove309), (EN.Certificate.SharedKeys.v15758,
       maskMove541)]⟩,
     ⟨(blockIndex 61), (blockIndex 144), mark61, mark144, template116, [
       (EN.Certificate.SharedKeys.v14457, maskMove309), (EN.Certificate.SharedKeys.v15776,
       maskMove541)]⟩,
     ⟨(blockIndex 61), (blockIndex 145), mark61, mark145, template116, [
       (EN.Certificate.SharedKeys.v14457, maskMove310), (EN.Certificate.SharedKeys.v15758,
       maskMove542)]⟩,
     ⟨(blockIndex 61), (blockIndex 146), mark61, mark146, template116, [
       (EN.Certificate.SharedKeys.v14406, maskMove309), (EN.Certificate.SharedKeys.v15712,
       maskMove541)]⟩,
     ⟨(blockIndex 61), (blockIndex 147), mark61, mark147, template116, [
       (EN.Certificate.SharedKeys.v14428, maskMove312), (EN.Certificate.SharedKeys.v15746,
       maskMove546)]⟩,
     ⟨(blockIndex 61), (blockIndex 148), mark61, mark148, template116, [
       (EN.Certificate.SharedKeys.v14428, maskMove313), (EN.Certificate.SharedKeys.v15712,
       maskMove542)]⟩,
     ⟨(blockIndex 61), (blockIndex 149), mark61, mark149, template116, [
       (EN.Certificate.SharedKeys.v14445, maskMove314), (EN.Certificate.SharedKeys.v15763,
       maskMove548)]⟩,
     ⟨(blockIndex 61), (blockIndex 150), mark61, mark150, template116, [
       (EN.Certificate.SharedKeys.v14445, maskMove315), (EN.Certificate.SharedKeys.v15725,
       maskMove545)]⟩,
     ⟨(blockIndex 61), (blockIndex 151), mark61, mark151, template116, [
       (EN.Certificate.SharedKeys.v14463, maskMove309), (EN.Certificate.SharedKeys.v15763,
       maskMove549)]⟩,
     ⟨(blockIndex 61), (blockIndex 152), mark61, mark152, template117, [
       (EN.Certificate.SharedKeys.v03341, maskMove48)]⟩,
     ⟨(blockIndex 61), (blockIndex 153), mark61, mark153, template117, [
       (EN.Certificate.SharedKeys.v03399, maskMove48)]⟩,
     ⟨(blockIndex 61), (blockIndex 154), mark61, mark154, template117, [
       (EN.Certificate.SharedKeys.v03449, maskMove48)]⟩,
     ⟨(blockIndex 61), (blockIndex 155), mark61, mark155, template117, [
       (EN.Certificate.SharedKeys.v03292, maskMove48)]⟩,
     ⟨(blockIndex 61), (blockIndex 156), mark61, mark156, template117, [
       (EN.Certificate.SharedKeys.v03359, maskMove50)]⟩,
     ⟨(blockIndex 61), (blockIndex 157), mark61, mark157, template117, [
       (EN.Certificate.SharedKeys.v03412, maskMove51)]⟩,
     ⟨(blockIndex 63), (blockIndex 63), mark63, mark63, template109, [
       (EN.Certificate.SharedKeys.v08225, maskMove190), (EN.Certificate.SharedKeys.v14594,
       maskMove405)]⟩,
     ⟨(blockIndex 63), (blockIndex 64), mark63, mark64, template109, [
       (EN.Certificate.SharedKeys.v08155, maskMove190), (EN.Certificate.SharedKeys.v14549,
       maskMove405)]⟩,
     ⟨(blockIndex 63), (blockIndex 65), mark63, mark65, template109, [
       (EN.Certificate.SharedKeys.v08193, maskMove190), (EN.Certificate.SharedKeys.v14582,
       maskMove405)]⟩,
     ⟨(blockIndex 63), (blockIndex 66), mark63, mark66, template109, [
       (EN.Certificate.SharedKeys.v08220, maskMove191), (EN.Certificate.SharedKeys.v14589,
       maskMove404)]⟩,
     ⟨(blockIndex 63), (blockIndex 69), mark63, mark69, template110, [
       (EN.Certificate.SharedKeys.v11677, maskMove193), (EN.Certificate.SharedKeys.v15349,
       maskMove408)]⟩,
     ⟨(blockIndex 63), (blockIndex 71), mark63, mark71, template110, [
       (EN.Certificate.SharedKeys.v11754, maskMove193), (EN.Certificate.SharedKeys.v15416,
       maskMove408)]⟩,
     ⟨(blockIndex 63), (blockIndex 72), mark63, mark72, template110, [
       (EN.Certificate.SharedKeys.v11759, maskMove193), (EN.Certificate.SharedKeys.v15410,
       maskMove408)]⟩,
     ⟨(blockIndex 63), (blockIndex 73), mark63, mark73, template110, [
       (EN.Certificate.SharedKeys.v11634, maskMove193), (EN.Certificate.SharedKeys.v15286,
       maskMove408)]⟩,
     ⟨(blockIndex 63), (blockIndex 74), mark63, mark74, template110, [
       (EN.Certificate.SharedKeys.v11722, maskMove193), (EN.Certificate.SharedKeys.v15398,
       maskMove410)]⟩,
     ⟨(blockIndex 63), (blockIndex 75), mark63, mark75, template110, [
       (EN.Certificate.SharedKeys.v11729, maskMove194), (EN.Certificate.SharedKeys.v15355,
       maskMove410)]⟩] (by checked_rfl)

end Representatives1856

namespace Representatives1888


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 100), mark63, mark100, template111, [
      (EN.Certificate.SharedKeys.v10907, maskMove237), (EN.Certificate.SharedKeys.v15110,
      maskMove443)]⟩,
     ⟨(blockIndex 63), (blockIndex 102), mark63, mark102, template111, [
       (EN.Certificate.SharedKeys.v10783, maskMove237), (EN.Certificate.SharedKeys.v14942,
       maskMove443)]⟩,
     ⟨(blockIndex 63), (blockIndex 103), mark63, mark103, template111, [
       (EN.Certificate.SharedKeys.v10769, maskMove238), (EN.Certificate.SharedKeys.v14928,
       maskMove444)]⟩,
     ⟨(blockIndex 63), (blockIndex 104), mark63, mark104, template111, [
       (EN.Certificate.SharedKeys.v10861, maskMove237), (EN.Certificate.SharedKeys.v15003,
       maskMove443)]⟩,
     ⟨(blockIndex 63), (blockIndex 105), mark63, mark105, template111, [
       (EN.Certificate.SharedKeys.v10880, maskMove238), (EN.Certificate.SharedKeys.v15058,
       maskMove444)]⟩,
     ⟨(blockIndex 63), (blockIndex 106), mark63, mark106, template111, [
       (EN.Certificate.SharedKeys.v10901, maskMove238), (EN.Certificate.SharedKeys.v15077,
       maskMove444)]⟩,
     ⟨(blockIndex 63), (blockIndex 107), mark63, mark107, template112, [
       (EN.Certificate.SharedKeys.v14154, maskMove239), (EN.Certificate.SharedKeys.v15606,
       maskMove445)]⟩,
     ⟨(blockIndex 63), (blockIndex 108), mark63, mark108, template112, [
       (EN.Certificate.SharedKeys.v14265, maskMove239), (EN.Certificate.SharedKeys.v15673,
       maskMove445)]⟩,
     ⟨(blockIndex 63), (blockIndex 109), mark63, mark109, template112, [
       (EN.Certificate.SharedKeys.v14304, maskMove240), (EN.Certificate.SharedKeys.v15696,
       maskMove447)]⟩,
     ⟨(blockIndex 63), (blockIndex 110), mark63, mark110, template112, [
       (EN.Certificate.SharedKeys.v14311, maskMove239), (EN.Certificate.SharedKeys.v15673,
       maskMove446)]⟩,
     ⟨(blockIndex 63), (blockIndex 111), mark63, mark111, template112, [
       (EN.Certificate.SharedKeys.v14092, maskMove240), (EN.Certificate.SharedKeys.v15561,
       maskMove447)]⟩,
     ⟨(blockIndex 63), (blockIndex 112), mark63, mark112, template112, [
       (EN.Certificate.SharedKeys.v14153, maskMove240), (EN.Certificate.SharedKeys.v15605,
       maskMove447)]⟩,
     ⟨(blockIndex 63), (blockIndex 113), mark63, mark113, template112, [
       (EN.Certificate.SharedKeys.v14199, maskMove240), (EN.Certificate.SharedKeys.v15561,
       maskMove448)]⟩,
     ⟨(blockIndex 63), (blockIndex 114), mark63, mark114, template112, [
       (EN.Certificate.SharedKeys.v14264, maskMove240), (EN.Certificate.SharedKeys.v15672,
       maskMove447)]⟩,
     ⟨(blockIndex 63), (blockIndex 115), mark63, mark115, template112, [
       (EN.Certificate.SharedKeys.v14310, maskMove240), (EN.Certificate.SharedKeys.v15672,
       maskMove448)]⟩,
     ⟨(blockIndex 63), (blockIndex 133), mark63, mark133, template115, [
       (EN.Certificate.SharedKeys.v11721, maskMove301), (EN.Certificate.SharedKeys.v15397,
       maskMove527)]⟩,
     ⟨(blockIndex 63), (blockIndex 135), mark63, mark135, template115, [
       (EN.Certificate.SharedKeys.v11753, maskMove301), (EN.Certificate.SharedKeys.v15413,
       maskMove529)]⟩,
     ⟨(blockIndex 63), (blockIndex 136), mark63, mark136, template115, [
       (EN.Certificate.SharedKeys.v11633, maskMove301), (EN.Certificate.SharedKeys.v15283,
       maskMove529)]⟩,
     ⟨(blockIndex 63), (blockIndex 137), mark63, mark137, template115, [
       (EN.Certificate.SharedKeys.v11676, maskMove301), (EN.Certificate.SharedKeys.v15346,
       maskMove529)]⟩,
     ⟨(blockIndex 63), (blockIndex 138), mark63, mark138, template115, [
       (EN.Certificate.SharedKeys.v11727, maskMove303), (EN.Certificate.SharedKeys.v15354,
       maskMove527)]⟩,
     ⟨(blockIndex 63), (blockIndex 141), mark63, mark141, template115, [
       (EN.Certificate.SharedKeys.v11758, maskMove303), (EN.Certificate.SharedKeys.v15407,
       maskMove529)]⟩,
     ⟨(blockIndex 63), (blockIndex 142), mark63, mark142, template116, [
       (EN.Certificate.SharedKeys.v14457, maskMove309), (EN.Certificate.SharedKeys.v15776,
       maskMove541)]⟩,
     ⟨(blockIndex 63), (blockIndex 144), mark63, mark144, template116, [
       (EN.Certificate.SharedKeys.v14484, maskMove312), (EN.Certificate.SharedKeys.v15796,
       maskMove546)]⟩,
     ⟨(blockIndex 63), (blockIndex 145), mark63, mark145, template116, [
       (EN.Certificate.SharedKeys.v14489, maskMove309), (EN.Certificate.SharedKeys.v15776,
       maskMove544)]⟩,
     ⟨(blockIndex 63), (blockIndex 146), mark63, mark146, template116, [
       (EN.Certificate.SharedKeys.v14417, maskMove312), (EN.Certificate.SharedKeys.v15735,
       maskMove546)]⟩,
     ⟨(blockIndex 63), (blockIndex 147), mark63, mark147, template116, [
       (EN.Certificate.SharedKeys.v14456, maskMove312), (EN.Certificate.SharedKeys.v15775,
       maskMove546)]⟩,
     ⟨(blockIndex 63), (blockIndex 148), mark63, mark148, template116, [
       (EN.Certificate.SharedKeys.v14462, maskMove317), (EN.Certificate.SharedKeys.v15735,
       maskMove547)]⟩,
     ⟨(blockIndex 63), (blockIndex 151), mark63, mark151, template116, [
       (EN.Certificate.SharedKeys.v14488, maskMove316), (EN.Certificate.SharedKeys.v15775,
       maskMove549)]⟩,
     ⟨(blockIndex 63), (blockIndex 152), mark63, mark152, template117, [
       (EN.Certificate.SharedKeys.v03449, maskMove48)]⟩,
     ⟨(blockIndex 63), (blockIndex 154), mark63, mark154, template117, [
       (EN.Certificate.SharedKeys.v03511, maskMove50)]⟩,
     ⟨(blockIndex 63), (blockIndex 155), mark63, mark155, template117, [
       (EN.Certificate.SharedKeys.v03326, maskMove50)]⟩,
     ⟨(blockIndex 63), (blockIndex 156), mark63, mark156, template117, [
       (EN.Certificate.SharedKeys.v03446, maskMove50)]⟩] (by checked_rfl)

end Representatives1888

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives1920


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 64), mark64, mark64, template109, [
      (EN.Certificate.SharedKeys.v08139, maskMove190), (EN.Certificate.SharedKeys.v14540,
      maskMove405)]⟩,
     ⟨(blockIndex 64), (blockIndex 65), mark64, mark65, template109, [
       (EN.Certificate.SharedKeys.v08143, maskMove190), (EN.Certificate.SharedKeys.v14543,
       maskMove405)]⟩,
     ⟨(blockIndex 64), (blockIndex 66), mark64, mark66, template109, [
       (EN.Certificate.SharedKeys.v08150, maskMove191), (EN.Certificate.SharedKeys.v14544,
       maskMove404)]⟩,
     ⟨(blockIndex 64), (blockIndex 69), mark64, mark69, template110, [
       (EN.Certificate.SharedKeys.v11614, maskMove193), (EN.Certificate.SharedKeys.v15268,
       maskMove408)]⟩,
     ⟨(blockIndex 64), (blockIndex 71), mark64, mark71, template110, [
       (EN.Certificate.SharedKeys.v11634, maskMove193), (EN.Certificate.SharedKeys.v15286,
       maskMove408)]⟩,
     ⟨(blockIndex 64), (blockIndex 72), mark64, mark72, template110, [
       (EN.Certificate.SharedKeys.v11634, maskMove194), (EN.Certificate.SharedKeys.v15280,
       maskMove410)]⟩,
     ⟨(blockIndex 64), (blockIndex 73), mark64, mark73, template110, [
       (EN.Certificate.SharedKeys.v11609, maskMove193), (EN.Certificate.SharedKeys.v15262,
       maskMove410)]⟩,
     ⟨(blockIndex 64), (blockIndex 74), mark64, mark74, template110, [
       (EN.Certificate.SharedKeys.v11621, maskMove193), (EN.Certificate.SharedKeys.v15274,
       maskMove410)]⟩,
     ⟨(blockIndex 64), (blockIndex 75), mark64, mark75, template110, [
       (EN.Certificate.SharedKeys.v11621, maskMove194), (EN.Certificate.SharedKeys.v15267,
       maskMove410)]⟩,
     ⟨(blockIndex 64), (blockIndex 102), mark64, mark102, template111, [
       (EN.Certificate.SharedKeys.v10729, maskMove237), (EN.Certificate.SharedKeys.v14881,
       maskMove443)]⟩,
     ⟨(blockIndex 64), (blockIndex 103), mark64, mark103, template111, [
       (EN.Certificate.SharedKeys.v10735, maskMove237), (EN.Certificate.SharedKeys.v14888,
       maskMove443)]⟩,
     ⟨(blockIndex 64), (blockIndex 104), mark64, mark104, template111, [
       (EN.Certificate.SharedKeys.v10748, maskMove237), (EN.Certificate.SharedKeys.v14893,
       maskMove443)]⟩,
     ⟨(blockIndex 64), (blockIndex 105), mark64, mark105, template111, [
       (EN.Certificate.SharedKeys.v10762, maskMove237), (EN.Certificate.SharedKeys.v14914,
       maskMove443)]⟩,
     ⟨(blockIndex 64), (blockIndex 106), mark64, mark106, template111, [
       (EN.Certificate.SharedKeys.v10790, maskMove237), (EN.Certificate.SharedKeys.v14935,
       maskMove443)]⟩,
     ⟨(blockIndex 64), (blockIndex 107), mark64, mark107, template112, [
       (EN.Certificate.SharedKeys.v14061, maskMove239), (EN.Certificate.SharedKeys.v15523,
       maskMove445)]⟩,
     ⟨(blockIndex 64), (blockIndex 108), mark64, mark108, template112, [
       (EN.Certificate.SharedKeys.v14080, maskMove239), (EN.Certificate.SharedKeys.v15536,
       maskMove445)]⟩,
     ⟨(blockIndex 64), (blockIndex 109), mark64, mark109, template112, [
       (EN.Certificate.SharedKeys.v14092, maskMove240), (EN.Certificate.SharedKeys.v15561,
       maskMove447)]⟩,
     ⟨(blockIndex 64), (blockIndex 110), mark64, mark110, template112, [
       (EN.Certificate.SharedKeys.v14099, maskMove239), (EN.Certificate.SharedKeys.v15549,
       maskMove445)]⟩,
     ⟨(blockIndex 64), (blockIndex 111), mark64, mark111, template112, [
       (EN.Certificate.SharedKeys.v14054, maskMove240), (EN.Certificate.SharedKeys.v15511,
       maskMove447)]⟩,
     ⟨(blockIndex 64), (blockIndex 112), mark64, mark112, template112, [
       (EN.Certificate.SharedKeys.v14060, maskMove240), (EN.Certificate.SharedKeys.v15522,
       maskMove447)]⟩,
     ⟨(blockIndex 64), (blockIndex 113), mark64, mark113, template112, [
       (EN.Certificate.SharedKeys.v14067, maskMove240), (EN.Certificate.SharedKeys.v15517,
       maskMove447)]⟩,
     ⟨(blockIndex 64), (blockIndex 114), mark64, mark114, template112, [
       (EN.Certificate.SharedKeys.v14079, maskMove240), (EN.Certificate.SharedKeys.v15535,
       maskMove447)]⟩,
     ⟨(blockIndex 64), (blockIndex 115), mark64, mark115, template112, [
       (EN.Certificate.SharedKeys.v14098, maskMove240), (EN.Certificate.SharedKeys.v15548,
       maskMove447)]⟩,
     ⟨(blockIndex 64), (blockIndex 133), mark64, mark133, template115, [
       (EN.Certificate.SharedKeys.v11620, maskMove301), (EN.Certificate.SharedKeys.v15273,
       maskMove527)]⟩,
     ⟨(blockIndex 64), (blockIndex 135), mark64, mark135, template115, [
       (EN.Certificate.SharedKeys.v11633, maskMove301), (EN.Certificate.SharedKeys.v15283,
       maskMove529)]⟩,
     ⟨(blockIndex 64), (blockIndex 136), mark64, mark136, template115, [
       (EN.Certificate.SharedKeys.v11608, maskMove303), (EN.Certificate.SharedKeys.v15261,
       maskMove529)]⟩,
     ⟨(blockIndex 64), (blockIndex 137), mark64, mark137, template115, [
       (EN.Certificate.SharedKeys.v11613, maskMove303), (EN.Certificate.SharedKeys.v15265,
       maskMove529)]⟩,
     ⟨(blockIndex 64), (blockIndex 138), mark64, mark138, template115, [
       (EN.Certificate.SharedKeys.v11619, maskMove303), (EN.Certificate.SharedKeys.v15266,
       maskMove527)]⟩,
     ⟨(blockIndex 64), (blockIndex 141), mark64, mark141, template115, [
       (EN.Certificate.SharedKeys.v11632, maskMove303), (EN.Certificate.SharedKeys.v15279,
       maskMove529)]⟩,
     ⟨(blockIndex 64), (blockIndex 142), mark64, mark142, template116, [
       (EN.Certificate.SharedKeys.v14406, maskMove309), (EN.Certificate.SharedKeys.v15712,
       maskMove541)]⟩,
     ⟨(blockIndex 64), (blockIndex 144), mark64, mark144, template116, [
       (EN.Certificate.SharedKeys.v14417, maskMove312), (EN.Certificate.SharedKeys.v15735,
       maskMove546)]⟩,
     ⟨(blockIndex 64), (blockIndex 145), mark64, mark145, template116, [
       (EN.Certificate.SharedKeys.v14417, maskMove313), (EN.Certificate.SharedKeys.v15725,
       maskMove541)]⟩] (by checked_rfl)

end Representatives1920

namespace Representatives1952


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 146), mark64, mark146, template116, [
      (EN.Certificate.SharedKeys.v14401, maskMove317), (EN.Certificate.SharedKeys.v15701,
      maskMove546)]⟩,
     ⟨(blockIndex 64), (blockIndex 147), mark64, mark147, template116, [
       (EN.Certificate.SharedKeys.v14405, maskMove316), (EN.Certificate.SharedKeys.v15711,
       maskMove546)]⟩,
     ⟨(blockIndex 64), (blockIndex 148), mark64, mark148, template116, [
       (EN.Certificate.SharedKeys.v14405, maskMove317), (EN.Certificate.SharedKeys.v15706,
       maskMove546)]⟩,
     ⟨(blockIndex 64), (blockIndex 151), mark64, mark151, template116, [
       (EN.Certificate.SharedKeys.v14416, maskMove317), (EN.Certificate.SharedKeys.v15724,
       maskMove546)]⟩,
     ⟨(blockIndex 64), (blockIndex 152), mark64, mark152, template117, [
       (EN.Certificate.SharedKeys.v03292, maskMove48)]⟩,
     ⟨(blockIndex 64), (blockIndex 154), mark64, mark154, template117, [
       (EN.Certificate.SharedKeys.v03326, maskMove50)]⟩,
     ⟨(blockIndex 64), (blockIndex 155), mark64, mark155, template117, [
       (EN.Certificate.SharedKeys.v03277, maskMove50)]⟩,
     ⟨(blockIndex 64), (blockIndex 156), mark64, mark156, template117, [
       (EN.Certificate.SharedKeys.v03289, maskMove50)]⟩,
     ⟨(blockIndex 65), (blockIndex 65), mark65, mark65, template109, [
       (EN.Certificate.SharedKeys.v08159, maskMove190), (EN.Certificate.SharedKeys.v14553,
       maskMove405)]⟩,
     ⟨(blockIndex 65), (blockIndex 66), mark65, mark66, template109, [
       (EN.Certificate.SharedKeys.v08171, maskMove191), (EN.Certificate.SharedKeys.v14559,
       maskMove406)]⟩,
     ⟨(blockIndex 65), (blockIndex 67), mark65, mark67, template109, [
       (EN.Certificate.SharedKeys.v08177, maskMove190), (EN.Certificate.SharedKeys.v14569,
       maskMove405)]⟩,
     ⟨(blockIndex 65), (blockIndex 68), mark65, mark68, template109, [
       (EN.Certificate.SharedKeys.v08187, maskMove191), (EN.Certificate.SharedKeys.v14574,
       maskMove406)]⟩,
     ⟨(blockIndex 65), (blockIndex 69), mark65, mark69, template110, [
       (EN.Certificate.SharedKeys.v11646, maskMove193), (EN.Certificate.SharedKeys.v15311,
       maskMove408)]⟩,
     ⟨(blockIndex 65), (blockIndex 70), mark65, mark70, template110, [
       (EN.Certificate.SharedKeys.v11664, maskMove195), (EN.Certificate.SharedKeys.v15335,
       maskMove409)]⟩,
     ⟨(blockIndex 65), (blockIndex 71), mark65, mark71, template110, [
       (EN.Certificate.SharedKeys.v11722, maskMove193), (EN.Certificate.SharedKeys.v15398,
       maskMove410)]⟩,
     ⟨(blockIndex 65), (blockIndex 72), mark65, mark72, template110, [
       (EN.Certificate.SharedKeys.v11729, maskMove193), (EN.Certificate.SharedKeys.v15384,
       maskMove410)]⟩,
     ⟨(blockIndex 65), (blockIndex 73), mark65, mark73, template110, [
       (EN.Certificate.SharedKeys.v11621, maskMove193), (EN.Certificate.SharedKeys.v15274,
       maskMove410)]⟩,
     ⟨(blockIndex 65), (blockIndex 74), mark65, mark74, template110, [
       (EN.Certificate.SharedKeys.v11684, maskMove193), (EN.Certificate.SharedKeys.v15362,
       maskMove410)]⟩,
     ⟨(blockIndex 65), (blockIndex 75), mark65, mark75, template110, [
       (EN.Certificate.SharedKeys.v11690, maskMove193), (EN.Certificate.SharedKeys.v15303,
       maskMove410)]⟩,
     ⟨(blockIndex 65), (blockIndex 76), mark65, mark76, template110, [
       (EN.Certificate.SharedKeys.v11704, maskMove193), (EN.Certificate.SharedKeys.v15374,
       maskMove410)]⟩,
     ⟨(blockIndex 65), (blockIndex 77), mark65, mark77, template110, [
       (EN.Certificate.SharedKeys.v11709, maskMove193), (EN.Certificate.SharedKeys.v15327,
       maskMove411)]⟩,
     ⟨(blockIndex 65), (blockIndex 102), mark65, mark102, template111, [
       (EN.Certificate.SharedKeys.v10735, maskMove237), (EN.Certificate.SharedKeys.v14888,
       maskMove443)]⟩,
     ⟨(blockIndex 65), (blockIndex 104), mark65, mark104, template111, [
       (EN.Certificate.SharedKeys.v10755, maskMove238), (EN.Certificate.SharedKeys.v14900,
       maskMove444)]⟩,
     ⟨(blockIndex 65), (blockIndex 105), mark65, mark105, template111, [
       (EN.Certificate.SharedKeys.v10762, maskMove238), (EN.Certificate.SharedKeys.v14914,
       maskMove444)]⟩,
     ⟨(blockIndex 65), (blockIndex 106), mark65, mark106, template111, [
       (EN.Certificate.SharedKeys.v10776, maskMove238), (EN.Certificate.SharedKeys.v14921,
       maskMove444)]⟩,
     ⟨(blockIndex 65), (blockIndex 107), mark65, mark107, template112, [
       (EN.Certificate.SharedKeys.v14112, maskMove240), (EN.Certificate.SharedKeys.v15573,
       maskMove447)]⟩,
     ⟨(blockIndex 65), (blockIndex 108), mark65, mark108, template112, [
       (EN.Certificate.SharedKeys.v14139, maskMove240), (EN.Certificate.SharedKeys.v15591,
       maskMove447)]⟩,
     ⟨(blockIndex 65), (blockIndex 109), mark65, mark109, template112, [
       (EN.Certificate.SharedKeys.v14153, maskMove240), (EN.Certificate.SharedKeys.v15605,
       maskMove447)]⟩,
     ⟨(blockIndex 65), (blockIndex 110), mark65, mark110, template112, [
       (EN.Certificate.SharedKeys.v14167, maskMove240), (EN.Certificate.SharedKeys.v15591,
       maskMove448)]⟩,
     ⟨(blockIndex 65), (blockIndex 111), mark65, mark111, template112, [
       (EN.Certificate.SharedKeys.v14060, maskMove240), (EN.Certificate.SharedKeys.v15522,
       maskMove447)]⟩,
     ⟨(blockIndex 65), (blockIndex 112), mark65, mark112, template112, [
       (EN.Certificate.SharedKeys.v14105, maskMove240), (EN.Certificate.SharedKeys.v15567,
       maskMove447)]⟩,
     ⟨(blockIndex 65), (blockIndex 113), mark65, mark113, template112, [
       (EN.Certificate.SharedKeys.v14118, maskMove240), (EN.Certificate.SharedKeys.v15522,
       maskMove448)]⟩] (by checked_rfl)

end Representatives1952

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives1984


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 114), mark65, mark114, template112, [
      (EN.Certificate.SharedKeys.v14132, maskMove240), (EN.Certificate.SharedKeys.v15584,
      maskMove447)]⟩,
     ⟨(blockIndex 65), (blockIndex 115), mark65, mark115, template112, [
       (EN.Certificate.SharedKeys.v14160, maskMove240), (EN.Certificate.SharedKeys.v15584,
       maskMove448)]⟩,
     ⟨(blockIndex 65), (blockIndex 120), mark65, mark120, template113, [
       (EN.Certificate.SharedKeys.v10874, maskMove294), (EN.Certificate.SharedKeys.v15046,
       maskMove515)]⟩,
     ⟨(blockIndex 65), (blockIndex 122), mark65, mark122, template113, [
       (EN.Certificate.SharedKeys.v10840, maskMove294), (EN.Certificate.SharedKeys.v14975,
       maskMove515)]⟩,
     ⟨(blockIndex 65), (blockIndex 123), mark65, mark123, template113, [
       (EN.Certificate.SharedKeys.v10887, maskMove295), (EN.Certificate.SharedKeys.v15051,
       maskMove516)]⟩,
     ⟨(blockIndex 65), (blockIndex 124), mark65, mark124, template114, [
       (EN.Certificate.SharedKeys.v14251, maskMove297), (EN.Certificate.SharedKeys.v15641,
       maskMove519)]⟩,
     ⟨(blockIndex 65), (blockIndex 125), mark65, mark125, template114, [
       (EN.Certificate.SharedKeys.v14140, maskMove296), (EN.Certificate.SharedKeys.v15592,
       maskMove517)]⟩,
     ⟨(blockIndex 65), (blockIndex 126), mark65, mark126, template114, [
       (EN.Certificate.SharedKeys.v14264, maskMove297), (EN.Certificate.SharedKeys.v15672,
       maskMove519)]⟩,
     ⟨(blockIndex 65), (blockIndex 127), mark65, mark127, template114, [
       (EN.Certificate.SharedKeys.v14278, maskMove297), (EN.Certificate.SharedKeys.v15660,
       maskMove519)]⟩,
     ⟨(blockIndex 65), (blockIndex 128), mark65, mark128, template114, [
       (EN.Certificate.SharedKeys.v14079, maskMove297), (EN.Certificate.SharedKeys.v15535,
       maskMove519)]⟩,
     ⟨(blockIndex 65), (blockIndex 129), mark65, mark129, template114, [
       (EN.Certificate.SharedKeys.v14244, maskMove297), (EN.Certificate.SharedKeys.v15634,
       maskMove519)]⟩,
     ⟨(blockIndex 65), (blockIndex 130), mark65, mark130, template114, [
       (EN.Certificate.SharedKeys.v14132, maskMove297), (EN.Certificate.SharedKeys.v15584,
       maskMove519)]⟩,
     ⟨(blockIndex 65), (blockIndex 131), mark65, mark131, template114, [
       (EN.Certificate.SharedKeys.v14186, maskMove297), (EN.Certificate.SharedKeys.v15548,
       maskMove520)]⟩,
     ⟨(blockIndex 65), (blockIndex 132), mark65, mark132, template114, [
       (EN.Certificate.SharedKeys.v14271, maskMove297), (EN.Certificate.SharedKeys.v15654,
       maskMove519)]⟩,
     ⟨(blockIndex 65), (blockIndex 133), mark65, mark133, template115, [
       (EN.Certificate.SharedKeys.v11645, maskMove301), (EN.Certificate.SharedKeys.v15308,
       maskMove529)]⟩,
     ⟨(blockIndex 65), (blockIndex 134), mark65, mark134, template115, [
       (EN.Certificate.SharedKeys.v11663, maskMove301), (EN.Certificate.SharedKeys.v15332,
       maskMove529)]⟩,
     ⟨(blockIndex 65), (blockIndex 135), mark65, mark135, template115, [
       (EN.Certificate.SharedKeys.v11676, maskMove301), (EN.Certificate.SharedKeys.v15346,
       maskMove529)]⟩,
     ⟨(blockIndex 65), (blockIndex 136), mark65, mark136, template115, [
       (EN.Certificate.SharedKeys.v11613, maskMove303), (EN.Certificate.SharedKeys.v15265,
       maskMove529)]⟩,
     ⟨(blockIndex 65), (blockIndex 137), mark65, mark137, template115, [
       (EN.Certificate.SharedKeys.v11638, maskMove303), (EN.Certificate.SharedKeys.v15289,
       maskMove529)]⟩,
     ⟨(blockIndex 65), (blockIndex 138), mark65, mark138, template115, [
       (EN.Certificate.SharedKeys.v11644, maskMove303), (EN.Certificate.SharedKeys.v15296,
       maskMove529)]⟩,
     ⟨(blockIndex 65), (blockIndex 139), mark65, mark139, template115, [
       (EN.Certificate.SharedKeys.v11657, maskMove303), (EN.Certificate.SharedKeys.v15315,
       maskMove529)]⟩,
     ⟨(blockIndex 65), (blockIndex 140), mark65, mark140, template115, [
       (EN.Certificate.SharedKeys.v11662, maskMove303), (EN.Certificate.SharedKeys.v15321,
       maskMove529)]⟩,
     ⟨(blockIndex 65), (blockIndex 141), mark65, mark141, template115, [
       (EN.Certificate.SharedKeys.v11675, maskMove303), (EN.Certificate.SharedKeys.v15339,
       maskMove529)]⟩,
     ⟨(blockIndex 65), (blockIndex 142), mark65, mark142, template116, [
       (EN.Certificate.SharedKeys.v14428, maskMove312), (EN.Certificate.SharedKeys.v15746,
       maskMove546)]⟩,
     ⟨(blockIndex 65), (blockIndex 143), mark65, mark143, template116, [
       (EN.Certificate.SharedKeys.v14445, maskMove312), (EN.Certificate.SharedKeys.v15763,
       maskMove546)]⟩,
     ⟨(blockIndex 65), (blockIndex 144), mark65, mark144, template116, [
       (EN.Certificate.SharedKeys.v14456, maskMove312), (EN.Certificate.SharedKeys.v15775,
       maskMove546)]⟩,
     ⟨(blockIndex 65), (blockIndex 145), mark65, mark145, template116, [
       (EN.Certificate.SharedKeys.v14462, maskMove316), (EN.Certificate.SharedKeys.v15763,
       maskMove547)]⟩,
     ⟨(blockIndex 65), (blockIndex 146), mark65, mark146, template116, [
       (EN.Certificate.SharedKeys.v14405, maskMove316), (EN.Certificate.SharedKeys.v15711,
       maskMove546)]⟩,
     ⟨(blockIndex 65), (blockIndex 147), mark65, mark147, template116, [
       (EN.Certificate.SharedKeys.v14421, maskMove316), (EN.Certificate.SharedKeys.v15740,
       maskMove546)]⟩,
     ⟨(blockIndex 65), (blockIndex 148), mark65, mark148, template116, [
       (EN.Certificate.SharedKeys.v14427, maskMove317), (EN.Certificate.SharedKeys.v15711,
       maskMove547)]⟩,
     ⟨(blockIndex 65), (blockIndex 149), mark65, mark149, template116, [
       (EN.Certificate.SharedKeys.v14439, maskMove316), (EN.Certificate.SharedKeys.v15757,
       maskMove546)]⟩,
     ⟨(blockIndex 65), (blockIndex 150), mark65, mark150, template116, [
       (EN.Certificate.SharedKeys.v14444, maskMove316), (EN.Certificate.SharedKeys.v15724,
       maskMove550)]⟩] (by checked_rfl)

end Representatives1984

namespace Representatives2016


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 151), mark65, mark151, template116, [
      (EN.Certificate.SharedKeys.v14455, maskMove316), (EN.Certificate.SharedKeys.v15757,
      maskMove547)]⟩,
     ⟨(blockIndex 65), (blockIndex 152), mark65, mark152, template117, [
       (EN.Certificate.SharedKeys.v03359, maskMove50)]⟩,
     ⟨(blockIndex 65), (blockIndex 153), mark65, mark153, template117, [
       (EN.Certificate.SharedKeys.v03412, maskMove50)]⟩,
     ⟨(blockIndex 65), (blockIndex 154), mark65, mark154, template117, [
       (EN.Certificate.SharedKeys.v03446, maskMove50)]⟩,
     ⟨(blockIndex 65), (blockIndex 155), mark65, mark155, template117, [
       (EN.Certificate.SharedKeys.v03289, maskMove50)]⟩,
     ⟨(blockIndex 65), (blockIndex 156), mark65, mark156, template117, [
       (EN.Certificate.SharedKeys.v03338, maskMove50)]⟩,
     ⟨(blockIndex 65), (blockIndex 157), mark65, mark157, template117, [
       (EN.Certificate.SharedKeys.v03396, maskMove50)]⟩,
     ⟨(blockIndex 66), (blockIndex 66), mark66, mark66, template109, [
       (EN.Certificate.SharedKeys.v08205, maskMove190), (EN.Certificate.SharedKeys.v14565,
       maskMove403)]⟩,
     ⟨(blockIndex 66), (blockIndex 68), mark66, mark68, template109, [
       (EN.Certificate.SharedKeys.v08215, maskMove190), (EN.Certificate.SharedKeys.v14579,
       maskMove403)]⟩,
     ⟨(blockIndex 66), (blockIndex 69), mark66, mark69, template110, [
       (EN.Certificate.SharedKeys.v11652, maskMove193), (EN.Certificate.SharedKeys.v15304,
       maskMove408)]⟩,
     ⟨(blockIndex 66), (blockIndex 70), mark66, mark70, template110, [
       (EN.Certificate.SharedKeys.v11670, maskMove195), (EN.Certificate.SharedKeys.v15328,
       maskMove409)]⟩,
     ⟨(blockIndex 66), (blockIndex 71), mark66, mark71, template110, [
       (EN.Certificate.SharedKeys.v11747, maskMove193), (EN.Certificate.SharedKeys.v15392,
       maskMove408)]⟩,
     ⟨(blockIndex 66), (blockIndex 72), mark66, mark72, template110, [
       (EN.Certificate.SharedKeys.v11747, maskMove194), (EN.Certificate.SharedKeys.v15385,
       maskMove408)]⟩,
     ⟨(blockIndex 66), (blockIndex 73), mark66, mark73, template110, [
       (EN.Certificate.SharedKeys.v11627, maskMove193), (EN.Certificate.SharedKeys.v15275,
       maskMove408)]⟩,
     ⟨(blockIndex 66), (blockIndex 74), mark66, mark74, template110, [
       (EN.Certificate.SharedKeys.v11697, maskMove193), (EN.Certificate.SharedKeys.v15368,
       maskMove410)]⟩,
     ⟨(blockIndex 66), (blockIndex 75), mark66, mark75, template110, [
       (EN.Certificate.SharedKeys.v11697, maskMove194), (EN.Certificate.SharedKeys.v15310,
       maskMove410)]⟩,
     ⟨(blockIndex 66), (blockIndex 76), mark66, mark76, template110, [
       (EN.Certificate.SharedKeys.v11715, maskMove195), (EN.Certificate.SharedKeys.v15379,
       maskMove411)]⟩,
     ⟨(blockIndex 66), (blockIndex 77), mark66, mark77, template110, [
       (EN.Certificate.SharedKeys.v11715, maskMove196), (EN.Certificate.SharedKeys.v15334,
       maskMove411)]⟩,
     ⟨(blockIndex 66), (blockIndex 104), mark66, mark104, template111, [
       (EN.Certificate.SharedKeys.v10834, maskMove237), (EN.Certificate.SharedKeys.v14963,
       maskMove443)]⟩,
     ⟨(blockIndex 66), (blockIndex 106), mark66, mark106, template111, [
       (EN.Certificate.SharedKeys.v10854, maskMove238), (EN.Certificate.SharedKeys.v14982,
       maskMove444)]⟩,
     ⟨(blockIndex 66), (blockIndex 107), mark66, mark107, template112, [
       (EN.Certificate.SharedKeys.v14126, maskMove239), (EN.Certificate.SharedKeys.v15579,
       maskMove445)]⟩,
     ⟨(blockIndex 66), (blockIndex 108), mark66, mark108, template112, [
       (EN.Certificate.SharedKeys.v14219, maskMove239), (EN.Certificate.SharedKeys.v15617,
       maskMove445)]⟩,
     ⟨(blockIndex 66), (blockIndex 109), mark66, mark109, template112, [
       (EN.Certificate.SharedKeys.v14231, maskMove240), (EN.Certificate.SharedKeys.v15629,
       maskMove447)]⟩,
     ⟨(blockIndex 66), (blockIndex 110), mark66, mark110, template112, [
       (EN.Certificate.SharedKeys.v14238, maskMove239), (EN.Certificate.SharedKeys.v15617,
       maskMove446)]⟩,
     ⟨(blockIndex 66), (blockIndex 111), mark66, mark111, template112, [
       (EN.Certificate.SharedKeys.v14073, maskMove240), (EN.Certificate.SharedKeys.v15529,
       maskMove447)]⟩,
     ⟨(blockIndex 66), (blockIndex 112), mark66, mark112, template112, [
       (EN.Certificate.SharedKeys.v14125, maskMove240), (EN.Certificate.SharedKeys.v15578,
       maskMove447)]⟩,
     ⟨(blockIndex 66), (blockIndex 113), mark66, mark113, template112, [
       (EN.Certificate.SharedKeys.v14180, maskMove240), (EN.Certificate.SharedKeys.v15529,
       maskMove448)]⟩,
     ⟨(blockIndex 66), (blockIndex 114), mark66, mark114, template112, [
       (EN.Certificate.SharedKeys.v14218, maskMove240), (EN.Certificate.SharedKeys.v15616,
       maskMove447)]⟩,
     ⟨(blockIndex 66), (blockIndex 115), mark66, mark115, template112, [
       (EN.Certificate.SharedKeys.v14237, maskMove240), (EN.Certificate.SharedKeys.v15616,
       maskMove448)]⟩,
     ⟨(blockIndex 66), (blockIndex 123), mark66, mark123, template113, [
       (EN.Certificate.SharedKeys.v10926, maskMove294), (EN.Certificate.SharedKeys.v15084,
       maskMove515)]⟩,
     ⟨(blockIndex 66), (blockIndex 124), mark66, mark124, template114, [
       (EN.Certificate.SharedKeys.v14258, maskMove296), (EN.Certificate.SharedKeys.v15648,
       maskMove517)]⟩,
     ⟨(blockIndex 66), (blockIndex 125), mark66, mark125, template114, [
       (EN.Certificate.SharedKeys.v14147, maskMove296), (EN.Certificate.SharedKeys.v15599,
       maskMove517)]⟩] (by checked_rfl)

end Representatives2016

end EN.Certificate.ReplayFlagActions.Block340
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives2048


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 126), mark66, mark126, template114, [
      (EN.Certificate.SharedKeys.v14291, maskMove297), (EN.Certificate.SharedKeys.v15690,
      maskMove519)]⟩,
     ⟨(blockIndex 66), (blockIndex 127), mark66, mark127, template114, [
       (EN.Certificate.SharedKeys.v14298, maskMove296), (EN.Certificate.SharedKeys.v15666,
       maskMove518)]⟩,
     ⟨(blockIndex 66), (blockIndex 128), mark66, mark128, template114, [
       (EN.Certificate.SharedKeys.v14086, maskMove297), (EN.Certificate.SharedKeys.v15542,
       maskMove519)]⟩,
     ⟨(blockIndex 66), (blockIndex 129), mark66, mark129, template114, [
       (EN.Certificate.SharedKeys.v14257, maskMove297), (EN.Certificate.SharedKeys.v15647,
       maskMove519)]⟩,
     ⟨(blockIndex 66), (blockIndex 130), mark66, mark130, template114, [
       (EN.Certificate.SharedKeys.v14146, maskMove297), (EN.Certificate.SharedKeys.v15598,
       maskMove519)]⟩,
     ⟨(blockIndex 66), (blockIndex 131), mark66, mark131, template114, [
       (EN.Certificate.SharedKeys.v14193, maskMove297), (EN.Certificate.SharedKeys.v15555,
       maskMove520)]⟩,
     ⟨(blockIndex 66), (blockIndex 132), mark66, mark132, template114, [
       (EN.Certificate.SharedKeys.v14297, maskMove297), (EN.Certificate.SharedKeys.v15665,
       maskMove520)]⟩,
     ⟨(blockIndex 66), (blockIndex 133), mark66, mark133, template115, [
       (EN.Certificate.SharedKeys.v11696, maskMove301), (EN.Certificate.SharedKeys.v15367,
       maskMove529)]⟩,
     ⟨(blockIndex 66), (blockIndex 134), mark66, mark134, template115, [
       (EN.Certificate.SharedKeys.v11714, maskMove302), (EN.Certificate.SharedKeys.v15378,
       maskMove529)]⟩,
     ⟨(blockIndex 66), (blockIndex 135), mark66, mark135, template115, [
       (EN.Certificate.SharedKeys.v11746, maskMove301), (EN.Certificate.SharedKeys.v15389,
       maskMove529)]⟩,
     ⟨(blockIndex 66), (blockIndex 136), mark66, mark136, template115, [
       (EN.Certificate.SharedKeys.v11626, maskMove303), (EN.Certificate.SharedKeys.v15272,
       maskMove529)]⟩,
     ⟨(blockIndex 66), (blockIndex 137), mark66, mark137, template115, [
       (EN.Certificate.SharedKeys.v11651, maskMove303), (EN.Certificate.SharedKeys.v15301,
       maskMove529)]⟩,
     ⟨(blockIndex 66), (blockIndex 138), mark66, mark138, template115, [
       (EN.Certificate.SharedKeys.v11695, maskMove303), (EN.Certificate.SharedKeys.v15309,
       maskMove527)]⟩,
     ⟨(blockIndex 66), (blockIndex 139), mark66, mark139, template115, [
       (EN.Certificate.SharedKeys.v11669, maskMove304), (EN.Certificate.SharedKeys.v15325,
       maskMove530)]⟩,
     ⟨(blockIndex 66), (blockIndex 140), mark66, mark140, template115, [
       (EN.Certificate.SharedKeys.v11713, maskMove304), (EN.Certificate.SharedKeys.v15333,
       maskMove528)]⟩,
     ⟨(blockIndex 66), (blockIndex 141), mark66, mark141, template115, [
       (EN.Certificate.SharedKeys.v11745, maskMove303), (EN.Certificate.SharedKeys.v15382,
       maskMove529)]⟩,
     ⟨(blockIndex 66), (blockIndex 142), mark66, mark142, template116, [
       (EN.Certificate.SharedKeys.v14434, maskMove309), (EN.Certificate.SharedKeys.v15752,
       maskMove541)]⟩,
     ⟨(blockIndex 66), (blockIndex 143), mark66, mark143, template116, [
       (EN.Certificate.SharedKeys.v14450, maskMove311), (EN.Certificate.SharedKeys.v15769,
       maskMove543)]⟩,
     ⟨(blockIndex 66), (blockIndex 144), mark66, mark144, template116, [
       (EN.Certificate.SharedKeys.v14478, maskMove312), (EN.Certificate.SharedKeys.v15791,
       maskMove546)]⟩,
     ⟨(blockIndex 66), (blockIndex 145), mark66, mark145, template116, [
       (EN.Certificate.SharedKeys.v14478, maskMove313), (EN.Certificate.SharedKeys.v15769,
       maskMove544)]⟩,
     ⟨(blockIndex 66), (blockIndex 146), mark66, mark146, template116, [
       (EN.Certificate.SharedKeys.v14411, maskMove317), (EN.Certificate.SharedKeys.v15718,
       maskMove546)]⟩,
     ⟨(blockIndex 66), (blockIndex 147), mark66, mark147, template116, [
       (EN.Certificate.SharedKeys.v14433, maskMove316), (EN.Certificate.SharedKeys.v15751,
       maskMove546)]⟩,
     ⟨(blockIndex 66), (blockIndex 148), mark66, mark148, template116, [
       (EN.Certificate.SharedKeys.v14433, maskMove317), (EN.Certificate.SharedKeys.v15718,
       maskMove547)]⟩,
     ⟨(blockIndex 66), (blockIndex 149), mark66, mark149, template116, [
       (EN.Certificate.SharedKeys.v14449, maskMove318), (EN.Certificate.SharedKeys.v15768,
       maskMove548)]⟩,
     ⟨(blockIndex 66), (blockIndex 150), mark66, mark150, template116, [
       (EN.Certificate.SharedKeys.v14449, maskMove319), (EN.Certificate.SharedKeys.v15730,
       maskMove550)]⟩,
     ⟨(blockIndex 66), (blockIndex 151), mark66, mark151, template116, [
       (EN.Certificate.SharedKeys.v14477, maskMove317), (EN.Certificate.SharedKeys.v15768,
       maskMove549)]⟩,
     ⟨(blockIndex 66), (blockIndex 152), mark66, mark152, template117, [
       (EN.Certificate.SharedKeys.v03378, maskMove48)]⟩,
     ⟨(blockIndex 66), (blockIndex 153), mark66, mark153, template117, [
       (EN.Certificate.SharedKeys.v03428, maskMove49)]⟩,
     ⟨(blockIndex 66), (blockIndex 154), mark66, mark154, template117, [
       (EN.Certificate.SharedKeys.v03495, maskMove50)]⟩,
     ⟨(blockIndex 66), (blockIndex 155), mark66, mark155, template117, [
       (EN.Certificate.SharedKeys.v03310, maskMove50)]⟩,
     ⟨(blockIndex 66), (blockIndex 156), mark66, mark156, template117, [
       (EN.Certificate.SharedKeys.v03375, maskMove50)]⟩,
     ⟨(blockIndex 66), (blockIndex 157), mark66, mark157, template117, [
       (EN.Certificate.SharedKeys.v03425, maskMove51)]⟩] (by checked_rfl)

end Representatives2048

namespace Representatives2080


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 69), mark69, mark69, template118, [
      (EN.Certificate.SharedKeys.v11907, maskMove201), (EN.Certificate.SharedKeys.v15703,
      maskMove414)]⟩,
     ⟨(blockIndex 69), (blockIndex 70), mark69, mark70, template118, [
       (EN.Certificate.SharedKeys.v11911, maskMove197), (EN.Certificate.SharedKeys.v15708,
       maskMove412)]⟩,
     ⟨(blockIndex 69), (blockIndex 71), mark69, mark71, template118, [
       (EN.Certificate.SharedKeys.v11917, maskMove197), (EN.Certificate.SharedKeys.v15721,
       maskMove412)]⟩,
     ⟨(blockIndex 69), (blockIndex 72), mark69, mark72, template118, [
       (EN.Certificate.SharedKeys.v11917, maskMove199), (EN.Certificate.SharedKeys.v15715,
       maskMove413)]⟩,
     ⟨(blockIndex 69), (blockIndex 73), mark69, mark73, template118, [
       (EN.Certificate.SharedKeys.v11910, maskMove204), (EN.Certificate.SharedKeys.v15707,
       maskMove416)]⟩,
     ⟨(blockIndex 69), (blockIndex 74), mark69, mark74, template118, [
       (EN.Certificate.SharedKeys.v11916, maskMove201), (EN.Certificate.SharedKeys.v15720,
       maskMove414)]⟩,
     ⟨(blockIndex 69), (blockIndex 75), mark69, mark75, template118, [
       (EN.Certificate.SharedKeys.v11916, maskMove202), (EN.Certificate.SharedKeys.v15714,
       maskMove415)]⟩,
     ⟨(blockIndex 69), (blockIndex 76), mark69, mark76, template118, [
       (EN.Certificate.SharedKeys.v11922, maskMove201), (EN.Certificate.SharedKeys.v15732,
       maskMove414)]⟩,
     ⟨(blockIndex 69), (blockIndex 77), mark69, mark77, template118, [
       (EN.Certificate.SharedKeys.v11922, maskMove202), (EN.Certificate.SharedKeys.v15727,
       maskMove415)]⟩,
     ⟨(blockIndex 69), (blockIndex 107), mark69, mark107, template119, [
       (EN.Certificate.SharedKeys.v15263, maskMove243), (EN.Certificate.SharedKeys.v15821,
       maskMove459)]⟩,
     ⟨(blockIndex 69), (blockIndex 108), mark69, mark108, template119, [
       (EN.Certificate.SharedKeys.v15270, maskMove241), (EN.Certificate.SharedKeys.v15827,
       maskMove449)]⟩,
     ⟨(blockIndex 69), (blockIndex 109), mark69, mark109, template119, [
       (EN.Certificate.SharedKeys.v15270, maskMove242), (EN.Certificate.SharedKeys.v15827,
       maskMove451)]⟩,
     ⟨(blockIndex 69), (blockIndex 110), mark69, mark110, template119, [
       (EN.Certificate.SharedKeys.v15277, maskMove241), (EN.Certificate.SharedKeys.v15827,
       maskMove450)]⟩,
     ⟨(blockIndex 69), (blockIndex 111), mark69, mark111, template119, [
       (EN.Certificate.SharedKeys.v15269, maskMove243), (EN.Certificate.SharedKeys.v15826,
       maskMove455)]⟩,
     ⟨(blockIndex 69), (blockIndex 112), mark69, mark112, template119, [
       (EN.Certificate.SharedKeys.v15269, maskMove244), (EN.Certificate.SharedKeys.v15826,
       maskMove459)]⟩,
     ⟨(blockIndex 69), (blockIndex 113), mark69, mark113, template119, [
       (EN.Certificate.SharedKeys.v15276, maskMove243), (EN.Certificate.SharedKeys.v15826,
       maskMove457)]⟩,
     ⟨(blockIndex 69), (blockIndex 114), mark69, mark114, template119, [
       (EN.Certificate.SharedKeys.v15281, maskMove243), (EN.Certificate.SharedKeys.v15831,
       maskMove459)]⟩,
     ⟨(blockIndex 69), (blockIndex 115), mark69, mark115, template119, [
       (EN.Certificate.SharedKeys.v15287, maskMove244), (EN.Certificate.SharedKeys.v15831,
       maskMove460)]⟩,
     ⟨(blockIndex 69), (blockIndex 124), mark69, mark124, template120, [
       (EN.Certificate.SharedKeys.v15294, maskMove298), (EN.Certificate.SharedKeys.v15837,
       maskMove521)]⟩,
     ⟨(blockIndex 69), (blockIndex 126), mark69, mark126, template120, [
       (EN.Certificate.SharedKeys.v15299, maskMove298), (EN.Certificate.SharedKeys.v15847,
       maskMove522)]⟩,
     ⟨(blockIndex 69), (blockIndex 127), mark69, mark127, template120, [
       (EN.Certificate.SharedKeys.v15306, maskMove298), (EN.Certificate.SharedKeys.v15842,
       maskMove521)]⟩,
     ⟨(blockIndex 69), (blockIndex 128), mark69, mark128, template120, [
       (EN.Certificate.SharedKeys.v15319, maskMove299), (EN.Certificate.SharedKeys.v15852,
       maskMove523)]⟩,
     ⟨(blockIndex 69), (blockIndex 129), mark69, mark129, template120, [
       (EN.Certificate.SharedKeys.v15344, maskMove298), (EN.Certificate.SharedKeys.v15867,
       maskMove521)]⟩,
     ⟨(blockIndex 69), (blockIndex 130), mark69, mark130, template120, [
       (EN.Certificate.SharedKeys.v15323, maskMove300), (EN.Certificate.SharedKeys.v15860,
       maskMove525)]⟩,
     ⟨(blockIndex 69), (blockIndex 131), mark69, mark131, template120, [
       (EN.Certificate.SharedKeys.v15330, maskMove298), (EN.Certificate.SharedKeys.v15856,
       maskMove524)]⟩,
     ⟨(blockIndex 69), (blockIndex 132), mark69, mark132, template120, [
       (EN.Certificate.SharedKeys.v15358, maskMove298), (EN.Certificate.SharedKeys.v15874,
       maskMove521)]⟩,
     ⟨(blockIndex 69), (blockIndex 133), mark69, mark133, template121, [
       (EN.Certificate.SharedKeys.v15292, maskMove305), (EN.Certificate.SharedKeys.v15835,
       maskMove531)]⟩,
     ⟨(blockIndex 69), (blockIndex 134), mark69, mark134, template121, [
       (EN.Certificate.SharedKeys.v15318, maskMove305), (EN.Certificate.SharedKeys.v15851,
       maskMove531)]⟩,
     ⟨(blockIndex 69), (blockIndex 135), mark69, mark135, template121, [
       (EN.Certificate.SharedKeys.v15342, maskMove305), (EN.Certificate.SharedKeys.v15865,
       maskMove531)]⟩,
     ⟨(blockIndex 69), (blockIndex 136), mark69, mark136, template121, [
       (EN.Certificate.SharedKeys.v15268, maskMove305), (EN.Certificate.SharedKeys.v15825,
       maskMove531)]⟩,
     ⟨(blockIndex 69), (blockIndex 137), mark69, mark137, template121, [
       (EN.Certificate.SharedKeys.v15297, maskMove307), (EN.Certificate.SharedKeys.v15845,
       maskMove536)]⟩,
     ⟨(blockIndex 69), (blockIndex 138), mark69, mark138, template121, [
       (EN.Certificate.SharedKeys.v15304, maskMove305), (EN.Certificate.SharedKeys.v15840,
       maskMove533)]⟩] (by checked_rfl)

end Representatives2080

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives2112


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 139), mark69, mark139, template121, [
      (EN.Certificate.SharedKeys.v15322, maskMove308), (EN.Certificate.SharedKeys.v15859,
      maskMove538)]⟩,
     ⟨(blockIndex 69), (blockIndex 140), mark69, mark140, template121, [
       (EN.Certificate.SharedKeys.v15328, maskMove305), (EN.Certificate.SharedKeys.v15855,
       maskMove535)]⟩,
     ⟨(blockIndex 69), (blockIndex 141), mark69, mark141, template121, [
       (EN.Certificate.SharedKeys.v15356, maskMove305), (EN.Certificate.SharedKeys.v15872,
       maskMove531)]⟩,
     ⟨(blockIndex 69), (blockIndex 142), mark69, mark142, template122, [
       (EN.Certificate.SharedKeys.v15703, maskMove322), (EN.Certificate.SharedKeys.v15890,
       maskMove556)]⟩,
     ⟨(blockIndex 69), (blockIndex 143), mark69, mark143, template122, [
       (EN.Certificate.SharedKeys.v15708, maskMove320), (EN.Certificate.SharedKeys.v15895,
       maskMove551)]⟩,
     ⟨(blockIndex 69), (blockIndex 144), mark69, mark144, template122, [
       (EN.Certificate.SharedKeys.v15715, maskMove320), (EN.Certificate.SharedKeys.v15901,
       maskMove551)]⟩,
     ⟨(blockIndex 69), (blockIndex 145), mark69, mark145, template122, [
       (EN.Certificate.SharedKeys.v15715, maskMove321), (EN.Certificate.SharedKeys.v15895,
       maskMove553)]⟩,
     ⟨(blockIndex 69), (blockIndex 146), mark69, mark146, template122, [
       (EN.Certificate.SharedKeys.v15707, maskMove325), (EN.Certificate.SharedKeys.v15894,
       maskMove563)]⟩,
     ⟨(blockIndex 69), (blockIndex 147), mark69, mark147, template122, [
       (EN.Certificate.SharedKeys.v15714, maskMove322), (EN.Certificate.SharedKeys.v15900,
       maskMove556)]⟩,
     ⟨(blockIndex 69), (blockIndex 148), mark69, mark148, template122, [
       (EN.Certificate.SharedKeys.v15714, maskMove323), (EN.Certificate.SharedKeys.v15894,
       maskMove564)]⟩,
     ⟨(blockIndex 69), (blockIndex 149), mark69, mark149, template122, [
       (EN.Certificate.SharedKeys.v15727, maskMove322), (EN.Certificate.SharedKeys.v15910,
       maskMove556)]⟩,
     ⟨(blockIndex 69), (blockIndex 150), mark69, mark150, template122, [
       (EN.Certificate.SharedKeys.v15727, maskMove323), (EN.Certificate.SharedKeys.v15904,
       maskMove575)]⟩,
     ⟨(blockIndex 69), (blockIndex 151), mark69, mark151, template122, [
       (EN.Certificate.SharedKeys.v15737, maskMove322), (EN.Certificate.SharedKeys.v15910,
       maskMove558)]⟩,
     ⟨(blockIndex 69), (blockIndex 152), mark69, mark152, template123, [
       (EN.Certificate.SharedKeys.v03648, maskMove56)]⟩,
     ⟨(blockIndex 69), (blockIndex 153), mark69, mark153, template123, [
       (EN.Certificate.SharedKeys.v03661, maskMove52)]⟩,
     ⟨(blockIndex 69), (blockIndex 154), mark69, mark154, template123, [
       (EN.Certificate.SharedKeys.v03680, maskMove52)]⟩,
     ⟨(blockIndex 69), (blockIndex 155), mark69, mark155, template123, [
       (EN.Certificate.SharedKeys.v03657, maskMove60)]⟩,
     ⟨(blockIndex 69), (blockIndex 156), mark69, mark156, template123, [
       (EN.Certificate.SharedKeys.v03675, maskMove56)]⟩,
     ⟨(blockIndex 69), (blockIndex 157), mark69, mark157, template123, [
       (EN.Certificate.SharedKeys.v03696, maskMove56)]⟩,
     ⟨(blockIndex 71), (blockIndex 71), mark71, mark71, template118, [
       (EN.Certificate.SharedKeys.v11927, maskMove197), (EN.Certificate.SharedKeys.v15783,
       maskMove412)]⟩,
     ⟨(blockIndex 71), (blockIndex 72), mark71, mark72, template118, [
       (EN.Certificate.SharedKeys.v11932, maskMove198), (EN.Certificate.SharedKeys.v15754,
       maskMove413)]⟩,
     ⟨(blockIndex 71), (blockIndex 73), mark71, mark73, template118, [
       (EN.Certificate.SharedKeys.v11921, maskMove208), (EN.Certificate.SharedKeys.v15731,
       maskMove418)]⟩,
     ⟨(blockIndex 71), (blockIndex 74), mark71, mark74, template118, [
       (EN.Certificate.SharedKeys.v11937, maskMove201), (EN.Certificate.SharedKeys.v15788,
       maskMove414)]⟩,
     ⟨(blockIndex 71), (blockIndex 75), mark71, mark75, template118, [
       (EN.Certificate.SharedKeys.v11942, maskMove202), (EN.Certificate.SharedKeys.v15771,
       maskMove415)]⟩,
     ⟨(blockIndex 71), (blockIndex 108), mark71, mark108, template119, [
       (EN.Certificate.SharedKeys.v15299, maskMove241), (EN.Certificate.SharedKeys.v15847,
       maskMove451)]⟩,
     ⟨(blockIndex 71), (blockIndex 110), mark71, mark110, template119, [
       (EN.Certificate.SharedKeys.v15313, maskMove242), (EN.Certificate.SharedKeys.v15847,
       maskMove453)]⟩,
     ⟨(blockIndex 71), (blockIndex 111), mark71, mark111, template119, [
       (EN.Certificate.SharedKeys.v15323, maskMove243), (EN.Certificate.SharedKeys.v15860,
       maskMove455)]⟩,
     ⟨(blockIndex 71), (blockIndex 112), mark71, mark112, template119, [
       (EN.Certificate.SharedKeys.v15319, maskMove244), (EN.Certificate.SharedKeys.v15852,
       maskMove459)]⟩,
     ⟨(blockIndex 71), (blockIndex 113), mark71, mark113, template119, [
       (EN.Certificate.SharedKeys.v15337, maskMove242), (EN.Certificate.SharedKeys.v15860,
       maskMove457)]⟩,
     ⟨(blockIndex 71), (blockIndex 114), mark71, mark114, template119, [
       (EN.Certificate.SharedKeys.v15344, maskMove242), (EN.Certificate.SharedKeys.v15867,
       maskMove451)]⟩,
     ⟨(blockIndex 71), (blockIndex 115), mark71, mark115, template119, [
       (EN.Certificate.SharedKeys.v15351, maskMove242), (EN.Certificate.SharedKeys.v15867,
       maskMove453)]⟩,
     ⟨(blockIndex 71), (blockIndex 133), mark71, mark133, template121, [
       (EN.Certificate.SharedKeys.v15342, maskMove305), (EN.Certificate.SharedKeys.v15865,
       maskMove531)]⟩] (by checked_rfl)

end Representatives2112

namespace Representatives2144


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 135), mark71, mark135, template121, [
      (EN.Certificate.SharedKeys.v15404, maskMove307), (EN.Certificate.SharedKeys.v15877,
      maskMove536)]⟩,
     ⟨(blockIndex 71), (blockIndex 136), mark71, mark136, template121, [
       (EN.Certificate.SharedKeys.v15280, maskMove307), (EN.Certificate.SharedKeys.v15830,
       maskMove536)]⟩,
     ⟨(blockIndex 71), (blockIndex 137), mark71, mark137, template121, [
       (EN.Certificate.SharedKeys.v15341, maskMove307), (EN.Certificate.SharedKeys.v15863,
       maskMove536)]⟩,
     ⟨(blockIndex 71), (blockIndex 138), mark71, mark138, template121, [
       (EN.Certificate.SharedKeys.v15385, maskMove305), (EN.Certificate.SharedKeys.v15871,
       maskMove533)]⟩,
     ⟨(blockIndex 71), (blockIndex 141), mark71, mark141, template121, [
       (EN.Certificate.SharedKeys.v15409, maskMove307), (EN.Certificate.SharedKeys.v15880,
       maskMove539)]⟩,
     ⟨(blockIndex 71), (blockIndex 142), mark71, mark142, template122, [
       (EN.Certificate.SharedKeys.v15715, maskMove320), (EN.Certificate.SharedKeys.v15901,
       maskMove551)]⟩,
     ⟨(blockIndex 71), (blockIndex 144), mark71, mark144, template122, [
       (EN.Certificate.SharedKeys.v15743, maskMove320), (EN.Certificate.SharedKeys.v15915,
       maskMove551)]⟩,
     ⟨(blockIndex 71), (blockIndex 145), mark71, mark145, template122, [
       (EN.Certificate.SharedKeys.v15748, maskMove320), (EN.Certificate.SharedKeys.v15901,
       maskMove554)]⟩,
     ⟨(blockIndex 71), (blockIndex 146), mark71, mark146, template122, [
       (EN.Certificate.SharedKeys.v15726, maskMove327), (EN.Certificate.SharedKeys.v15909,
       maskMove565)]⟩,
     ⟨(blockIndex 71), (blockIndex 147), mark71, mark147, template122, [
       (EN.Certificate.SharedKeys.v15760, maskMove322), (EN.Certificate.SharedKeys.v15924,
       maskMove556)]⟩,
     ⟨(blockIndex 71), (blockIndex 148), mark71, mark148, template122, [
       (EN.Certificate.SharedKeys.v15765, maskMove323), (EN.Certificate.SharedKeys.v15909,
       maskMove567)]⟩,
     ⟨(blockIndex 71), (blockIndex 151), mark71, mark151, template122, [
       (EN.Certificate.SharedKeys.v15778, maskMove320), (EN.Certificate.SharedKeys.v15924,
       maskMove561)]⟩,
     ⟨(blockIndex 71), (blockIndex 152), mark71, mark152, template123, [
       (EN.Certificate.SharedKeys.v03680, maskMove52)]⟩,
     ⟨(blockIndex 71), (blockIndex 154), mark71, mark154, template123, [
       (EN.Certificate.SharedKeys.v03713, maskMove52)]⟩,
     ⟨(blockIndex 71), (blockIndex 155), mark71, mark155, template123, [
       (EN.Certificate.SharedKeys.v03692, maskMove62)]⟩,
     ⟨(blockIndex 71), (blockIndex 156), mark71, mark156, template123, [
       (EN.Certificate.SharedKeys.v03740, maskMove56)]⟩,
     ⟨(blockIndex 72), (blockIndex 72), mark72, mark72, template118, [
       (EN.Certificate.SharedKeys.v11932, maskMove200), (EN.Certificate.SharedKeys.v15748,
       maskMove412)]⟩,
     ⟨(blockIndex 72), (blockIndex 73), mark72, mark73, template118, [
       (EN.Certificate.SharedKeys.v11921, maskMove209), (EN.Certificate.SharedKeys.v15726,
       maskMove418)]⟩,
     ⟨(blockIndex 72), (blockIndex 74), mark72, mark74, template118, [
       (EN.Certificate.SharedKeys.v11942, maskMove201), (EN.Certificate.SharedKeys.v15772,
       maskMove412)]⟩,
     ⟨(blockIndex 72), (blockIndex 75), mark72, mark75, template118, [
       (EN.Certificate.SharedKeys.v11942, maskMove203), (EN.Certificate.SharedKeys.v15765,
       maskMove415)]⟩,
     ⟨(blockIndex 72), (blockIndex 110), mark72, mark110, template119, [
       (EN.Certificate.SharedKeys.v15370, maskMove241), (EN.Certificate.SharedKeys.v15847,
       maskMove454)]⟩,
     ⟨(blockIndex 72), (blockIndex 111), mark72, mark111, template119, [
       (EN.Certificate.SharedKeys.v15336, maskMove243), (EN.Certificate.SharedKeys.v15860,
       maskMove456)]⟩,
     ⟨(blockIndex 72), (blockIndex 112), mark72, mark112, template119, [
       (EN.Certificate.SharedKeys.v15329, maskMove244), (EN.Certificate.SharedKeys.v15856,
       maskMove459)]⟩,
     ⟨(blockIndex 72), (blockIndex 113), mark72, mark113, template119, [
       (EN.Certificate.SharedKeys.v15380, maskMove243), (EN.Certificate.SharedKeys.v15860,
       maskMove458)]⟩,
     ⟨(blockIndex 72), (blockIndex 114), mark72, mark114, template119, [
       (EN.Certificate.SharedKeys.v15387, maskMove242), (EN.Certificate.SharedKeys.v15874,
       maskMove452)]⟩,
     ⟨(blockIndex 72), (blockIndex 115), mark72, mark115, template119, [
       (EN.Certificate.SharedKeys.v15394, maskMove242), (EN.Certificate.SharedKeys.v15874,
       maskMove454)]⟩,
     ⟨(blockIndex 72), (blockIndex 133), mark72, mark133, template121, [
       (EN.Certificate.SharedKeys.v15349, maskMove305), (EN.Certificate.SharedKeys.v15865,
       maskMove532)]⟩,
     ⟨(blockIndex 72), (blockIndex 135), mark72, mark135, template121, [
       (EN.Certificate.SharedKeys.v15410, maskMove305), (EN.Certificate.SharedKeys.v15882,
       maskMove531)]⟩,
     ⟨(blockIndex 72), (blockIndex 136), mark72, mark136, template121, [
       (EN.Certificate.SharedKeys.v15286, maskMove305), (EN.Certificate.SharedKeys.v15830,
       maskMove537)]⟩,
     ⟨(blockIndex 72), (blockIndex 137), mark72, mark137, template121, [
       (EN.Certificate.SharedKeys.v15355, maskMove307), (EN.Certificate.SharedKeys.v15870,
       maskMove536)]⟩,
     ⟨(blockIndex 72), (blockIndex 138), mark72, mark138, template121, [
       (EN.Certificate.SharedKeys.v15392, maskMove305), (EN.Certificate.SharedKeys.v15871,
       maskMove534)]⟩,
     ⟨(blockIndex 72), (blockIndex 141), mark72, mark141, template121, [
       (EN.Certificate.SharedKeys.v15420, maskMove307), (EN.Certificate.SharedKeys.v15885,
       maskMove539)]⟩] (by checked_rfl)

end Representatives2144

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives2176


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 142), mark72, mark142, template122, [
      (EN.Certificate.SharedKeys.v15721, maskMove320), (EN.Certificate.SharedKeys.v15901,
      maskMove552)]⟩,
     ⟨(blockIndex 72), (blockIndex 144), mark72, mark144, template122, [
       (EN.Certificate.SharedKeys.v15754, maskMove320), (EN.Certificate.SharedKeys.v15919,
       maskMove551)]⟩,
     ⟨(blockIndex 72), (blockIndex 145), mark72, mark145, template122, [
       (EN.Certificate.SharedKeys.v15754, maskMove321), (EN.Certificate.SharedKeys.v15901,
       maskMove555)]⟩,
     ⟨(blockIndex 72), (blockIndex 146), mark72, mark146, template122, [
       (EN.Certificate.SharedKeys.v15731, maskMove327), (EN.Certificate.SharedKeys.v15909,
       maskMove566)]⟩,
     ⟨(blockIndex 72), (blockIndex 147), mark72, mark147, template122, [
       (EN.Certificate.SharedKeys.v15771, maskMove322), (EN.Certificate.SharedKeys.v15928,
       maskMove556)]⟩,
     ⟨(blockIndex 72), (blockIndex 148), mark72, mark148, template122, [
       (EN.Certificate.SharedKeys.v15771, maskMove323), (EN.Certificate.SharedKeys.v15909,
       maskMove568)]⟩,
     ⟨(blockIndex 72), (blockIndex 151), mark72, mark151, template122, [
       (EN.Certificate.SharedKeys.v15793, maskMove320), (EN.Certificate.SharedKeys.v15928,
       maskMove561)]⟩,
     ⟨(blockIndex 72), (blockIndex 152), mark72, mark152, template123, [
       (EN.Certificate.SharedKeys.v03680, maskMove53)]⟩,
     ⟨(blockIndex 72), (blockIndex 154), mark72, mark154, template123, [
       (EN.Certificate.SharedKeys.v03726, maskMove52)]⟩,
     ⟨(blockIndex 72), (blockIndex 155), mark72, mark155, template123, [
       (EN.Certificate.SharedKeys.v03692, maskMove63)]⟩,
     ⟨(blockIndex 72), (blockIndex 156), mark72, mark156, template123, [
       (EN.Certificate.SharedKeys.v03753, maskMove56)]⟩,
     ⟨(blockIndex 73), (blockIndex 73), mark73, mark73, template118, [
       (EN.Certificate.SharedKeys.v11906, maskMove208), (EN.Certificate.SharedKeys.v15702,
       maskMove418)]⟩,
     ⟨(blockIndex 73), (blockIndex 74), mark73, mark74, template118, [
       (EN.Certificate.SharedKeys.v11915, maskMove204), (EN.Certificate.SharedKeys.v15719,
       maskMove416)]⟩,
     ⟨(blockIndex 73), (blockIndex 75), mark73, mark75, template118, [
       (EN.Certificate.SharedKeys.v11915, maskMove206), (EN.Certificate.SharedKeys.v15713,
       maskMove417)]⟩,
     ⟨(blockIndex 73), (blockIndex 111), mark73, mark111, template119, [
       (EN.Certificate.SharedKeys.v15293, maskMove243), (EN.Certificate.SharedKeys.v15836,
       maskMove455)]⟩,
     ⟨(blockIndex 73), (blockIndex 112), mark73, mark112, template119, [
       (EN.Certificate.SharedKeys.v15298, maskMove243), (EN.Certificate.SharedKeys.v15846,
       maskMove459)]⟩,
     ⟨(blockIndex 73), (blockIndex 113), mark73, mark113, template119, [
       (EN.Certificate.SharedKeys.v15305, maskMove243), (EN.Certificate.SharedKeys.v15841,
       maskMove455)]⟩,
     ⟨(blockIndex 73), (blockIndex 114), mark73, mark114, template119, [
       (EN.Certificate.SharedKeys.v15343, maskMove243), (EN.Certificate.SharedKeys.v15866,
       maskMove455)]⟩,
     ⟨(blockIndex 73), (blockIndex 115), mark73, mark115, template119, [
       (EN.Certificate.SharedKeys.v15357, maskMove243), (EN.Certificate.SharedKeys.v15873,
       maskMove455)]⟩,
     ⟨(blockIndex 73), (blockIndex 133), mark73, mark133, template121, [
       (EN.Certificate.SharedKeys.v15268, maskMove305), (EN.Certificate.SharedKeys.v15825,
       maskMove531)]⟩,
     ⟨(blockIndex 73), (blockIndex 135), mark73, mark135, template121, [
       (EN.Certificate.SharedKeys.v15280, maskMove307), (EN.Certificate.SharedKeys.v15830,
       maskMove536)]⟩,
     ⟨(blockIndex 73), (blockIndex 136), mark73, mark136, template121, [
       (EN.Certificate.SharedKeys.v15262, maskMove307), (EN.Certificate.SharedKeys.v15820,
       maskMove539)]⟩,
     ⟨(blockIndex 73), (blockIndex 137), mark73, mark137, template121, [
       (EN.Certificate.SharedKeys.v15267, maskMove307), (EN.Certificate.SharedKeys.v15823,
       maskMove539)]⟩,
     ⟨(blockIndex 73), (blockIndex 138), mark73, mark138, template121, [
       (EN.Certificate.SharedKeys.v15275, maskMove305), (EN.Certificate.SharedKeys.v15824,
       maskMove533)]⟩,
     ⟨(blockIndex 73), (blockIndex 141), mark73, mark141, template121, [
       (EN.Certificate.SharedKeys.v15285, maskMove307), (EN.Certificate.SharedKeys.v15829,
       maskMove539)]⟩,
     ⟨(blockIndex 73), (blockIndex 142), mark73, mark142, template122, [
       (EN.Certificate.SharedKeys.v15707, maskMove325), (EN.Certificate.SharedKeys.v15894,
       maskMove563)]⟩,
     ⟨(blockIndex 73), (blockIndex 144), mark73, mark144, template122, [
       (EN.Certificate.SharedKeys.v15726, maskMove327), (EN.Certificate.SharedKeys.v15909,
       maskMove565)]⟩,
     ⟨(blockIndex 73), (blockIndex 145), mark73, mark145, template122, [
       (EN.Certificate.SharedKeys.v15726, maskMove328), (EN.Certificate.SharedKeys.v15904,
       maskMove573)]⟩,
     ⟨(blockIndex 73), (blockIndex 146), mark73, mark146, template122, [
       (EN.Certificate.SharedKeys.v15702, maskMove327), (EN.Certificate.SharedKeys.v15889,
       maskMove573)]⟩,
     ⟨(blockIndex 73), (blockIndex 147), mark73, mark147, template122, [
       (EN.Certificate.SharedKeys.v15713, maskMove325), (EN.Certificate.SharedKeys.v15899,
       maskMove569)]⟩,
     ⟨(blockIndex 73), (blockIndex 148), mark73, mark148, template122, [
       (EN.Certificate.SharedKeys.v15713, maskMove326), (EN.Certificate.SharedKeys.v15893,
       maskMove571)]⟩,
     ⟨(blockIndex 73), (blockIndex 151), mark73, mark151, template122, [
       (EN.Certificate.SharedKeys.v15736, maskMove327), (EN.Certificate.SharedKeys.v15908,
       maskMove573)]⟩] (by checked_rfl)

end Representatives2176

namespace Representatives2208


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 152), mark73, mark152, template123, [
      (EN.Certificate.SharedKeys.v03657, maskMove60)]⟩,
     ⟨(blockIndex 73), (blockIndex 154), mark73, mark154, template123, [
       (EN.Certificate.SharedKeys.v03692, maskMove62)]⟩,
     ⟨(blockIndex 73), (blockIndex 155), mark73, mark155, template123, [
       (EN.Certificate.SharedKeys.v03645, maskMove62)]⟩,
     ⟨(blockIndex 73), (blockIndex 156), mark73, mark156, template123, [
       (EN.Certificate.SharedKeys.v03671, maskMove60)]⟩,
     ⟨(blockIndex 74), (blockIndex 74), mark74, mark74, template118, [
       (EN.Certificate.SharedKeys.v11926, maskMove204), (EN.Certificate.SharedKeys.v15782,
       maskMove416)]⟩,
     ⟨(blockIndex 74), (blockIndex 75), mark74, mark75, template118, [
       (EN.Certificate.SharedKeys.v11931, maskMove205), (EN.Certificate.SharedKeys.v15753,
       maskMove417)]⟩,
     ⟨(blockIndex 74), (blockIndex 76), mark74, mark76, template118, [
       (EN.Certificate.SharedKeys.v11936, maskMove208), (EN.Certificate.SharedKeys.v15787,
       maskMove418)]⟩,
     ⟨(blockIndex 74), (blockIndex 77), mark74, mark77, template118, [
       (EN.Certificate.SharedKeys.v11941, maskMove210), (EN.Certificate.SharedKeys.v15770,
       maskMove419)]⟩,
     ⟨(blockIndex 74), (blockIndex 111), mark74, mark111, template119, [
       (EN.Certificate.SharedKeys.v15298, maskMove243), (EN.Certificate.SharedKeys.v15846,
       maskMove459)]⟩,
     ⟨(blockIndex 74), (blockIndex 113), mark74, mark113, template119, [
       (EN.Certificate.SharedKeys.v15312, maskMove244), (EN.Certificate.SharedKeys.v15846,
       maskMove460)]⟩,
     ⟨(blockIndex 74), (blockIndex 114), mark74, mark114, template119, [
       (EN.Certificate.SharedKeys.v15343, maskMove244), (EN.Certificate.SharedKeys.v15866,
       maskMove459)]⟩,
     ⟨(blockIndex 74), (blockIndex 115), mark74, mark115, template119, [
       (EN.Certificate.SharedKeys.v15350, maskMove244), (EN.Certificate.SharedKeys.v15866,
       maskMove460)]⟩,
     ⟨(blockIndex 74), (blockIndex 129), mark74, mark129, template120, [
       (EN.Certificate.SharedKeys.v15405, maskMove299), (EN.Certificate.SharedKeys.v15878,
       maskMove525)]⟩,
     ⟨(blockIndex 74), (blockIndex 131), mark74, mark131, template120, [
       (EN.Certificate.SharedKeys.v15386, maskMove299), (EN.Certificate.SharedKeys.v15873,
       maskMove524)]⟩,
     ⟨(blockIndex 74), (blockIndex 132), mark74, mark132, template120, [
       (EN.Certificate.SharedKeys.v15411, maskMove300), (EN.Certificate.SharedKeys.v15883,
       maskMove525)]⟩,
     ⟨(blockIndex 74), (blockIndex 133), mark74, mark133, template121, [
       (EN.Certificate.SharedKeys.v15297, maskMove307), (EN.Certificate.SharedKeys.v15845,
       maskMove536)]⟩,
     ⟨(blockIndex 74), (blockIndex 134), mark74, mark134, template121, [
       (EN.Certificate.SharedKeys.v15322, maskMove307), (EN.Certificate.SharedKeys.v15859,
       maskMove536)]⟩,
     ⟨(blockIndex 74), (blockIndex 135), mark74, mark135, template121, [
       (EN.Certificate.SharedKeys.v15341, maskMove307), (EN.Certificate.SharedKeys.v15863,
       maskMove536)]⟩,
     ⟨(blockIndex 74), (blockIndex 136), mark74, mark136, template121, [
       (EN.Certificate.SharedKeys.v15267, maskMove307), (EN.Certificate.SharedKeys.v15823,
       maskMove539)]⟩,
     ⟨(blockIndex 74), (blockIndex 137), mark74, mark137, template121, [
       (EN.Certificate.SharedKeys.v15291, maskMove307), (EN.Certificate.SharedKeys.v15833,
       maskMove539)]⟩,
     ⟨(blockIndex 74), (blockIndex 138), mark74, mark138, template121, [
       (EN.Certificate.SharedKeys.v15310, maskMove307), (EN.Certificate.SharedKeys.v15844,
       maskMove539)]⟩,
     ⟨(blockIndex 74), (blockIndex 139), mark74, mark139, template121, [
       (EN.Certificate.SharedKeys.v15317, maskMove307), (EN.Certificate.SharedKeys.v15849,
       maskMove539)]⟩,
     ⟨(blockIndex 74), (blockIndex 140), mark74, mark140, template121, [
       (EN.Certificate.SharedKeys.v15334, maskMove307), (EN.Certificate.SharedKeys.v15858,
       maskMove539)]⟩,
     ⟨(blockIndex 74), (blockIndex 141), mark74, mark141, template121, [
       (EN.Certificate.SharedKeys.v15348, maskMove307), (EN.Certificate.SharedKeys.v15862,
       maskMove539)]⟩,
     ⟨(blockIndex 74), (blockIndex 142), mark74, mark142, template122, [
       (EN.Certificate.SharedKeys.v15714, maskMove322), (EN.Certificate.SharedKeys.v15900,
       maskMove556)]⟩,
     ⟨(blockIndex 74), (blockIndex 143), mark74, mark143, template122, [
       (EN.Certificate.SharedKeys.v15727, maskMove324), (EN.Certificate.SharedKeys.v15910,
       maskMove559)]⟩,
     ⟨(blockIndex 74), (blockIndex 144), mark74, mark144, template122, [
       (EN.Certificate.SharedKeys.v15760, maskMove322), (EN.Certificate.SharedKeys.v15924,
       maskMove556)]⟩,
     ⟨(blockIndex 74), (blockIndex 145), mark74, mark145, template122, [
       (EN.Certificate.SharedKeys.v15765, maskMove322), (EN.Certificate.SharedKeys.v15910,
       maskMove561)]⟩,
     ⟨(blockIndex 74), (blockIndex 146), mark74, mark146, template122, [
       (EN.Certificate.SharedKeys.v15713, maskMove325), (EN.Certificate.SharedKeys.v15899,
       maskMove569)]⟩,
     ⟨(blockIndex 74), (blockIndex 147), mark74, mark147, template122, [
       (EN.Certificate.SharedKeys.v15742, maskMove325), (EN.Certificate.SharedKeys.v15914,
       maskMove571)]⟩,
     ⟨(blockIndex 74), (blockIndex 148), mark74, mark148, template122, [
       (EN.Certificate.SharedKeys.v15747, maskMove325), (EN.Certificate.SharedKeys.v15899,
       maskMove571)]⟩,
     ⟨(blockIndex 74), (blockIndex 149), mark74, mark149, template122, [
       (EN.Certificate.SharedKeys.v15759, maskMove327), (EN.Certificate.SharedKeys.v15923,
       maskMove573)]⟩] (by checked_rfl)

end Representatives2208

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives2240


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 150), mark74, mark150, template122, [
      (EN.Certificate.SharedKeys.v15764, maskMove328), (EN.Certificate.SharedKeys.v15908,
      maskMove575)]⟩,
     ⟨(blockIndex 74), (blockIndex 151), mark74, mark151, template122, [
       (EN.Certificate.SharedKeys.v15777, maskMove325), (EN.Certificate.SharedKeys.v15923,
       maskMove574)]⟩,
     ⟨(blockIndex 74), (blockIndex 152), mark74, mark152, template123, [
       (EN.Certificate.SharedKeys.v03675, maskMove56)]⟩,
     ⟨(blockIndex 74), (blockIndex 153), mark74, mark153, template123, [
       (EN.Certificate.SharedKeys.v03696, maskMove58)]⟩,
     ⟨(blockIndex 74), (blockIndex 154), mark74, mark154, template123, [
       (EN.Certificate.SharedKeys.v03740, maskMove56)]⟩,
     ⟨(blockIndex 74), (blockIndex 155), mark74, mark155, template123, [
       (EN.Certificate.SharedKeys.v03671, maskMove60)]⟩,
     ⟨(blockIndex 74), (blockIndex 156), mark74, mark156, template123, [
       (EN.Certificate.SharedKeys.v03708, maskMove60)]⟩,
     ⟨(blockIndex 74), (blockIndex 157), mark74, mark157, template123, [
       (EN.Certificate.SharedKeys.v03736, maskMove62)]⟩,
     ⟨(blockIndex 75), (blockIndex 75), mark75, mark75, template118, [
       (EN.Certificate.SharedKeys.v11931, maskMove207), (EN.Certificate.SharedKeys.v15747,
       maskMove416)]⟩,
     ⟨(blockIndex 75), (blockIndex 77), mark75, mark77, template118, [
       (EN.Certificate.SharedKeys.v11941, maskMove211), (EN.Certificate.SharedKeys.v15764,
       maskMove419)]⟩,
     ⟨(blockIndex 75), (blockIndex 113), mark75, mark113, template119, [
       (EN.Certificate.SharedKeys.v15369, maskMove243), (EN.Certificate.SharedKeys.v15846,
       maskMove461)]⟩,
     ⟨(blockIndex 75), (blockIndex 115), mark75, mark115, template119, [
       (EN.Certificate.SharedKeys.v15393, maskMove244), (EN.Certificate.SharedKeys.v15873,
       maskMove461)]⟩,
     ⟨(blockIndex 75), (blockIndex 132), mark75, mark132, template120, [
       (EN.Certificate.SharedKeys.v15421, maskMove299), (EN.Certificate.SharedKeys.v15886,
       maskMove526)]⟩,
     ⟨(blockIndex 75), (blockIndex 133), mark75, mark133, template121, [
       (EN.Certificate.SharedKeys.v15311, maskMove305), (EN.Certificate.SharedKeys.v15845,
       maskMove537)]⟩,
     ⟨(blockIndex 75), (blockIndex 134), mark75, mark134, template121, [
       (EN.Certificate.SharedKeys.v15335, maskMove306), (EN.Certificate.SharedKeys.v15859,
       maskMove537)]⟩,
     ⟨(blockIndex 75), (blockIndex 135), mark75, mark135, template121, [
       (EN.Certificate.SharedKeys.v15384, maskMove307), (EN.Certificate.SharedKeys.v15870,
       maskMove537)]⟩,
     ⟨(blockIndex 75), (blockIndex 136), mark75, mark136, template121, [
       (EN.Certificate.SharedKeys.v15274, maskMove307), (EN.Certificate.SharedKeys.v15823,
       maskMove540)]⟩,
     ⟨(blockIndex 75), (blockIndex 137), mark75, mark137, template121, [
       (EN.Certificate.SharedKeys.v15303, maskMove307), (EN.Certificate.SharedKeys.v15839,
       maskMove539)]⟩,
     ⟨(blockIndex 75), (blockIndex 138), mark75, mark138, template121, [
       (EN.Certificate.SharedKeys.v15368, maskMove307), (EN.Certificate.SharedKeys.v15844,
       maskMove540)]⟩,
     ⟨(blockIndex 75), (blockIndex 139), mark75, mark139, template121, [
       (EN.Certificate.SharedKeys.v15327, maskMove308), (EN.Certificate.SharedKeys.v15854,
       maskMove540)]⟩,
     ⟨(blockIndex 75), (blockIndex 140), mark75, mark140, template121, [
       (EN.Certificate.SharedKeys.v15379, maskMove307), (EN.Certificate.SharedKeys.v15858,
       maskMove540)]⟩,
     ⟨(blockIndex 75), (blockIndex 141), mark75, mark141, template121, [
       (EN.Certificate.SharedKeys.v15391, maskMove307), (EN.Certificate.SharedKeys.v15869,
       maskMove540)]⟩,
     ⟨(blockIndex 75), (blockIndex 142), mark75, mark142, template122, [
       (EN.Certificate.SharedKeys.v15720, maskMove322), (EN.Certificate.SharedKeys.v15900,
       maskMove557)]⟩,
     ⟨(blockIndex 75), (blockIndex 143), mark75, mark143, template122, [
       (EN.Certificate.SharedKeys.v15732, maskMove324), (EN.Certificate.SharedKeys.v15910,
       maskMove560)]⟩,
     ⟨(blockIndex 75), (blockIndex 144), mark75, mark144, template122, [
       (EN.Certificate.SharedKeys.v15772, maskMove320), (EN.Certificate.SharedKeys.v15928,
       maskMove557)]⟩,
     ⟨(blockIndex 75), (blockIndex 145), mark75, mark145, template122, [
       (EN.Certificate.SharedKeys.v15772, maskMove321), (EN.Certificate.SharedKeys.v15910,
       maskMove562)]⟩,
     ⟨(blockIndex 75), (blockIndex 146), mark75, mark146, template122, [
       (EN.Certificate.SharedKeys.v15719, maskMove325), (EN.Certificate.SharedKeys.v15899,
       maskMove570)]⟩,
     ⟨(blockIndex 75), (blockIndex 147), mark75, mark147, template122, [
       (EN.Certificate.SharedKeys.v15753, maskMove325), (EN.Certificate.SharedKeys.v15918,
       maskMove571)]⟩,
     ⟨(blockIndex 75), (blockIndex 148), mark75, mark148, template122, [
       (EN.Certificate.SharedKeys.v15753, maskMove326), (EN.Certificate.SharedKeys.v15899,
       maskMove572)]⟩,
     ⟨(blockIndex 75), (blockIndex 149), mark75, mark149, template122, [
       (EN.Certificate.SharedKeys.v15770, maskMove327), (EN.Certificate.SharedKeys.v15927,
       maskMove573)]⟩,
     ⟨(blockIndex 75), (blockIndex 150), mark75, mark150, template122, [
       (EN.Certificate.SharedKeys.v15770, maskMove328), (EN.Certificate.SharedKeys.v15908,
       maskMove576)]⟩,
     ⟨(blockIndex 75), (blockIndex 151), mark75, mark151, template122, [
       (EN.Certificate.SharedKeys.v15792, maskMove325), (EN.Certificate.SharedKeys.v15927,
       maskMove574)]⟩] (by checked_rfl)

end Representatives2240

namespace Representatives2272


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 152), mark75, mark152, template123, [
      (EN.Certificate.SharedKeys.v03675, maskMove57)]⟩,
     ⟨(blockIndex 75), (blockIndex 153), mark75, mark153, template123, [
       (EN.Certificate.SharedKeys.v03696, maskMove59)]⟩,
     ⟨(blockIndex 75), (blockIndex 154), mark75, mark154, template123, [
       (EN.Certificate.SharedKeys.v03753, maskMove57)]⟩,
     ⟨(blockIndex 75), (blockIndex 155), mark75, mark155, template123, [
       (EN.Certificate.SharedKeys.v03671, maskMove61)]⟩,
     ⟨(blockIndex 75), (blockIndex 156), mark75, mark156, template123, [
       (EN.Certificate.SharedKeys.v03722, maskMove60)]⟩,
     ⟨(blockIndex 75), (blockIndex 157), mark75, mark157, template123, [
       (EN.Certificate.SharedKeys.v03750, maskMove62)]⟩,
     ⟨(blockIndex 133), (blockIndex 133), mark133, mark133, template124, [
       (EN.Certificate.SharedKeys.v11925, maskMove329), (EN.Certificate.SharedKeys.v15780,
       maskMove577)]⟩,
     ⟨(blockIndex 133), (blockIndex 134), mark133, mark134, template124, [
       (EN.Certificate.SharedKeys.v11935, maskMove329), (EN.Certificate.SharedKeys.v15785,
       maskMove577)]⟩,
     ⟨(blockIndex 133), (blockIndex 136), mark133, mark136, template124, [
       (EN.Certificate.SharedKeys.v11914, maskMove329), (EN.Certificate.SharedKeys.v15717,
       maskMove577)]⟩,
     ⟨(blockIndex 133), (blockIndex 138), mark133, mark138, template124, [
       (EN.Certificate.SharedKeys.v11930, maskMove331), (EN.Certificate.SharedKeys.v15750,
       maskMove578)]⟩,
     ⟨(blockIndex 133), (blockIndex 139), mark133, mark139, template124, [
       (EN.Certificate.SharedKeys.v11920, maskMove330), (EN.Certificate.SharedKeys.v15729,
       maskMove580)]⟩,
     ⟨(blockIndex 133), (blockIndex 140), mark133, mark140, template124, [
       (EN.Certificate.SharedKeys.v11940, maskMove332), (EN.Certificate.SharedKeys.v15767,
       maskMove579)]⟩,
     ⟨(blockIndex 133), (blockIndex 142), mark133, mark142, template125, [
       (EN.Certificate.SharedKeys.v15741, maskMove335), (EN.Certificate.SharedKeys.v15913,
       maskMove581)]⟩,
     ⟨(blockIndex 133), (blockIndex 143), mark133, mark143, template125, [
       (EN.Certificate.SharedKeys.v15758, maskMove335), (EN.Certificate.SharedKeys.v15922,
       maskMove581)]⟩,
     ⟨(blockIndex 133), (blockIndex 145), mark133, mark145, template125, [
       (EN.Certificate.SharedKeys.v15776, maskMove335), (EN.Certificate.SharedKeys.v15922,
       maskMove583)]⟩,
     ⟨(blockIndex 133), (blockIndex 146), mark133, mark146, template125, [
       (EN.Certificate.SharedKeys.v15712, maskMove335), (EN.Certificate.SharedKeys.v15898,
       maskMove581)]⟩,
     ⟨(blockIndex 133), (blockIndex 148), mark133, mark148, template125, [
       (EN.Certificate.SharedKeys.v15746, maskMove338), (EN.Certificate.SharedKeys.v15898,
       maskMove583)]⟩,
     ⟨(blockIndex 133), (blockIndex 149), mark133, mark149, template125, [
       (EN.Certificate.SharedKeys.v15725, maskMove337), (EN.Certificate.SharedKeys.v15907,
       maskMove584)]⟩,
     ⟨(blockIndex 133), (blockIndex 150), mark133, mark150, template125, [
       (EN.Certificate.SharedKeys.v15763, maskMove339), (EN.Certificate.SharedKeys.v15907,
       maskMove585)]⟩,
     ⟨(blockIndex 133), (blockIndex 152), mark133, mark152, template126, [
       (EN.Certificate.SharedKeys.v03705, maskMove97)]⟩,
     ⟨(blockIndex 133), (blockIndex 153), mark133, mark153, template126, [
       (EN.Certificate.SharedKeys.v03733, maskMove97)]⟩,
     ⟨(blockIndex 133), (blockIndex 155), mark133, mark155, template126, [
       (EN.Certificate.SharedKeys.v03668, maskMove97)]⟩,
     ⟨(blockIndex 133), (blockIndex 157), mark133, mark157, template126, [
       (EN.Certificate.SharedKeys.v03689, maskMove101)]⟩,
     ⟨(blockIndex 136), (blockIndex 136), mark136, mark136, template124, [
       (EN.Certificate.SharedKeys.v11905, maskMove334), (EN.Certificate.SharedKeys.v15700,
       maskMove577)]⟩,
     ⟨(blockIndex 136), (blockIndex 137), mark136, mark137, template124, [
       (EN.Certificate.SharedKeys.v11909, maskMove334), (EN.Certificate.SharedKeys.v15705,
       maskMove577)]⟩,
     ⟨(blockIndex 136), (blockIndex 138), mark136, mark138, template124, [
       (EN.Certificate.SharedKeys.v11913, maskMove334), (EN.Certificate.SharedKeys.v15710,
       maskMove578)]⟩,
     ⟨(blockIndex 136), (blockIndex 141), mark136, mark141, template124, [
       (EN.Certificate.SharedKeys.v11919, maskMove334), (EN.Certificate.SharedKeys.v15723,
       maskMove578)]⟩,
     ⟨(blockIndex 136), (blockIndex 142), mark136, mark142, template125, [
       (EN.Certificate.SharedKeys.v15712, maskMove335), (EN.Certificate.SharedKeys.v15898,
       maskMove581)]⟩,
     ⟨(blockIndex 136), (blockIndex 144), mark136, mark144, template125, [
       (EN.Certificate.SharedKeys.v15725, maskMove335), (EN.Certificate.SharedKeys.v15907,
       maskMove581)]⟩,
     ⟨(blockIndex 136), (blockIndex 145), mark136, mark145, template125, [
       (EN.Certificate.SharedKeys.v15735, maskMove338), (EN.Certificate.SharedKeys.v15907,
       maskMove582)]⟩,
     ⟨(blockIndex 136), (blockIndex 146), mark136, mark146, template125, [
       (EN.Certificate.SharedKeys.v15701, maskMove338), (EN.Certificate.SharedKeys.v15888,
       maskMove586)]⟩,
     ⟨(blockIndex 136), (blockIndex 147), mark136, mark147, template125, [
       (EN.Certificate.SharedKeys.v15706, maskMove338), (EN.Certificate.SharedKeys.v15892,
       maskMove586)]⟩] (by checked_rfl)

end Representatives2272

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340

namespace Representatives2304


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 136), (blockIndex 148), mark136, mark148, template125, [
      (EN.Certificate.SharedKeys.v15711, maskMove338), (EN.Certificate.SharedKeys.v15892,
      maskMove587)]⟩,
     ⟨(blockIndex 136), (blockIndex 151), mark136, mark151, template125, [
       (EN.Certificate.SharedKeys.v15724, maskMove338), (EN.Certificate.SharedKeys.v15903,
       maskMove586)]⟩,
     ⟨(blockIndex 136), (blockIndex 152), mark136, mark152, template126, [
       (EN.Certificate.SharedKeys.v03668, maskMove97)]⟩,
     ⟨(blockIndex 136), (blockIndex 154), mark136, mark154, template126, [
       (EN.Certificate.SharedKeys.v03689, maskMove97)]⟩,
     ⟨(blockIndex 136), (blockIndex 155), mark136, mark155, template126, [
       (EN.Certificate.SharedKeys.v03642, maskMove102)]⟩,
     ⟨(blockIndex 136), (blockIndex 156), mark136, mark156, template126, [
       (EN.Certificate.SharedKeys.v03654, maskMove102)]⟩,
     ⟨(blockIndex 138), (blockIndex 138), mark138, mark138, template124, [
       (EN.Certificate.SharedKeys.v11929, maskMove334), (EN.Certificate.SharedKeys.v15745,
       maskMove577)]⟩,
     ⟨(blockIndex 138), (blockIndex 140), mark138, mark140, template124, [
       (EN.Certificate.SharedKeys.v11939, maskMove333), (EN.Certificate.SharedKeys.v15762,
       maskMove577)]⟩,
     ⟨(blockIndex 138), (blockIndex 142), mark138, mark142, template125, [
       (EN.Certificate.SharedKeys.v15752, maskMove335), (EN.Certificate.SharedKeys.v15917,
       maskMove586)]⟩,
     ⟨(blockIndex 138), (blockIndex 143), mark138, mark143, template125, [
       (EN.Certificate.SharedKeys.v15769, maskMove336), (EN.Certificate.SharedKeys.v15926,
       maskMove586)]⟩,
     ⟨(blockIndex 138), (blockIndex 145), mark138, mark145, template125, [
       (EN.Certificate.SharedKeys.v15791, maskMove338), (EN.Certificate.SharedKeys.v15926,
       maskMove588)]⟩,
     ⟨(blockIndex 138), (blockIndex 146), mark138, mark146, template125, [
       (EN.Certificate.SharedKeys.v15718, maskMove338), (EN.Certificate.SharedKeys.v15897,
       maskMove586)]⟩,
     ⟨(blockIndex 138), (blockIndex 148), mark138, mark148, template125, [
       (EN.Certificate.SharedKeys.v15751, maskMove338), (EN.Certificate.SharedKeys.v15897,
       maskMove588)]⟩,
     ⟨(blockIndex 138), (blockIndex 149), mark138, mark149, template125, [
       (EN.Certificate.SharedKeys.v15730, maskMove340), (EN.Certificate.SharedKeys.v15906,
       maskMove589)]⟩,
     ⟨(blockIndex 138), (blockIndex 150), mark138, mark150, template125, [
       (EN.Certificate.SharedKeys.v15768, maskMove339), (EN.Certificate.SharedKeys.v15906,
       maskMove590)]⟩,
     ⟨(blockIndex 138), (blockIndex 152), mark138, mark152, template126, [
       (EN.Certificate.SharedKeys.v03719, maskMove102)]⟩,
     ⟨(blockIndex 138), (blockIndex 153), mark138, mark153, template126, [
       (EN.Certificate.SharedKeys.v03747, maskMove102)]⟩,
     ⟨(blockIndex 138), (blockIndex 155), mark138, mark155, template126, [
       (EN.Certificate.SharedKeys.v03666, maskMove102)]⟩,
     ⟨(blockIndex 138), (blockIndex 157), mark138, mark157, template126, [
       (EN.Certificate.SharedKeys.v03687, maskMove105)]⟩,
     ⟨(blockIndex 142), (blockIndex 142), mark142, mark142, template127, [
       (EN.Certificate.SharedKeys.v15890, maskMove343), (EN.Certificate.SharedKeys.v15931,
       maskMove594)]⟩,
     ⟨(blockIndex 142), (blockIndex 143), mark142, mark143, template127, [
       (EN.Certificate.SharedKeys.v15895, maskMove341), (EN.Certificate.SharedKeys.v15935,
       maskMove591)]⟩,
     ⟨(blockIndex 142), (blockIndex 145), mark142, mark145, template127, [
       (EN.Certificate.SharedKeys.v15901, maskMove342), (EN.Certificate.SharedKeys.v15935,
       maskMove592)]⟩,
     ⟨(blockIndex 142), (blockIndex 146), mark142, mark146, template127, [
       (EN.Certificate.SharedKeys.v15894, maskMove345), (EN.Certificate.SharedKeys.v15934,
       maskMove595)]⟩,
     ⟨(blockIndex 142), (blockIndex 148), mark142, mark148, template127, [
       (EN.Certificate.SharedKeys.v15900, maskMove344), (EN.Certificate.SharedKeys.v15934,
       maskMove596)]⟩,
     ⟨(blockIndex 142), (blockIndex 149), mark142, mark149, template127, [
       (EN.Certificate.SharedKeys.v15904, maskMove351), (EN.Certificate.SharedKeys.v15938,
       maskMove599)]⟩,
     ⟨(blockIndex 142), (blockIndex 150), mark142, mark150, template127, [
       (EN.Certificate.SharedKeys.v15910, maskMove344), (EN.Certificate.SharedKeys.v15938,
       maskMove600)]⟩,
     ⟨(blockIndex 142), (blockIndex 152), mark142, mark152, template128, [
       (EN.Certificate.SharedKeys.v03763, maskMove112)]⟩,
     ⟨(blockIndex 142), (blockIndex 153), mark142, mark153, template128, [
       (EN.Certificate.SharedKeys.v03775, maskMove106)]⟩,
     ⟨(blockIndex 142), (blockIndex 155), mark142, mark155, template128, [
       (EN.Certificate.SharedKeys.v03771, maskMove119)]⟩,
     ⟨(blockIndex 142), (blockIndex 157), mark142, mark157, template128, [
       (EN.Certificate.SharedKeys.v03782, maskMove128)]⟩,
     ⟨(blockIndex 145), (blockIndex 145), mark145, mark145, template127, [
       (EN.Certificate.SharedKeys.v15919, maskMove341), (EN.Certificate.SharedKeys.v15935,
       maskMove593)]⟩,
     ⟨(blockIndex 145), (blockIndex 146), mark145, mark146, template127, [
       (EN.Certificate.SharedKeys.v15909, maskMove346), (EN.Certificate.SharedKeys.v15938,
       maskMove597)]⟩] (by checked_rfl)

end Representatives2304

namespace Representatives2336


open EN.Certificate.ReplayGluingRows.Block340

open EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block340.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block340.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 145), (blockIndex 148), mark145, mark148, template127, [
      (EN.Certificate.SharedKeys.v15928, maskMove344), (EN.Certificate.SharedKeys.v15938,
      maskMove598)]⟩,
     ⟨(blockIndex 145), (blockIndex 152), mark145, mark152, template128, [
       (EN.Certificate.SharedKeys.v03775, maskMove107)]⟩,
     ⟨(blockIndex 145), (blockIndex 155), mark145, mark155, template128, [
       (EN.Certificate.SharedKeys.v03782, maskMove126)]⟩,
     ⟨(blockIndex 146), (blockIndex 146), mark146, mark146, template127, [
       (EN.Certificate.SharedKeys.v15889, maskMove349), (EN.Certificate.SharedKeys.v15930,
       maskMove604)]⟩,
     ⟨(blockIndex 146), (blockIndex 147), mark146, mark147, template127, [
       (EN.Certificate.SharedKeys.v15893, maskMove348), (EN.Certificate.SharedKeys.v15933,
       maskMove601)]⟩,
     ⟨(blockIndex 146), (blockIndex 148), mark146, mark148, template127, [
       (EN.Certificate.SharedKeys.v15899, maskMove347), (EN.Certificate.SharedKeys.v15933,
       maskMove602)]⟩,
     ⟨(blockIndex 146), (blockIndex 151), mark146, mark151, template127, [
       (EN.Certificate.SharedKeys.v15908, maskMove350), (EN.Certificate.SharedKeys.v15937,
       maskMove604)]⟩,
     ⟨(blockIndex 146), (blockIndex 152), mark146, mark152, template128, [
       (EN.Certificate.SharedKeys.v03771, maskMove119)]⟩,
     ⟨(blockIndex 146), (blockIndex 154), mark146, mark154, template128, [
       (EN.Certificate.SharedKeys.v03782, maskMove125)]⟩,
     ⟨(blockIndex 146), (blockIndex 155), mark146, mark155, template128, [
       (EN.Certificate.SharedKeys.v03760, maskMove135)]⟩,
     ⟨(blockIndex 146), (blockIndex 156), mark146, mark156, template128, [
       (EN.Certificate.SharedKeys.v03768, maskMove133)]⟩,
     ⟨(blockIndex 148), (blockIndex 148), mark148, mark148, template127, [
       (EN.Certificate.SharedKeys.v15918, maskMove348), (EN.Certificate.SharedKeys.v15933,
       maskMove603)]⟩,
     ⟨(blockIndex 148), (blockIndex 150), mark148, mark150, template127, [
       (EN.Certificate.SharedKeys.v15927, maskMove350), (EN.Certificate.SharedKeys.v15937,
       maskMove605)]⟩,
     ⟨(blockIndex 148), (blockIndex 152), mark148, mark152, template128, [
       (EN.Certificate.SharedKeys.v03771, maskMove120)]⟩,
     ⟨(blockIndex 148), (blockIndex 153), mark148, mark153, template128, [
       (EN.Certificate.SharedKeys.v03782, maskMove127)]⟩,
     ⟨(blockIndex 148), (blockIndex 155), mark148, mark155, template128, [
       (EN.Certificate.SharedKeys.v03768, maskMove134)]⟩,
     ⟨(blockIndex 148), (blockIndex 157), mark148, mark157, template128, [
       (EN.Certificate.SharedKeys.v03780, maskMove136)]⟩,
     ⟨(blockIndex 152), (blockIndex 152), mark152, mark152, template129, [
       (EN.Certificate.SharedKeys.v00683, maskMove5)]⟩,
     ⟨(blockIndex 152), (blockIndex 153), mark152, mark153, template129, [
       (EN.Certificate.SharedKeys.v00706, maskMove0)]⟩,
     ⟨(blockIndex 152), (blockIndex 155), mark152, mark155, template129, [
       (EN.Certificate.SharedKeys.v00697, maskMove10)]⟩,
     ⟨(blockIndex 152), (blockIndex 157), mark152, mark157, template129, [
       (EN.Certificate.SharedKeys.v00718, maskMove21)]⟩,
     ⟨(blockIndex 155), (blockIndex 155), mark155, mark155, template129, [
       (EN.Certificate.SharedKeys.v00678, maskMove18)]⟩,
     ⟨(blockIndex 155), (blockIndex 156), mark155, mark156, template129, [
       (EN.Certificate.SharedKeys.v00694, maskMove17)]⟩] (by checked_rfl)

end Representatives2336

end EN.Certificate.ReplayFlagActions.Block340
end
end
end
end
