/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block309.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock312FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock312MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock312TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GroupedProofsBlock312.B0000 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives0000


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 0), mark0, mark0, template0, [
      (EN.Certificate.SharedKeys.v00119, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 1), mark0, mark1, template0, [
       (EN.Certificate.SharedKeys.v00141, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 3), mark0, mark3, template1, [
       (EN.Certificate.SharedKeys.v00130, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 4), mark0, mark4, template2, [
       (EN.Certificate.SharedKeys.v00730, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 5), mark0, mark5, template1, [
       (EN.Certificate.SharedKeys.v00153, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 6), mark0, mark6, template2, [
       (EN.Certificate.SharedKeys.v00741, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 9), mark0, mark9, template2, [
       (EN.Certificate.SharedKeys.v00741, maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 10), mark0, mark10, template3, [
       (EN.Certificate.SharedKeys.v00123, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 11), mark0, mark11, template4, [
       (EN.Certificate.SharedKeys.v00756, maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 12), mark0, mark12, template3, [
       (EN.Certificate.SharedKeys.v00144, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 13), mark0, mark13, template4, [
       (EN.Certificate.SharedKeys.v00775, maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 16), mark0, mark16, template4, [
       (EN.Certificate.SharedKeys.v00793, maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 17), mark0, mark17, template5, [
       (EN.Certificate.SharedKeys.v00883, maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 18), mark0, mark18, template5, [
       (EN.Certificate.SharedKeys.v00914, maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 20), mark0, mark20, template5, [
       (EN.Certificate.SharedKeys.v00896, maskMove23)]⟩,
     ⟨(blockIndex 0), (blockIndex 21), mark0, mark21, template5, [
       (EN.Certificate.SharedKeys.v00932, maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 22), mark0, mark22, template6, [
       (EN.Certificate.SharedKeys.v00119, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 23), mark0, mark23, template6, [
       (EN.Certificate.SharedKeys.v00141, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 25), mark0, mark25, template7, [
       (EN.Certificate.SharedKeys.v00120, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 26), mark0, mark26, template8, [
       (EN.Certificate.SharedKeys.v00805, maskMove25)]⟩,
     ⟨(blockIndex 0), (blockIndex 27), mark0, mark27, template7, [
       (EN.Certificate.SharedKeys.v00147, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 28), mark0, mark28, template8, [
       (EN.Certificate.SharedKeys.v00768, maskMove25)]⟩,
     ⟨(blockIndex 0), (blockIndex 29), mark0, mark29, template7, [
       (EN.Certificate.SharedKeys.v00142, maskMove3)]⟩,
     ⟨(blockIndex 0), (blockIndex 30), mark0, mark30, template8, [
       (EN.Certificate.SharedKeys.v00824, maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 31), mark0, mark31, template8, [
       (EN.Certificate.SharedKeys.v00842, maskMove25)]⟩,
     ⟨(blockIndex 0), (blockIndex 32), mark0, mark32, template9, [
       (EN.Certificate.SharedKeys.v00944, maskMove27)]⟩,
     ⟨(blockIndex 0), (blockIndex 33), mark0, mark33, template9, [
       (EN.Certificate.SharedKeys.v00907, maskMove27)]⟩,
     ⟨(blockIndex 0), (blockIndex 34), mark0, mark34, template9, [
       (EN.Certificate.SharedKeys.v00958, maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 35), mark0, mark35, template9, [
       (EN.Certificate.SharedKeys.v00907, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 36), mark0, mark36, template9, [
       (EN.Certificate.SharedKeys.v00972, maskMove27)]⟩,
     ⟨(blockIndex 0), (blockIndex 37), mark0, mark37, template10, [
       (EN.Certificate.SharedKeys.v01278, maskMove31)]⟩,
     ⟨(blockIndex 0), (blockIndex 38), mark0, mark38, template10, [
       (EN.Certificate.SharedKeys.v01296, maskMove32)]⟩] (by checked_rfl)

/-- The checked representative for flag-pair orbit 0. -/
noncomputable def representative0 : VerifiedFlagAction.Representative block root flagsPresent :=
  representativesPart[0]' (by decide +kernel)

end Representatives0000

namespace Representatives0032


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 39), mark0, mark39, template10, [
      (EN.Certificate.SharedKeys.v01315, maskMove31)]⟩,
     ⟨(blockIndex 0), (blockIndex 40), mark0, mark40, template10, [
       (EN.Certificate.SharedKeys.v01336, maskMove31)]⟩,
     ⟨(blockIndex 0), (blockIndex 41), mark0, mark41, template10, [
       (EN.Certificate.SharedKeys.v01357, maskMove31)]⟩,
     ⟨(blockIndex 0), (blockIndex 42), mark0, mark42, template11, [
       (EN.Certificate.SharedKeys.v01526, maskMove33)]⟩,
     ⟨(blockIndex 0), (blockIndex 43), mark0, mark43, template11, [
       (EN.Certificate.SharedKeys.v01544, maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 44), mark0, mark44, template11, [
       (EN.Certificate.SharedKeys.v01563, maskMove33)]⟩,
     ⟨(blockIndex 0), (blockIndex 45), mark0, mark45, template11, [
       (EN.Certificate.SharedKeys.v01468, maskMove33)]⟩,
     ⟨(blockIndex 0), (blockIndex 46), mark0, mark46, template11, [
       (EN.Certificate.SharedKeys.v01584, maskMove33)]⟩,
     ⟨(blockIndex 0), (blockIndex 47), mark0, mark47, template11, [
       (EN.Certificate.SharedKeys.v01605, maskMove33)]⟩,
     ⟨(blockIndex 0), (blockIndex 71), mark0, mark71, template12, [
       (EN.Certificate.SharedKeys.v01373, maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 72), mark0, mark72, template12, [
       (EN.Certificate.SharedKeys.v01310, maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 74), mark0, mark74, template12, [
       (EN.Certificate.SharedKeys.v01389, maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 76), mark0, mark76, template13, [
       (EN.Certificate.SharedKeys.v01621, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 77), mark0, mark77, template13, [
       (EN.Certificate.SharedKeys.v01558, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 79), mark0, mark79, template13, [
       (EN.Certificate.SharedKeys.v01484, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 80), mark0, mark80, template13, [
       (EN.Certificate.SharedKeys.v01637, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 82), mark0, mark82, template14, [
       (EN.Certificate.SharedKeys.v01698, maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 83), mark0, mark83, template14, [
       (EN.Certificate.SharedKeys.v01713, maskMove51)]⟩,
     ⟨(blockIndex 0), (blockIndex 85), mark0, mark85, template14, [
       (EN.Certificate.SharedKeys.v01730, maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 86), mark0, mark86, template14, [
       (EN.Certificate.SharedKeys.v01741, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 88), mark0, mark88, template15, [
       (EN.Certificate.SharedKeys.v01779, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 89), mark0, mark89, template15, [
       (EN.Certificate.SharedKeys.v01794, maskMove62)]⟩,
     ⟨(blockIndex 0), (blockIndex 91), mark0, mark91, template15, [
       (EN.Certificate.SharedKeys.v01763, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 92), mark0, mark92, template15, [
       (EN.Certificate.SharedKeys.v01811, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 93), mark0, mark93, template15, [
       (EN.Certificate.SharedKeys.v01822, maskMove67)]⟩,
     ⟨(blockIndex 1), (blockIndex 1), mark1, mark1, template0, [
       (EN.Certificate.SharedKeys.v00114, maskMove4)]⟩,
     ⟨(blockIndex 1), (blockIndex 2), mark1, mark2, template0, [
       (EN.Certificate.SharedKeys.v00138, maskMove5)]⟩,
     ⟨(blockIndex 1), (blockIndex 3), mark1, mark3, template1, [
       (EN.Certificate.SharedKeys.v00153, maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 4), mark1, mark4, template2, [
       (EN.Certificate.SharedKeys.v00741, maskMove8)]⟩,
     ⟨(blockIndex 1), (blockIndex 5), mark1, mark5, template1, [
       (EN.Certificate.SharedKeys.v00127, maskMove4)]⟩,
     ⟨(blockIndex 1), (blockIndex 6), mark1, mark6, template2, [
       (EN.Certificate.SharedKeys.v00727, maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 7), mark1, mark7, template1, [
       (EN.Certificate.SharedKeys.v00151, maskMove5)]⟩] (by checked_rfl)

end Representatives0032

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives0064


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 8), mark1, mark8, template2, [
      (EN.Certificate.SharedKeys.v00738, maskMove17)]⟩,
     ⟨(blockIndex 1), (blockIndex 9), mark1, mark9, template2, [
       (EN.Certificate.SharedKeys.v00738, maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 10), mark1, mark10, template3, [
       (EN.Certificate.SharedKeys.v00144, maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 11), mark1, mark11, template4, [
       (EN.Certificate.SharedKeys.v00775, maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 12), mark1, mark12, template3, [
       (EN.Certificate.SharedKeys.v00115, maskMove4)]⟩,
     ⟨(blockIndex 1), (blockIndex 13), mark1, mark13, template4, [
       (EN.Certificate.SharedKeys.v00812, maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 14), mark1, mark14, template3, [
       (EN.Certificate.SharedKeys.v00139, maskMove5)]⟩,
     ⟨(blockIndex 1), (blockIndex 15), mark1, mark15, template4, [
       (EN.Certificate.SharedKeys.v00830, maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 16), mark1, mark16, template4, [
       (EN.Certificate.SharedKeys.v00849, maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 17), mark1, mark17, template5, [
       (EN.Certificate.SharedKeys.v00914, maskMove21)]⟩,
     ⟨(blockIndex 1), (blockIndex 18), mark1, mark18, template5, [
       (EN.Certificate.SharedKeys.v00947, maskMove23)]⟩,
     ⟨(blockIndex 1), (blockIndex 19), mark1, mark19, template5, [
       (EN.Certificate.SharedKeys.v00961, maskMove23)]⟩,
     ⟨(blockIndex 1), (blockIndex 20), mark1, mark20, template5, [
       (EN.Certificate.SharedKeys.v00910, maskMove23)]⟩,
     ⟨(blockIndex 1), (blockIndex 21), mark1, mark21, template5, [
       (EN.Certificate.SharedKeys.v00975, maskMove23)]⟩,
     ⟨(blockIndex 1), (blockIndex 22), mark1, mark22, template6, [
       (EN.Certificate.SharedKeys.v00141, maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 23), mark1, mark23, template6, [
       (EN.Certificate.SharedKeys.v00114, maskMove4)]⟩,
     ⟨(blockIndex 1), (blockIndex 24), mark1, mark24, template6, [
       (EN.Certificate.SharedKeys.v00138, maskMove5)]⟩,
     ⟨(blockIndex 1), (blockIndex 25), mark1, mark25, template7, [
       (EN.Certificate.SharedKeys.v00147, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 26), mark1, mark26, template8, [
       (EN.Certificate.SharedKeys.v00768, maskMove25)]⟩,
     ⟨(blockIndex 1), (blockIndex 27), mark1, mark27, template7, [
       (EN.Certificate.SharedKeys.v00120, maskMove4)]⟩,
     ⟨(blockIndex 1), (blockIndex 28), mark1, mark28, template8, [
       (EN.Certificate.SharedKeys.v00750, maskMove26)]⟩,
     ⟨(blockIndex 1), (blockIndex 29), mark1, mark29, template7, [
       (EN.Certificate.SharedKeys.v00142, maskMove5)]⟩,
     ⟨(blockIndex 1), (blockIndex 30), mark1, mark30, template8, [
       (EN.Certificate.SharedKeys.v00766, maskMove26)]⟩,
     ⟨(blockIndex 1), (blockIndex 31), mark1, mark31, template8, [
       (EN.Certificate.SharedKeys.v00787, maskMove26)]⟩,
     ⟨(blockIndex 1), (blockIndex 32), mark1, mark32, template9, [
       (EN.Certificate.SharedKeys.v00907, maskMove27)]⟩,
     ⟨(blockIndex 1), (blockIndex 33), mark1, mark33, template9, [
       (EN.Certificate.SharedKeys.v00877, maskMove29)]⟩,
     ⟨(blockIndex 1), (blockIndex 34), mark1, mark34, template9, [
       (EN.Certificate.SharedKeys.v00905, maskMove29)]⟩,
     ⟨(blockIndex 1), (blockIndex 35), mark1, mark35, template9, [
       (EN.Certificate.SharedKeys.v00893, maskMove29)]⟩,
     ⟨(blockIndex 1), (blockIndex 36), mark1, mark36, template9, [
       (EN.Certificate.SharedKeys.v00926, maskMove29)]⟩,
     ⟨(blockIndex 1), (blockIndex 37), mark1, mark37, template10, [
       (EN.Certificate.SharedKeys.v01296, maskMove32)]⟩,
     ⟨(blockIndex 1), (blockIndex 38), mark1, mark38, template10, [
       (EN.Certificate.SharedKeys.v01275, maskMove32)]⟩,
     ⟨(blockIndex 1), (blockIndex 39), mark1, mark39, template10, [
       (EN.Certificate.SharedKeys.v01312, maskMove32)]⟩] (by checked_rfl)

end Representatives0064

namespace Representatives0096


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 40), mark1, mark40, template10, [
      (EN.Certificate.SharedKeys.v01354, maskMove32)]⟩,
     ⟨(blockIndex 1), (blockIndex 41), mark1, mark41, template10, [
       (EN.Certificate.SharedKeys.v01333, maskMove32)]⟩,
     ⟨(blockIndex 1), (blockIndex 42), mark1, mark42, template11, [
       (EN.Certificate.SharedKeys.v01544, maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 43), mark1, mark43, template11, [
       (EN.Certificate.SharedKeys.v01523, maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 44), mark1, mark44, template11, [
       (EN.Certificate.SharedKeys.v01560, maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 45), mark1, mark45, template11, [
       (EN.Certificate.SharedKeys.v01465, maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 46), mark1, mark46, template11, [
       (EN.Certificate.SharedKeys.v01602, maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 47), mark1, mark47, template11, [
       (EN.Certificate.SharedKeys.v01581, maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 48), mark1, mark48, template16, [
       (EN.Certificate.SharedKeys.v00142, maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 49), mark1, mark49, template17, [
       (EN.Certificate.SharedKeys.v00824, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 50), mark1, mark50, template16, [
       (EN.Certificate.SharedKeys.v00117, maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 51), mark1, mark51, template17, [
       (EN.Certificate.SharedKeys.v00803, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 52), mark1, mark52, template16, [
       (EN.Certificate.SharedKeys.v00142, maskMove4)]⟩,
     ⟨(blockIndex 1), (blockIndex 53), mark1, mark53, template17, [
       (EN.Certificate.SharedKeys.v00766, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 54), mark1, mark54, template17, [
       (EN.Certificate.SharedKeys.v00840, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 55), mark1, mark55, template18, [
       (EN.Certificate.SharedKeys.v00958, maskMove39)]⟩,
     ⟨(blockIndex 1), (blockIndex 56), mark1, mark56, template18, [
       (EN.Certificate.SharedKeys.v00942, maskMove39)]⟩,
     ⟨(blockIndex 1), (blockIndex 57), mark1, mark57, template18, [
       (EN.Certificate.SharedKeys.v00905, maskMove39)]⟩,
     ⟨(blockIndex 1), (blockIndex 58), mark1, mark58, template18, [
       (EN.Certificate.SharedKeys.v00905, maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 59), mark1, mark59, template18, [
       (EN.Certificate.SharedKeys.v00970, maskMove39)]⟩,
     ⟨(blockIndex 1), (blockIndex 60), mark1, mark60, template19, [
       (EN.Certificate.SharedKeys.v01315, maskMove41)]⟩,
     ⟨(blockIndex 1), (blockIndex 61), mark1, mark61, template19, [
       (EN.Certificate.SharedKeys.v01375, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 62), mark1, mark62, template19, [
       (EN.Certificate.SharedKeys.v01312, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 63), mark1, mark63, template19, [
       (EN.Certificate.SharedKeys.v01394, maskMove41)]⟩,
     ⟨(blockIndex 1), (blockIndex 64), mark1, mark64, template19, [
       (EN.Certificate.SharedKeys.v01391, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 65), mark1, mark65, template20, [
       (EN.Certificate.SharedKeys.v01563, maskMove43)]⟩,
     ⟨(blockIndex 1), (blockIndex 66), mark1, mark66, template20, [
       (EN.Certificate.SharedKeys.v01623, maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 67), mark1, mark67, template20, [
       (EN.Certificate.SharedKeys.v01560, maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 68), mark1, mark68, template20, [
       (EN.Certificate.SharedKeys.v01486, maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 69), mark1, mark69, template20, [
       (EN.Certificate.SharedKeys.v01642, maskMove43)]⟩,
     ⟨(blockIndex 1), (blockIndex 70), mark1, mark70, template20, [
       (EN.Certificate.SharedKeys.v01639, maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 71), mark1, mark71, template12, [
       (EN.Certificate.SharedKeys.v01310, maskMove45)]⟩] (by checked_rfl)

end Representatives0096

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives0128


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 72), mark1, mark72, template12, [
      (EN.Certificate.SharedKeys.v01273, maskMove45)]⟩,
     ⟨(blockIndex 1), (blockIndex 73), mark1, mark73, template12, [
       (EN.Certificate.SharedKeys.v01294, maskMove45)]⟩,
     ⟨(blockIndex 1), (blockIndex 74), mark1, mark74, template12, [
       (EN.Certificate.SharedKeys.v01331, maskMove45)]⟩,
     ⟨(blockIndex 1), (blockIndex 75), mark1, mark75, template12, [
       (EN.Certificate.SharedKeys.v01352, maskMove45)]⟩,
     ⟨(blockIndex 1), (blockIndex 76), mark1, mark76, template13, [
       (EN.Certificate.SharedKeys.v01558, maskMove47)]⟩,
     ⟨(blockIndex 1), (blockIndex 77), mark1, mark77, template13, [
       (EN.Certificate.SharedKeys.v01521, maskMove47)]⟩,
     ⟨(blockIndex 1), (blockIndex 78), mark1, mark78, template13, [
       (EN.Certificate.SharedKeys.v01542, maskMove47)]⟩,
     ⟨(blockIndex 1), (blockIndex 79), mark1, mark79, template13, [
       (EN.Certificate.SharedKeys.v01463, maskMove47)]⟩,
     ⟨(blockIndex 1), (blockIndex 80), mark1, mark80, template13, [
       (EN.Certificate.SharedKeys.v01579, maskMove47)]⟩,
     ⟨(blockIndex 1), (blockIndex 81), mark1, mark81, template13, [
       (EN.Certificate.SharedKeys.v01600, maskMove47)]⟩,
     ⟨(blockIndex 1), (blockIndex 82), mark1, mark82, template14, [
       (EN.Certificate.SharedKeys.v01713, maskMove51)]⟩,
     ⟨(blockIndex 1), (blockIndex 83), mark1, mark83, template14, [
       (EN.Certificate.SharedKeys.v01695, maskMove53)]⟩,
     ⟨(blockIndex 1), (blockIndex 84), mark1, mark84, template14, [
       (EN.Certificate.SharedKeys.v01711, maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 85), mark1, mark85, template14, [
       (EN.Certificate.SharedKeys.v01741, maskMove51)]⟩,
     ⟨(blockIndex 1), (blockIndex 86), mark1, mark86, template14, [
       (EN.Certificate.SharedKeys.v01727, maskMove53)]⟩,
     ⟨(blockIndex 1), (blockIndex 87), mark1, mark87, template14, [
       (EN.Certificate.SharedKeys.v01739, maskMove53)]⟩,
     ⟨(blockIndex 1), (blockIndex 88), mark1, mark88, template15, [
       (EN.Certificate.SharedKeys.v01794, maskMove62)]⟩,
     ⟨(blockIndex 1), (blockIndex 89), mark1, mark89, template15, [
       (EN.Certificate.SharedKeys.v01776, maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 90), mark1, mark90, template15, [
       (EN.Certificate.SharedKeys.v01792, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 91), mark1, mark91, template15, [
       (EN.Certificate.SharedKeys.v01760, maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 92), mark1, mark92, template15, [
       (EN.Certificate.SharedKeys.v01822, maskMove62)]⟩,
     ⟨(blockIndex 1), (blockIndex 93), mark1, mark93, template15, [
       (EN.Certificate.SharedKeys.v01808, maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 94), mark1, mark94, template15, [
       (EN.Certificate.SharedKeys.v01820, maskMove64)]⟩,
     ⟨(blockIndex 3), (blockIndex 3), mark3, mark3, template21, [
       (EN.Certificate.SharedKeys.v00135, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 4), mark3, mark4, template22, [
       (EN.Certificate.SharedKeys.v00735, maskMove6)]⟩,
     ⟨(blockIndex 3), (blockIndex 5), mark3, mark5, template21, [
       (EN.Certificate.SharedKeys.v00159, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 6), mark3, mark6, template22, [
       (EN.Certificate.SharedKeys.v00747, maskMove8)]⟩,
     ⟨(blockIndex 3), (blockIndex 9), mark3, mark9, template22, [
       (EN.Certificate.SharedKeys.v00747, maskMove10)]⟩,
     ⟨(blockIndex 3), (blockIndex 10), mark3, mark10, template23, [
       (EN.Certificate.SharedKeys.v00132, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 11), mark3, mark11, template24, [
       (EN.Certificate.SharedKeys.v00763, maskMove19)]⟩,
     ⟨(blockIndex 3), (blockIndex 12), mark3, mark12, template23, [
       (EN.Certificate.SharedKeys.v00155, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 13), mark3, mark13, template24, [
       (EN.Certificate.SharedKeys.v00784, maskMove19)]⟩] (by checked_rfl)

end Representatives0128

namespace Representatives0160


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 16), mark3, mark16, template24, [
      (EN.Certificate.SharedKeys.v00800, maskMove19)]⟩,
     ⟨(blockIndex 3), (blockIndex 17), mark3, mark17, template25, [
       (EN.Certificate.SharedKeys.v00890, maskMove21)]⟩,
     ⟨(blockIndex 3), (blockIndex 18), mark3, mark18, template25, [
       (EN.Certificate.SharedKeys.v00923, maskMove21)]⟩,
     ⟨(blockIndex 3), (blockIndex 20), mark3, mark20, template25, [
       (EN.Certificate.SharedKeys.v00902, maskMove23)]⟩,
     ⟨(blockIndex 3), (blockIndex 21), mark3, mark21, template25, [
       (EN.Certificate.SharedKeys.v00939, maskMove21)]⟩,
     ⟨(blockIndex 3), (blockIndex 22), mark3, mark22, template26, [
       (EN.Certificate.SharedKeys.v00130, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 23), mark3, mark23, template26, [
       (EN.Certificate.SharedKeys.v00153, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 25), mark3, mark25, template27, [
       (EN.Certificate.SharedKeys.v00131, maskMove1)]⟩,
     ⟨(blockIndex 3), (blockIndex 26), mark3, mark26, template28, [
       (EN.Certificate.SharedKeys.v00819, maskMove25)]⟩,
     ⟨(blockIndex 3), (blockIndex 27), mark3, mark27, template27, [
       (EN.Certificate.SharedKeys.v00156, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 28), mark3, mark28, template28, [
       (EN.Certificate.SharedKeys.v00782, maskMove25)]⟩,
     ⟨(blockIndex 3), (blockIndex 29), mark3, mark29, template27, [
       (EN.Certificate.SharedKeys.v00154, maskMove3)]⟩,
     ⟨(blockIndex 3), (blockIndex 30), mark3, mark30, template28, [
       (EN.Certificate.SharedKeys.v00835, maskMove26)]⟩,
     ⟨(blockIndex 3), (blockIndex 31), mark3, mark31, template28, [
       (EN.Certificate.SharedKeys.v00856, maskMove25)]⟩,
     ⟨(blockIndex 3), (blockIndex 32), mark3, mark32, template29, [
       (EN.Certificate.SharedKeys.v00954, maskMove27)]⟩,
     ⟨(blockIndex 3), (blockIndex 33), mark3, mark33, template29, [
       (EN.Certificate.SharedKeys.v00921, maskMove27)]⟩,
     ⟨(blockIndex 3), (blockIndex 34), mark3, mark34, template29, [
       (EN.Certificate.SharedKeys.v00966, maskMove29)]⟩,
     ⟨(blockIndex 3), (blockIndex 35), mark3, mark35, template29, [
       (EN.Certificate.SharedKeys.v00921, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 36), mark3, mark36, template29, [
       (EN.Certificate.SharedKeys.v00982, maskMove27)]⟩,
     ⟨(blockIndex 3), (blockIndex 37), mark3, mark37, template30, [
       (EN.Certificate.SharedKeys.v01290, maskMove31)]⟩,
     ⟨(blockIndex 3), (blockIndex 38), mark3, mark38, template30, [
       (EN.Certificate.SharedKeys.v01306, maskMove32)]⟩,
     ⟨(blockIndex 3), (blockIndex 39), mark3, mark39, template30, [
       (EN.Certificate.SharedKeys.v01327, maskMove31)]⟩,
     ⟨(blockIndex 3), (blockIndex 40), mark3, mark40, template30, [
       (EN.Certificate.SharedKeys.v01348, maskMove31)]⟩,
     ⟨(blockIndex 3), (blockIndex 41), mark3, mark41, template30, [
       (EN.Certificate.SharedKeys.v01369, maskMove31)]⟩,
     ⟨(blockIndex 3), (blockIndex 42), mark3, mark42, template31, [
       (EN.Certificate.SharedKeys.v01538, maskMove33)]⟩,
     ⟨(blockIndex 3), (blockIndex 43), mark3, mark43, template31, [
       (EN.Certificate.SharedKeys.v01554, maskMove34)]⟩,
     ⟨(blockIndex 3), (blockIndex 44), mark3, mark44, template31, [
       (EN.Certificate.SharedKeys.v01575, maskMove33)]⟩,
     ⟨(blockIndex 3), (blockIndex 45), mark3, mark45, template31, [
       (EN.Certificate.SharedKeys.v01480, maskMove33)]⟩,
     ⟨(blockIndex 3), (blockIndex 46), mark3, mark46, template31, [
       (EN.Certificate.SharedKeys.v01596, maskMove33)]⟩,
     ⟨(blockIndex 3), (blockIndex 47), mark3, mark47, template31, [
       (EN.Certificate.SharedKeys.v01617, maskMove33)]⟩,
     ⟨(blockIndex 3), (blockIndex 71), mark3, mark71, template32, [
       (EN.Certificate.SharedKeys.v01384, maskMove45)]⟩,
     ⟨(blockIndex 3), (blockIndex 72), mark3, mark72, template32, [
       (EN.Certificate.SharedKeys.v01325, maskMove45)]⟩] (by checked_rfl)

end Representatives0160

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives0192


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 74), mark3, mark74, template32, [
      (EN.Certificate.SharedKeys.v01404, maskMove45)]⟩,
     ⟨(blockIndex 3), (blockIndex 76), mark3, mark76, template33, [
       (EN.Certificate.SharedKeys.v01632, maskMove47)]⟩,
     ⟨(blockIndex 3), (blockIndex 77), mark3, mark77, template33, [
       (EN.Certificate.SharedKeys.v01573, maskMove47)]⟩,
     ⟨(blockIndex 3), (blockIndex 79), mark3, mark79, template33, [
       (EN.Certificate.SharedKeys.v01495, maskMove47)]⟩,
     ⟨(blockIndex 3), (blockIndex 80), mark3, mark80, template33, [
       (EN.Certificate.SharedKeys.v01652, maskMove47)]⟩,
     ⟨(blockIndex 3), (blockIndex 82), mark3, mark82, template34, [
       (EN.Certificate.SharedKeys.v01707, maskMove49)]⟩,
     ⟨(blockIndex 3), (blockIndex 83), mark3, mark83, template34, [
       (EN.Certificate.SharedKeys.v01723, maskMove51)]⟩,
     ⟨(blockIndex 3), (blockIndex 85), mark3, mark85, template34, [
       (EN.Certificate.SharedKeys.v01735, maskMove55)]⟩,
     ⟨(blockIndex 3), (blockIndex 86), mark3, mark86, template34, [
       (EN.Certificate.SharedKeys.v01747, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 88), mark3, mark88, template35, [
       (EN.Certificate.SharedKeys.v01788, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 89), mark3, mark89, template35, [
       (EN.Certificate.SharedKeys.v01804, maskMove62)]⟩,
     ⟨(blockIndex 3), (blockIndex 91), mark3, mark91, template35, [
       (EN.Certificate.SharedKeys.v01772, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 92), mark3, mark92, template35, [
       (EN.Certificate.SharedKeys.v01816, maskMove66)]⟩,
     ⟨(blockIndex 3), (blockIndex 93), mark3, mark93, template35, [
       (EN.Certificate.SharedKeys.v01828, maskMove67)]⟩,
     ⟨(blockIndex 4), (blockIndex 4), mark4, mark4, template36, [
       (EN.Certificate.SharedKeys.v03789, maskMove71), (EN.Certificate.SharedKeys.v03856,
       maskMove352)]⟩,
     ⟨(blockIndex 4), (blockIndex 5), mark4, mark5, template37, [
       (EN.Certificate.SharedKeys.v00747, maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 6), mark4, mark6, template36, [
       (EN.Certificate.SharedKeys.v03793, maskMove72), (EN.Certificate.SharedKeys.v03861,
       maskMove354)]⟩,
     ⟨(blockIndex 4), (blockIndex 9), mark4, mark9, template36, [
       (EN.Certificate.SharedKeys.v03793, maskMove73), (EN.Certificate.SharedKeys.v03845,
       maskMove353)]⟩,
     ⟨(blockIndex 4), (blockIndex 10), mark4, mark10, template38, [
       (EN.Certificate.SharedKeys.v00732, maskMove6)]⟩,
     ⟨(blockIndex 4), (blockIndex 11), mark4, mark11, template39, [
       (EN.Certificate.SharedKeys.v03798, maskMove78), (EN.Certificate.SharedKeys.v04071,
       maskMove358)]⟩,
     ⟨(blockIndex 4), (blockIndex 12), mark4, mark12, template38, [
       (EN.Certificate.SharedKeys.v00743, maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 13), mark4, mark13, template39, [
       (EN.Certificate.SharedKeys.v03804, maskMove78), (EN.Certificate.SharedKeys.v04083,
       maskMove358)]⟩,
     ⟨(blockIndex 4), (blockIndex 16), mark4, mark16, template39, [
       (EN.Certificate.SharedKeys.v03809, maskMove78), (EN.Certificate.SharedKeys.v04089,
       maskMove358)]⟩,
     ⟨(blockIndex 4), (blockIndex 17), mark4, mark17, template40, [
       (EN.Certificate.SharedKeys.v03837, maskMove81), (EN.Certificate.SharedKeys.v04153,
       maskMove360)]⟩,
     ⟨(blockIndex 4), (blockIndex 18), mark4, mark18, template40, [
       (EN.Certificate.SharedKeys.v03847, maskMove81), (EN.Certificate.SharedKeys.v04165,
       maskMove360)]⟩,
     ⟨(blockIndex 4), (blockIndex 20), mark4, mark20, template40, [
       (EN.Certificate.SharedKeys.v03841, maskMove83), (EN.Certificate.SharedKeys.v04135,
       maskMove360)]⟩,
     ⟨(blockIndex 4), (blockIndex 21), mark4, mark21, template40, [
       (EN.Certificate.SharedKeys.v03852, maskMove81), (EN.Certificate.SharedKeys.v04171,
       maskMove360)]⟩,
     ⟨(blockIndex 4), (blockIndex 22), mark4, mark22, template41, [
       (EN.Certificate.SharedKeys.v00730, maskMove6)]⟩,
     ⟨(blockIndex 4), (blockIndex 23), mark4, mark23, template41, [
       (EN.Certificate.SharedKeys.v00741, maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 25), mark4, mark25, template42, [
       (EN.Certificate.SharedKeys.v00731, maskMove7)]⟩,
     ⟨(blockIndex 4), (blockIndex 26), mark4, mark26, template43, [
       (EN.Certificate.SharedKeys.v03813, maskMove93), (EN.Certificate.SharedKeys.v04100,
       maskMove371)]⟩,
     ⟨(blockIndex 4), (blockIndex 27), mark4, mark27, template42, [
       (EN.Certificate.SharedKeys.v00744, maskMove6)]⟩] (by checked_rfl)

end Representatives0192

namespace Representatives0224


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 28), mark4, mark28, template43, [
      (EN.Certificate.SharedKeys.v03802, maskMove93), (EN.Certificate.SharedKeys.v04081,
      maskMove371)]⟩,
     ⟨(blockIndex 4), (blockIndex 29), mark4, mark29, template42, [
       (EN.Certificate.SharedKeys.v00742, maskMove11)]⟩,
     ⟨(blockIndex 4), (blockIndex 30), mark4, mark30, template43, [
       (EN.Certificate.SharedKeys.v03819, maskMove94), (EN.Certificate.SharedKeys.v04105,
       maskMove373)]⟩,
     ⟨(blockIndex 4), (blockIndex 31), mark4, mark31, template43, [
       (EN.Certificate.SharedKeys.v03825, maskMove93), (EN.Certificate.SharedKeys.v04111,
       maskMove371)]⟩,
     ⟨(blockIndex 4), (blockIndex 32), mark4, mark32, template44, [
       (EN.Certificate.SharedKeys.v03856, maskMove98), (EN.Certificate.SharedKeys.v04182,
       maskMove375)]⟩,
     ⟨(blockIndex 4), (blockIndex 33), mark4, mark33, template44, [
       (EN.Certificate.SharedKeys.v03845, maskMove98), (EN.Certificate.SharedKeys.v04163,
       maskMove375)]⟩,
     ⟨(blockIndex 4), (blockIndex 34), mark4, mark34, template44, [
       (EN.Certificate.SharedKeys.v03861, maskMove100), (EN.Certificate.SharedKeys.v04187,
       maskMove377)]⟩,
     ⟨(blockIndex 4), (blockIndex 35), mark4, mark35, template44, [
       (EN.Certificate.SharedKeys.v03845, maskMove99), (EN.Certificate.SharedKeys.v04140,
       maskMove375)]⟩,
     ⟨(blockIndex 4), (blockIndex 36), mark4, mark36, template44, [
       (EN.Certificate.SharedKeys.v03866, maskMove98), (EN.Certificate.SharedKeys.v04193,
       maskMove375)]⟩,
     ⟨(blockIndex 4), (blockIndex 37), mark4, mark37, template45, [
       (EN.Certificate.SharedKeys.v04071, maskMove118), (EN.Certificate.SharedKeys.v04321,
       maskMove385)]⟩,
     ⟨(blockIndex 4), (blockIndex 38), mark4, mark38, template45, [
       (EN.Certificate.SharedKeys.v04076, maskMove120), (EN.Certificate.SharedKeys.v04327,
       maskMove386)]⟩,
     ⟨(blockIndex 4), (blockIndex 39), mark4, mark39, template45, [
       (EN.Certificate.SharedKeys.v04083, maskMove118), (EN.Certificate.SharedKeys.v04333,
       maskMove385)]⟩,
     ⟨(blockIndex 4), (blockIndex 40), mark4, mark40, template45, [
       (EN.Certificate.SharedKeys.v04089, maskMove118), (EN.Certificate.SharedKeys.v04339,
       maskMove385)]⟩,
     ⟨(blockIndex 4), (blockIndex 41), mark4, mark41, template45, [
       (EN.Certificate.SharedKeys.v04095, maskMove118), (EN.Certificate.SharedKeys.v04346,
       maskMove385)]⟩,
     ⟨(blockIndex 4), (blockIndex 42), mark4, mark42, template46, [
       (EN.Certificate.SharedKeys.v04153, maskMove122), (EN.Certificate.SharedKeys.v04397,
       maskMove390)]⟩,
     ⟨(blockIndex 4), (blockIndex 43), mark4, mark43, template46, [
       (EN.Certificate.SharedKeys.v04158, maskMove124), (EN.Certificate.SharedKeys.v04403,
       maskMove391)]⟩,
     ⟨(blockIndex 4), (blockIndex 44), mark4, mark44, template46, [
       (EN.Certificate.SharedKeys.v04165, maskMove122), (EN.Certificate.SharedKeys.v04409,
       maskMove390)]⟩,
     ⟨(blockIndex 4), (blockIndex 45), mark4, mark45, template46, [
       (EN.Certificate.SharedKeys.v04135, maskMove122), (EN.Certificate.SharedKeys.v04380,
       maskMove390)]⟩,
     ⟨(blockIndex 4), (blockIndex 46), mark4, mark46, template46, [
       (EN.Certificate.SharedKeys.v04171, maskMove122), (EN.Certificate.SharedKeys.v04415,
       maskMove390)]⟩,
     ⟨(blockIndex 4), (blockIndex 47), mark4, mark47, template46, [
       (EN.Certificate.SharedKeys.v04177, maskMove122), (EN.Certificate.SharedKeys.v04422,
       maskMove390)]⟩,
     ⟨(blockIndex 4), (blockIndex 71), mark4, mark71, template47, [
       (EN.Certificate.SharedKeys.v04100, maskMove234), (EN.Certificate.SharedKeys.v04350,
       maskMove489)]⟩,
     ⟨(blockIndex 4), (blockIndex 72), mark4, mark72, template47, [
       (EN.Certificate.SharedKeys.v04081, maskMove234), (EN.Certificate.SharedKeys.v04331,
       maskMove489)]⟩,
     ⟨(blockIndex 4), (blockIndex 74), mark4, mark74, template47, [
       (EN.Certificate.SharedKeys.v04111, maskMove234), (EN.Certificate.SharedKeys.v04355,
       maskMove489)]⟩,
     ⟨(blockIndex 4), (blockIndex 76), mark4, mark76, template48, [
       (EN.Certificate.SharedKeys.v04182, maskMove236), (EN.Certificate.SharedKeys.v04426,
       maskMove492)]⟩,
     ⟨(blockIndex 4), (blockIndex 77), mark4, mark77, template48, [
       (EN.Certificate.SharedKeys.v04163, maskMove236), (EN.Certificate.SharedKeys.v04407,
       maskMove492)]⟩,
     ⟨(blockIndex 4), (blockIndex 79), mark4, mark79, template48, [
       (EN.Certificate.SharedKeys.v04140, maskMove236), (EN.Certificate.SharedKeys.v04384,
       maskMove492)]⟩,
     ⟨(blockIndex 4), (blockIndex 80), mark4, mark80, template48, [
       (EN.Certificate.SharedKeys.v04193, maskMove236), (EN.Certificate.SharedKeys.v04431,
       maskMove492)]⟩,
     ⟨(blockIndex 4), (blockIndex 82), mark4, mark82, template49, [
       (EN.Certificate.SharedKeys.v04321, maskMove244), (EN.Certificate.SharedKeys.v04450,
       maskMove501)]⟩,
     ⟨(blockIndex 4), (blockIndex 83), mark4, mark83, template49, [
       (EN.Certificate.SharedKeys.v04327, maskMove245), (EN.Certificate.SharedKeys.v04455,
       maskMove502)]⟩,
     ⟨(blockIndex 4), (blockIndex 85), mark4, mark85, template49, [
       (EN.Certificate.SharedKeys.v04339, maskMove244), (EN.Certificate.SharedKeys.v04460,
       maskMove501)]⟩,
     ⟨(blockIndex 4), (blockIndex 86), mark4, mark86, template49, [
       (EN.Certificate.SharedKeys.v04346, maskMove244), (EN.Certificate.SharedKeys.v04464,
       maskMove508)]⟩,
     ⟨(blockIndex 4), (blockIndex 88), mark4, mark88, template50, [
       (EN.Certificate.SharedKeys.v04397, maskMove248), (EN.Certificate.SharedKeys.v04476,
       maskMove509)]⟩] (by checked_rfl)

end Representatives0224

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives0256


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 89), mark4, mark89, template50, [
      (EN.Certificate.SharedKeys.v04403, maskMove249), (EN.Certificate.SharedKeys.v04481,
      maskMove510)]⟩,
     ⟨(blockIndex 4), (blockIndex 91), mark4, mark91, template50, [
       (EN.Certificate.SharedKeys.v04380, maskMove248), (EN.Certificate.SharedKeys.v04471,
       maskMove509)]⟩,
     ⟨(blockIndex 4), (blockIndex 92), mark4, mark92, template50, [
       (EN.Certificate.SharedKeys.v04415, maskMove248), (EN.Certificate.SharedKeys.v04486,
       maskMove509)]⟩,
     ⟨(blockIndex 4), (blockIndex 93), mark4, mark93, template50, [
       (EN.Certificate.SharedKeys.v04422, maskMove248), (EN.Certificate.SharedKeys.v04490,
       maskMove516)]⟩,
     ⟨(blockIndex 5), (blockIndex 5), mark5, mark5, template21, [
       (EN.Certificate.SharedKeys.v00134, maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 6), mark5, mark6, template22, [
       (EN.Certificate.SharedKeys.v00734, maskMove16)]⟩,
     ⟨(blockIndex 5), (blockIndex 7), mark5, mark7, template21, [
       (EN.Certificate.SharedKeys.v00158, maskMove5)]⟩,
     ⟨(blockIndex 5), (blockIndex 8), mark5, mark8, template22, [
       (EN.Certificate.SharedKeys.v00746, maskMove17)]⟩,
     ⟨(blockIndex 5), (blockIndex 9), mark5, mark9, template22, [
       (EN.Certificate.SharedKeys.v00746, maskMove18)]⟩,
     ⟨(blockIndex 5), (blockIndex 10), mark5, mark10, template23, [
       (EN.Certificate.SharedKeys.v00155, maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 11), mark5, mark11, template24, [
       (EN.Certificate.SharedKeys.v00784, maskMove19)]⟩,
     ⟨(blockIndex 5), (blockIndex 12), mark5, mark12, template23, [
       (EN.Certificate.SharedKeys.v00128, maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 13), mark5, mark13, template24, [
       (EN.Certificate.SharedKeys.v00821, maskMove19)]⟩,
     ⟨(blockIndex 5), (blockIndex 14), mark5, mark14, template23, [
       (EN.Certificate.SharedKeys.v00152, maskMove5)]⟩,
     ⟨(blockIndex 5), (blockIndex 15), mark5, mark15, template24, [
       (EN.Certificate.SharedKeys.v00837, maskMove19)]⟩,
     ⟨(blockIndex 5), (blockIndex 16), mark5, mark16, template24, [
       (EN.Certificate.SharedKeys.v00858, maskMove19)]⟩,
     ⟨(blockIndex 5), (blockIndex 17), mark5, mark17, template25, [
       (EN.Certificate.SharedKeys.v00923, maskMove21)]⟩,
     ⟨(blockIndex 5), (blockIndex 18), mark5, mark18, template25, [
       (EN.Certificate.SharedKeys.v00955, maskMove23)]⟩,
     ⟨(blockIndex 5), (blockIndex 19), mark5, mark19, template25, [
       (EN.Certificate.SharedKeys.v00967, maskMove23)]⟩,
     ⟨(blockIndex 5), (blockIndex 20), mark5, mark20, template25, [
       (EN.Certificate.SharedKeys.v00922, maskMove23)]⟩,
     ⟨(blockIndex 5), (blockIndex 21), mark5, mark21, template25, [
       (EN.Certificate.SharedKeys.v00983, maskMove23)]⟩,
     ⟨(blockIndex 5), (blockIndex 22), mark5, mark22, template26, [
       (EN.Certificate.SharedKeys.v00153, maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 23), mark5, mark23, template26, [
       (EN.Certificate.SharedKeys.v00127, maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 24), mark5, mark24, template26, [
       (EN.Certificate.SharedKeys.v00151, maskMove5)]⟩,
     ⟨(blockIndex 5), (blockIndex 25), mark5, mark25, template27, [
       (EN.Certificate.SharedKeys.v00156, maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 26), mark5, mark26, template28, [
       (EN.Certificate.SharedKeys.v00782, maskMove25)]⟩,
     ⟨(blockIndex 5), (blockIndex 27), mark5, mark27, template27, [
       (EN.Certificate.SharedKeys.v00131, maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 28), mark5, mark28, template28, [
       (EN.Certificate.SharedKeys.v00761, maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 29), mark5, mark29, template27, [
       (EN.Certificate.SharedKeys.v00154, maskMove5)]⟩,
     ⟨(blockIndex 5), (blockIndex 30), mark5, mark30, template28, [
       (EN.Certificate.SharedKeys.v00781, maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 31), mark5, mark31, template28, [
       (EN.Certificate.SharedKeys.v00798, maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 32), mark5, mark32, template29, [
       (EN.Certificate.SharedKeys.v00921, maskMove27)]⟩] (by checked_rfl)

end Representatives0256

namespace Representatives0288


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 33), mark5, mark33, template29, [
      (EN.Certificate.SharedKeys.v00888, maskMove29)]⟩,
     ⟨(blockIndex 5), (blockIndex 34), mark5, mark34, template29, [
       (EN.Certificate.SharedKeys.v00920, maskMove29)]⟩,
     ⟨(blockIndex 5), (blockIndex 35), mark5, mark35, template29, [
       (EN.Certificate.SharedKeys.v00901, maskMove29)]⟩,
     ⟨(blockIndex 5), (blockIndex 36), mark5, mark36, template29, [
       (EN.Certificate.SharedKeys.v00937, maskMove29)]⟩,
     ⟨(blockIndex 5), (blockIndex 37), mark5, mark37, template30, [
       (EN.Certificate.SharedKeys.v01306, maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 38), mark5, mark38, template30, [
       (EN.Certificate.SharedKeys.v01289, maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 39), mark5, mark39, template30, [
       (EN.Certificate.SharedKeys.v01326, maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 40), mark5, mark40, template30, [
       (EN.Certificate.SharedKeys.v01368, maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 41), mark5, mark41, template30, [
       (EN.Certificate.SharedKeys.v01347, maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 42), mark5, mark42, template31, [
       (EN.Certificate.SharedKeys.v01554, maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 43), mark5, mark43, template31, [
       (EN.Certificate.SharedKeys.v01537, maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 44), mark5, mark44, template31, [
       (EN.Certificate.SharedKeys.v01574, maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 45), mark5, mark45, template31, [
       (EN.Certificate.SharedKeys.v01479, maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 46), mark5, mark46, template31, [
       (EN.Certificate.SharedKeys.v01616, maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 47), mark5, mark47, template31, [
       (EN.Certificate.SharedKeys.v01595, maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 48), mark5, mark48, template51, [
       (EN.Certificate.SharedKeys.v00154, maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 49), mark5, mark49, template52, [
       (EN.Certificate.SharedKeys.v00835, maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 50), mark5, mark50, template51, [
       (EN.Certificate.SharedKeys.v00129, maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 51), mark5, mark51, template52, [
       (EN.Certificate.SharedKeys.v00818, maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 52), mark5, mark52, template51, [
       (EN.Certificate.SharedKeys.v00154, maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 53), mark5, mark53, template52, [
       (EN.Certificate.SharedKeys.v00781, maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 54), mark5, mark54, template52, [
       (EN.Certificate.SharedKeys.v00855, maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 55), mark5, mark55, template53, [
       (EN.Certificate.SharedKeys.v00966, maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 56), mark5, mark56, template53, [
       (EN.Certificate.SharedKeys.v00953, maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 57), mark5, mark57, template53, [
       (EN.Certificate.SharedKeys.v00920, maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 58), mark5, mark58, template53, [
       (EN.Certificate.SharedKeys.v00920, maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 59), mark5, mark59, template53, [
       (EN.Certificate.SharedKeys.v00981, maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 60), mark5, mark60, template54, [
       (EN.Certificate.SharedKeys.v01327, maskMove41)]⟩,
     ⟨(blockIndex 5), (blockIndex 61), mark5, mark61, template54, [
       (EN.Certificate.SharedKeys.v01385, maskMove42)]⟩,
     ⟨(blockIndex 5), (blockIndex 62), mark5, mark62, template54, [
       (EN.Certificate.SharedKeys.v01326, maskMove42)]⟩,
     ⟨(blockIndex 5), (blockIndex 63), mark5, mark63, template54, [
       (EN.Certificate.SharedKeys.v01406, maskMove41)]⟩,
     ⟨(blockIndex 5), (blockIndex 64), mark5, mark64, template54, [
       (EN.Certificate.SharedKeys.v01405, maskMove42)]⟩] (by checked_rfl)

end Representatives0288

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives0320


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 65), mark5, mark65, template55, [
      (EN.Certificate.SharedKeys.v01575, maskMove43)]⟩,
     ⟨(blockIndex 5), (blockIndex 66), mark5, mark66, template55, [
       (EN.Certificate.SharedKeys.v01633, maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 67), mark5, mark67, template55, [
       (EN.Certificate.SharedKeys.v01574, maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 68), mark5, mark68, template55, [
       (EN.Certificate.SharedKeys.v01496, maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 69), mark5, mark69, template55, [
       (EN.Certificate.SharedKeys.v01654, maskMove43)]⟩,
     ⟨(blockIndex 5), (blockIndex 70), mark5, mark70, template55, [
       (EN.Certificate.SharedKeys.v01653, maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 71), mark5, mark71, template32, [
       (EN.Certificate.SharedKeys.v01325, maskMove45)]⟩,
     ⟨(blockIndex 5), (blockIndex 72), mark5, mark72, template32, [
       (EN.Certificate.SharedKeys.v01288, maskMove45)]⟩,
     ⟨(blockIndex 5), (blockIndex 73), mark5, mark73, template32, [
       (EN.Certificate.SharedKeys.v01305, maskMove45)]⟩,
     ⟨(blockIndex 5), (blockIndex 74), mark5, mark74, template32, [
       (EN.Certificate.SharedKeys.v01346, maskMove45)]⟩,
     ⟨(blockIndex 5), (blockIndex 75), mark5, mark75, template32, [
       (EN.Certificate.SharedKeys.v01367, maskMove45)]⟩,
     ⟨(blockIndex 5), (blockIndex 76), mark5, mark76, template33, [
       (EN.Certificate.SharedKeys.v01573, maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 77), mark5, mark77, template33, [
       (EN.Certificate.SharedKeys.v01536, maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 78), mark5, mark78, template33, [
       (EN.Certificate.SharedKeys.v01553, maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 79), mark5, mark79, template33, [
       (EN.Certificate.SharedKeys.v01478, maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 80), mark5, mark80, template33, [
       (EN.Certificate.SharedKeys.v01594, maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 81), mark5, mark81, template33, [
       (EN.Certificate.SharedKeys.v01615, maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 82), mark5, mark82, template34, [
       (EN.Certificate.SharedKeys.v01723, maskMove51)]⟩,
     ⟨(blockIndex 5), (blockIndex 83), mark5, mark83, template34, [
       (EN.Certificate.SharedKeys.v01706, maskMove53)]⟩,
     ⟨(blockIndex 5), (blockIndex 84), mark5, mark84, template34, [
       (EN.Certificate.SharedKeys.v01722, maskMove54)]⟩,
     ⟨(blockIndex 5), (blockIndex 85), mark5, mark85, template34, [
       (EN.Certificate.SharedKeys.v01748, maskMove55)]⟩,
     ⟨(blockIndex 5), (blockIndex 86), mark5, mark86, template34, [
       (EN.Certificate.SharedKeys.v01734, maskMove58)]⟩,
     ⟨(blockIndex 5), (blockIndex 87), mark5, mark87, template34, [
       (EN.Certificate.SharedKeys.v01746, maskMove59)]⟩,
     ⟨(blockIndex 5), (blockIndex 88), mark5, mark88, template35, [
       (EN.Certificate.SharedKeys.v01804, maskMove62)]⟩,
     ⟨(blockIndex 5), (blockIndex 89), mark5, mark89, template35, [
       (EN.Certificate.SharedKeys.v01787, maskMove64)]⟩,
     ⟨(blockIndex 5), (blockIndex 90), mark5, mark90, template35, [
       (EN.Certificate.SharedKeys.v01803, maskMove65)]⟩,
     ⟨(blockIndex 5), (blockIndex 91), mark5, mark91, template35, [
       (EN.Certificate.SharedKeys.v01771, maskMove64)]⟩,
     ⟨(blockIndex 5), (blockIndex 92), mark5, mark92, template35, [
       (EN.Certificate.SharedKeys.v01829, maskMove66)]⟩,
     ⟨(blockIndex 5), (blockIndex 93), mark5, mark93, template35, [
       (EN.Certificate.SharedKeys.v01815, maskMove69)]⟩,
     ⟨(blockIndex 5), (blockIndex 94), mark5, mark94, template35, [
       (EN.Certificate.SharedKeys.v01827, maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 6), mark6, mark6, template36, [
       (EN.Certificate.SharedKeys.v03788, maskMove74), (EN.Certificate.SharedKeys.v03855,
       maskMove355)]⟩,
     ⟨(blockIndex 6), (blockIndex 7), mark6, mark7, template37, [
       (EN.Certificate.SharedKeys.v00746, maskMove17)]⟩] (by checked_rfl)

end Representatives0320

namespace Representatives0352


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 8), mark6, mark8, template36, [
      (EN.Certificate.SharedKeys.v03792, maskMove75), (EN.Certificate.SharedKeys.v03860,
      maskMove357)]⟩,
     ⟨(blockIndex 6), (blockIndex 9), mark6, mark9, template36, [
       (EN.Certificate.SharedKeys.v03792, maskMove76), (EN.Certificate.SharedKeys.v03844,
       maskMove356)]⟩,
     ⟨(blockIndex 6), (blockIndex 10), mark6, mark10, template38, [
       (EN.Certificate.SharedKeys.v00743, maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 11), mark6, mark11, template39, [
       (EN.Certificate.SharedKeys.v03804, maskMove78), (EN.Certificate.SharedKeys.v04083,
       maskMove358)]⟩,
     ⟨(blockIndex 6), (blockIndex 12), mark6, mark12, template38, [
       (EN.Certificate.SharedKeys.v00728, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 13), mark6, mark13, template39, [
       (EN.Certificate.SharedKeys.v03815, maskMove78), (EN.Certificate.SharedKeys.v04101,
       maskMove359)]⟩,
     ⟨(blockIndex 6), (blockIndex 14), mark6, mark14, template38, [
       (EN.Certificate.SharedKeys.v00739, maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 15), mark6, mark15, template39, [
       (EN.Certificate.SharedKeys.v03821, maskMove78), (EN.Certificate.SharedKeys.v04106,
       maskMove359)]⟩,
     ⟨(blockIndex 6), (blockIndex 16), mark6, mark16, template39, [
       (EN.Certificate.SharedKeys.v03827, maskMove78), (EN.Certificate.SharedKeys.v04113,
       maskMove358)]⟩,
     ⟨(blockIndex 6), (blockIndex 17), mark6, mark17, template40, [
       (EN.Certificate.SharedKeys.v03847, maskMove81), (EN.Certificate.SharedKeys.v04165,
       maskMove360)]⟩,
     ⟨(blockIndex 6), (blockIndex 18), mark6, mark18, template40, [
       (EN.Certificate.SharedKeys.v03857, maskMove83), (EN.Certificate.SharedKeys.v04183,
       maskMove361)]⟩,
     ⟨(blockIndex 6), (blockIndex 19), mark6, mark19, template40, [
       (EN.Certificate.SharedKeys.v03862, maskMove83), (EN.Certificate.SharedKeys.v04188,
       maskMove361)]⟩,
     ⟨(blockIndex 6), (blockIndex 20), mark6, mark20, template40, [
       (EN.Certificate.SharedKeys.v03846, maskMove83), (EN.Certificate.SharedKeys.v04141,
       maskMove361)]⟩,
     ⟨(blockIndex 6), (blockIndex 21), mark6, mark21, template40, [
       (EN.Certificate.SharedKeys.v03867, maskMove83), (EN.Certificate.SharedKeys.v04195,
       maskMove360)]⟩,
     ⟨(blockIndex 6), (blockIndex 22), mark6, mark22, template41, [
       (EN.Certificate.SharedKeys.v00741, maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 23), mark6, mark23, template41, [
       (EN.Certificate.SharedKeys.v00727, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 24), mark6, mark24, template41, [
       (EN.Certificate.SharedKeys.v00738, maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 25), mark6, mark25, template42, [
       (EN.Certificate.SharedKeys.v00744, maskMove6)]⟩,
     ⟨(blockIndex 6), (blockIndex 26), mark6, mark26, template43, [
       (EN.Certificate.SharedKeys.v03802, maskMove93), (EN.Certificate.SharedKeys.v04081,
       maskMove371)]⟩,
     ⟨(blockIndex 6), (blockIndex 27), mark6, mark27, template42, [
       (EN.Certificate.SharedKeys.v00731, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 28), mark6, mark28, template43, [
       (EN.Certificate.SharedKeys.v03796, maskMove97), (EN.Certificate.SharedKeys.v04069,
       maskMove373)]⟩,
     ⟨(blockIndex 6), (blockIndex 29), mark6, mark29, template42, [
       (EN.Certificate.SharedKeys.v00742, maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 30), mark6, mark30, template43, [
       (EN.Certificate.SharedKeys.v03801, maskMove96), (EN.Certificate.SharedKeys.v04080,
       maskMove373)]⟩,
     ⟨(blockIndex 6), (blockIndex 31), mark6, mark31, template43, [
       (EN.Certificate.SharedKeys.v03807, maskMove97), (EN.Certificate.SharedKeys.v04087,
       maskMove373)]⟩,
     ⟨(blockIndex 6), (blockIndex 32), mark6, mark32, template44, [
       (EN.Certificate.SharedKeys.v03845, maskMove98), (EN.Certificate.SharedKeys.v04163,
       maskMove375)]⟩,
     ⟨(blockIndex 6), (blockIndex 33), mark6, mark33, template44, [
       (EN.Certificate.SharedKeys.v03835, maskMove103), (EN.Certificate.SharedKeys.v04151,
       maskMove377)]⟩,
     ⟨(blockIndex 6), (blockIndex 34), mark6, mark34, template44, [
       (EN.Certificate.SharedKeys.v03844, maskMove102), (EN.Certificate.SharedKeys.v04162,
       maskMove377)]⟩,
     ⟨(blockIndex 6), (blockIndex 35), mark6, mark35, template44, [
       (EN.Certificate.SharedKeys.v03840, maskMove103), (EN.Certificate.SharedKeys.v04133,
       maskMove377)]⟩,
     ⟨(blockIndex 6), (blockIndex 36), mark6, mark36, template44, [
       (EN.Certificate.SharedKeys.v03850, maskMove103), (EN.Certificate.SharedKeys.v04169,
       maskMove377)]⟩,
     ⟨(blockIndex 6), (blockIndex 37), mark6, mark37, template45, [
       (EN.Certificate.SharedKeys.v04076, maskMove120), (EN.Certificate.SharedKeys.v04327,
       maskMove386)]⟩,
     ⟨(blockIndex 6), (blockIndex 38), mark6, mark38, template45, [
       (EN.Certificate.SharedKeys.v04070, maskMove120), (EN.Certificate.SharedKeys.v04320,
       maskMove388)]⟩,
     ⟨(blockIndex 6), (blockIndex 39), mark6, mark39, template45, [
       (EN.Certificate.SharedKeys.v04082, maskMove120), (EN.Certificate.SharedKeys.v04332,
       maskMove388)]⟩] (by checked_rfl)

end Representatives0352

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives0384


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 40), mark6, mark40, template45, [
      (EN.Certificate.SharedKeys.v04094, maskMove120), (EN.Certificate.SharedKeys.v04345,
      maskMove386)]⟩,
     ⟨(blockIndex 6), (blockIndex 41), mark6, mark41, template45, [
       (EN.Certificate.SharedKeys.v04088, maskMove120), (EN.Certificate.SharedKeys.v04338,
       maskMove388)]⟩,
     ⟨(blockIndex 6), (blockIndex 42), mark6, mark42, template46, [
       (EN.Certificate.SharedKeys.v04158, maskMove124), (EN.Certificate.SharedKeys.v04403,
       maskMove391)]⟩,
     ⟨(blockIndex 6), (blockIndex 43), mark6, mark43, template46, [
       (EN.Certificate.SharedKeys.v04152, maskMove124), (EN.Certificate.SharedKeys.v04396,
       maskMove393)]⟩,
     ⟨(blockIndex 6), (blockIndex 44), mark6, mark44, template46, [
       (EN.Certificate.SharedKeys.v04164, maskMove124), (EN.Certificate.SharedKeys.v04408,
       maskMove393)]⟩,
     ⟨(blockIndex 6), (blockIndex 45), mark6, mark45, template46, [
       (EN.Certificate.SharedKeys.v04134, maskMove124), (EN.Certificate.SharedKeys.v04379,
       maskMove393)]⟩,
     ⟨(blockIndex 6), (blockIndex 46), mark6, mark46, template46, [
       (EN.Certificate.SharedKeys.v04176, maskMove124), (EN.Certificate.SharedKeys.v04421,
       maskMove391)]⟩,
     ⟨(blockIndex 6), (blockIndex 47), mark6, mark47, template46, [
       (EN.Certificate.SharedKeys.v04170, maskMove124), (EN.Certificate.SharedKeys.v04414,
       maskMove393)]⟩,
     ⟨(blockIndex 6), (blockIndex 48), mark6, mark48, template56, [
       (EN.Certificate.SharedKeys.v00742, maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 49), mark6, mark49, template57, [
       (EN.Certificate.SharedKeys.v03819, maskMove164), (EN.Certificate.SharedKeys.v04105,
       maskMove433)]⟩,
     ⟨(blockIndex 6), (blockIndex 50), mark6, mark50, template56, [
       (EN.Certificate.SharedKeys.v00729, maskMove13)]⟩,
     ⟨(blockIndex 6), (blockIndex 51), mark6, mark51, template57, [
       (EN.Certificate.SharedKeys.v03812, maskMove165), (EN.Certificate.SharedKeys.v04099,
       maskMove433)]⟩,
     ⟨(blockIndex 6), (blockIndex 52), mark6, mark52, template56, [
       (EN.Certificate.SharedKeys.v00742, maskMove15)]⟩,
     ⟨(blockIndex 6), (blockIndex 53), mark6, mark53, template57, [
       (EN.Certificate.SharedKeys.v03801, maskMove165), (EN.Certificate.SharedKeys.v04080,
       maskMove433)]⟩,
     ⟨(blockIndex 6), (blockIndex 54), mark6, mark54, template57, [
       (EN.Certificate.SharedKeys.v03824, maskMove165), (EN.Certificate.SharedKeys.v04110,
       maskMove433)]⟩,
     ⟨(blockIndex 6), (blockIndex 55), mark6, mark55, template58, [
       (EN.Certificate.SharedKeys.v03861, maskMove166), (EN.Certificate.SharedKeys.v04187,
       maskMove434)]⟩,
     ⟨(blockIndex 6), (blockIndex 56), mark6, mark56, template58, [
       (EN.Certificate.SharedKeys.v03855, maskMove167), (EN.Certificate.SharedKeys.v04181,
       maskMove434)]⟩,
     ⟨(blockIndex 6), (blockIndex 57), mark6, mark57, template58, [
       (EN.Certificate.SharedKeys.v03844, maskMove167), (EN.Certificate.SharedKeys.v04162,
       maskMove434)]⟩,
     ⟨(blockIndex 6), (blockIndex 58), mark6, mark58, template58, [
       (EN.Certificate.SharedKeys.v03844, maskMove168), (EN.Certificate.SharedKeys.v04139,
       maskMove434)]⟩,
     ⟨(blockIndex 6), (blockIndex 59), mark6, mark59, template58, [
       (EN.Certificate.SharedKeys.v03865, maskMove167), (EN.Certificate.SharedKeys.v04192,
       maskMove434)]⟩,
     ⟨(blockIndex 6), (blockIndex 60), mark6, mark60, template59, [
       (EN.Certificate.SharedKeys.v04083, maskMove179), (EN.Certificate.SharedKeys.v04333,
       maskMove441)]⟩,
     ⟨(blockIndex 6), (blockIndex 61), mark6, mark61, template59, [
       (EN.Certificate.SharedKeys.v04101, maskMove180), (EN.Certificate.SharedKeys.v04351,
       maskMove443)]⟩,
     ⟨(blockIndex 6), (blockIndex 62), mark6, mark62, template59, [
       (EN.Certificate.SharedKeys.v04082, maskMove180), (EN.Certificate.SharedKeys.v04332,
       maskMove442)]⟩,
     ⟨(blockIndex 6), (blockIndex 63), mark6, mark63, template59, [
       (EN.Certificate.SharedKeys.v04113, maskMove179), (EN.Certificate.SharedKeys.v04357,
       maskMove441)]⟩,
     ⟨(blockIndex 6), (blockIndex 64), mark6, mark64, template59, [
       (EN.Certificate.SharedKeys.v04112, maskMove180), (EN.Certificate.SharedKeys.v04356,
       maskMove442)]⟩,
     ⟨(blockIndex 6), (blockIndex 65), mark6, mark65, template60, [
       (EN.Certificate.SharedKeys.v04165, maskMove181), (EN.Certificate.SharedKeys.v04409,
       maskMove444)]⟩,
     ⟨(blockIndex 6), (blockIndex 66), mark6, mark66, template60, [
       (EN.Certificate.SharedKeys.v04183, maskMove182), (EN.Certificate.SharedKeys.v04427,
       maskMove446)]⟩,
     ⟨(blockIndex 6), (blockIndex 67), mark6, mark67, template60, [
       (EN.Certificate.SharedKeys.v04164, maskMove182), (EN.Certificate.SharedKeys.v04408,
       maskMove445)]⟩,
     ⟨(blockIndex 6), (blockIndex 68), mark6, mark68, template60, [
       (EN.Certificate.SharedKeys.v04141, maskMove182), (EN.Certificate.SharedKeys.v04385,
       maskMove446)]⟩,
     ⟨(blockIndex 6), (blockIndex 69), mark6, mark69, template60, [
       (EN.Certificate.SharedKeys.v04195, maskMove181), (EN.Certificate.SharedKeys.v04433,
       maskMove444)]⟩,
     ⟨(blockIndex 6), (blockIndex 70), mark6, mark70, template60, [
       (EN.Certificate.SharedKeys.v04194, maskMove182), (EN.Certificate.SharedKeys.v04432,
       maskMove445)]⟩,
     ⟨(blockIndex 6), (blockIndex 71), mark6, mark71, template47, [
       (EN.Certificate.SharedKeys.v04081, maskMove234), (EN.Certificate.SharedKeys.v04331,
       maskMove489)]⟩] (by checked_rfl)

end Representatives0384

namespace Representatives0416


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 72), mark6, mark72, template47, [
      (EN.Certificate.SharedKeys.v04069, maskMove235), (EN.Certificate.SharedKeys.v04319,
      maskMove489)]⟩,
     ⟨(blockIndex 6), (blockIndex 73), mark6, mark73, template47, [
       (EN.Certificate.SharedKeys.v04075, maskMove235), (EN.Certificate.SharedKeys.v04325,
       maskMove489)]⟩,
     ⟨(blockIndex 6), (blockIndex 74), mark6, mark74, template47, [
       (EN.Certificate.SharedKeys.v04087, maskMove235), (EN.Certificate.SharedKeys.v04337,
       maskMove489)]⟩,
     ⟨(blockIndex 6), (blockIndex 75), mark6, mark75, template47, [
       (EN.Certificate.SharedKeys.v04093, maskMove235), (EN.Certificate.SharedKeys.v04343,
       maskMove489)]⟩,
     ⟨(blockIndex 6), (blockIndex 76), mark6, mark76, template48, [
       (EN.Certificate.SharedKeys.v04163, maskMove236), (EN.Certificate.SharedKeys.v04407,
       maskMove492)]⟩,
     ⟨(blockIndex 6), (blockIndex 77), mark6, mark77, template48, [
       (EN.Certificate.SharedKeys.v04151, maskMove237), (EN.Certificate.SharedKeys.v04395,
       maskMove492)]⟩,
     ⟨(blockIndex 6), (blockIndex 78), mark6, mark78, template48, [
       (EN.Certificate.SharedKeys.v04157, maskMove237), (EN.Certificate.SharedKeys.v04401,
       maskMove492)]⟩,
     ⟨(blockIndex 6), (blockIndex 79), mark6, mark79, template48, [
       (EN.Certificate.SharedKeys.v04133, maskMove237), (EN.Certificate.SharedKeys.v04378,
       maskMove492)]⟩,
     ⟨(blockIndex 6), (blockIndex 80), mark6, mark80, template48, [
       (EN.Certificate.SharedKeys.v04169, maskMove237), (EN.Certificate.SharedKeys.v04413,
       maskMove492)]⟩,
     ⟨(blockIndex 6), (blockIndex 81), mark6, mark81, template48, [
       (EN.Certificate.SharedKeys.v04175, maskMove237), (EN.Certificate.SharedKeys.v04419,
       maskMove492)]⟩,
     ⟨(blockIndex 6), (blockIndex 82), mark6, mark82, template49, [
       (EN.Certificate.SharedKeys.v04327, maskMove245), (EN.Certificate.SharedKeys.v04455,
       maskMove502)]⟩,
     ⟨(blockIndex 6), (blockIndex 83), mark6, mark83, template49, [
       (EN.Certificate.SharedKeys.v04320, maskMove246), (EN.Certificate.SharedKeys.v04449,
       maskMove505)]⟩,
     ⟨(blockIndex 6), (blockIndex 84), mark6, mark84, template49, [
       (EN.Certificate.SharedKeys.v04326, maskMove247), (EN.Certificate.SharedKeys.v04454,
       maskMove506)]⟩,
     ⟨(blockIndex 6), (blockIndex 85), mark6, mark85, template49, [
       (EN.Certificate.SharedKeys.v04345, maskMove245), (EN.Certificate.SharedKeys.v04464,
       maskMove502)]⟩,
     ⟨(blockIndex 6), (blockIndex 86), mark6, mark86, template49, [
       (EN.Certificate.SharedKeys.v04338, maskMove246), (EN.Certificate.SharedKeys.v04459,
       maskMove505)]⟩,
     ⟨(blockIndex 6), (blockIndex 87), mark6, mark87, template49, [
       (EN.Certificate.SharedKeys.v04344, maskMove246), (EN.Certificate.SharedKeys.v04463,
       maskMove504)]⟩,
     ⟨(blockIndex 6), (blockIndex 88), mark6, mark88, template50, [
       (EN.Certificate.SharedKeys.v04403, maskMove249), (EN.Certificate.SharedKeys.v04481,
       maskMove510)]⟩,
     ⟨(blockIndex 6), (blockIndex 89), mark6, mark89, template50, [
       (EN.Certificate.SharedKeys.v04396, maskMove250), (EN.Certificate.SharedKeys.v04475,
       maskMove513)]⟩,
     ⟨(blockIndex 6), (blockIndex 90), mark6, mark90, template50, [
       (EN.Certificate.SharedKeys.v04402, maskMove251), (EN.Certificate.SharedKeys.v04480,
       maskMove514)]⟩,
     ⟨(blockIndex 6), (blockIndex 91), mark6, mark91, template50, [
       (EN.Certificate.SharedKeys.v04379, maskMove250), (EN.Certificate.SharedKeys.v04470,
       maskMove513)]⟩,
     ⟨(blockIndex 6), (blockIndex 92), mark6, mark92, template50, [
       (EN.Certificate.SharedKeys.v04421, maskMove249), (EN.Certificate.SharedKeys.v04490,
       maskMove510)]⟩,
     ⟨(blockIndex 6), (blockIndex 93), mark6, mark93, template50, [
       (EN.Certificate.SharedKeys.v04414, maskMove250), (EN.Certificate.SharedKeys.v04485,
       maskMove513)]⟩,
     ⟨(blockIndex 6), (blockIndex 94), mark6, mark94, template50, [
       (EN.Certificate.SharedKeys.v04420, maskMove250), (EN.Certificate.SharedKeys.v04489,
       maskMove512)]⟩,
     ⟨(blockIndex 9), (blockIndex 9), mark9, mark9, template36, [
       (EN.Certificate.SharedKeys.v03792, maskMove77), (EN.Certificate.SharedKeys.v03840,
       maskMove357)]⟩,
     ⟨(blockIndex 9), (blockIndex 10), mark9, mark10, template38, [
       (EN.Certificate.SharedKeys.v00743, maskMove10)]⟩,
     ⟨(blockIndex 9), (blockIndex 11), mark9, mark11, template39, [
       (EN.Certificate.SharedKeys.v03804, maskMove80), (EN.Certificate.SharedKeys.v04076,
       maskMove359)]⟩,
     ⟨(blockIndex 9), (blockIndex 12), mark9, mark12, template38, [
       (EN.Certificate.SharedKeys.v00739, maskMove18)]⟩,
     ⟨(blockIndex 9), (blockIndex 13), mark9, mark13, template39, [
       (EN.Certificate.SharedKeys.v03821, maskMove79), (EN.Certificate.SharedKeys.v04082,
       maskMove359)]⟩,
     ⟨(blockIndex 9), (blockIndex 16), mark9, mark16, template39, [
       (EN.Certificate.SharedKeys.v03827, maskMove80), (EN.Certificate.SharedKeys.v04094,
       maskMove359)]⟩,
     ⟨(blockIndex 9), (blockIndex 17), mark9, mark17, template40, [
       (EN.Certificate.SharedKeys.v03847, maskMove82), (EN.Certificate.SharedKeys.v04158,
       maskMove361)]⟩,
     ⟨(blockIndex 9), (blockIndex 18), mark9, mark18, template40, [
       (EN.Certificate.SharedKeys.v03862, maskMove84), (EN.Certificate.SharedKeys.v04164,
       maskMove361)]⟩,
     ⟨(blockIndex 9), (blockIndex 20), mark9, mark20, template40, [
       (EN.Certificate.SharedKeys.v03846, maskMove85), (EN.Certificate.SharedKeys.v04134,
       maskMove361)]⟩] (by checked_rfl)

end Representatives0416

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives0448


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 21), mark9, mark21, template40, [
      (EN.Certificate.SharedKeys.v03867, maskMove85), (EN.Certificate.SharedKeys.v04176,
      maskMove361)]⟩,
     ⟨(blockIndex 9), (blockIndex 22), mark9, mark22, template41, [
       (EN.Certificate.SharedKeys.v00741, maskMove10)]⟩,
     ⟨(blockIndex 9), (blockIndex 23), mark9, mark23, template41, [
       (EN.Certificate.SharedKeys.v00738, maskMove18)]⟩,
     ⟨(blockIndex 9), (blockIndex 25), mark9, mark25, template42, [
       (EN.Certificate.SharedKeys.v00742, maskMove12)]⟩,
     ⟨(blockIndex 9), (blockIndex 26), mark9, mark26, template43, [
       (EN.Certificate.SharedKeys.v03819, maskMove95), (EN.Certificate.SharedKeys.v04081,
       maskMove372)]⟩,
     ⟨(blockIndex 9), (blockIndex 27), mark9, mark27, template42, [
       (EN.Certificate.SharedKeys.v00742, maskMove18)]⟩,
     ⟨(blockIndex 9), (blockIndex 28), mark9, mark28, template43, [
       (EN.Certificate.SharedKeys.v03801, maskMove97), (EN.Certificate.SharedKeys.v04075,
       maskMove373)]⟩,
     ⟨(blockIndex 9), (blockIndex 29), mark9, mark29, template42, [
       (EN.Certificate.SharedKeys.v00740, maskMove14)]⟩,
     ⟨(blockIndex 9), (blockIndex 30), mark9, mark30, template43, [
       (EN.Certificate.SharedKeys.v03818, maskMove97), (EN.Certificate.SharedKeys.v04080,
       maskMove374)]⟩,
     ⟨(blockIndex 9), (blockIndex 31), mark9, mark31, template43, [
       (EN.Certificate.SharedKeys.v03824, maskMove97), (EN.Certificate.SharedKeys.v04093,
       maskMove374)]⟩,
     ⟨(blockIndex 9), (blockIndex 32), mark9, mark32, template44, [
       (EN.Certificate.SharedKeys.v03861, maskMove101), (EN.Certificate.SharedKeys.v04163,
       maskMove376)]⟩,
     ⟨(blockIndex 9), (blockIndex 33), mark9, mark33, template44, [
       (EN.Certificate.SharedKeys.v03844, maskMove103), (EN.Certificate.SharedKeys.v04157,
       maskMove377)]⟩,
     ⟨(blockIndex 9), (blockIndex 34), mark9, mark34, template44, [
       (EN.Certificate.SharedKeys.v03860, maskMove103), (EN.Certificate.SharedKeys.v04162,
       maskMove378)]⟩,
     ⟨(blockIndex 9), (blockIndex 35), mark9, mark35, template44, [
       (EN.Certificate.SharedKeys.v03844, maskMove104), (EN.Certificate.SharedKeys.v04133,
       maskMove378)]⟩,
     ⟨(blockIndex 9), (blockIndex 36), mark9, mark36, template44, [
       (EN.Certificate.SharedKeys.v03865, maskMove103), (EN.Certificate.SharedKeys.v04175,
       maskMove378)]⟩,
     ⟨(blockIndex 9), (blockIndex 37), mark9, mark37, template45, [
       (EN.Certificate.SharedKeys.v04083, maskMove119), (EN.Certificate.SharedKeys.v04327,
       maskMove387)]⟩,
     ⟨(blockIndex 9), (blockIndex 38), mark9, mark38, template45, [
       (EN.Certificate.SharedKeys.v04082, maskMove121), (EN.Certificate.SharedKeys.v04326,
       maskMove389)]⟩,
     ⟨(blockIndex 9), (blockIndex 39), mark9, mark39, template45, [
       (EN.Certificate.SharedKeys.v04106, maskMove120), (EN.Certificate.SharedKeys.v04332,
       maskMove389)]⟩,
     ⟨(blockIndex 9), (blockIndex 40), mark9, mark40, template45, [
       (EN.Certificate.SharedKeys.v04113, maskMove119), (EN.Certificate.SharedKeys.v04345,
       maskMove387)]⟩,
     ⟨(blockIndex 9), (blockIndex 41), mark9, mark41, template45, [
       (EN.Certificate.SharedKeys.v04112, maskMove121), (EN.Certificate.SharedKeys.v04344,
       maskMove389)]⟩,
     ⟨(blockIndex 9), (blockIndex 42), mark9, mark42, template46, [
       (EN.Certificate.SharedKeys.v04165, maskMove123), (EN.Certificate.SharedKeys.v04403,
       maskMove392)]⟩,
     ⟨(blockIndex 9), (blockIndex 43), mark9, mark43, template46, [
       (EN.Certificate.SharedKeys.v04164, maskMove125), (EN.Certificate.SharedKeys.v04402,
       maskMove394)]⟩,
     ⟨(blockIndex 9), (blockIndex 44), mark9, mark44, template46, [
       (EN.Certificate.SharedKeys.v04188, maskMove124), (EN.Certificate.SharedKeys.v04408,
       maskMove394)]⟩,
     ⟨(blockIndex 9), (blockIndex 45), mark9, mark45, template46, [
       (EN.Certificate.SharedKeys.v04141, maskMove125), (EN.Certificate.SharedKeys.v04379,
       maskMove394)]⟩,
     ⟨(blockIndex 9), (blockIndex 46), mark9, mark46, template46, [
       (EN.Certificate.SharedKeys.v04195, maskMove123), (EN.Certificate.SharedKeys.v04421,
       maskMove392)]⟩,
     ⟨(blockIndex 9), (blockIndex 47), mark9, mark47, template46, [
       (EN.Certificate.SharedKeys.v04194, maskMove125), (EN.Certificate.SharedKeys.v04420,
       maskMove394)]⟩,
     ⟨(blockIndex 9), (blockIndex 71), mark9, mark71, template47, [
       (EN.Certificate.SharedKeys.v04105, maskMove235), (EN.Certificate.SharedKeys.v04331,
       maskMove491)]⟩,
     ⟨(blockIndex 9), (blockIndex 72), mark9, mark72, template47, [
       (EN.Certificate.SharedKeys.v04080, maskMove235), (EN.Certificate.SharedKeys.v04325,
       maskMove490)]⟩,
     ⟨(blockIndex 9), (blockIndex 74), mark9, mark74, template47, [
       (EN.Certificate.SharedKeys.v04110, maskMove235), (EN.Certificate.SharedKeys.v04343,
       maskMove491)]⟩,
     ⟨(blockIndex 9), (blockIndex 76), mark9, mark76, template48, [
       (EN.Certificate.SharedKeys.v04187, maskMove237), (EN.Certificate.SharedKeys.v04407,
       maskMove494)]⟩,
     ⟨(blockIndex 9), (blockIndex 77), mark9, mark77, template48, [
       (EN.Certificate.SharedKeys.v04162, maskMove237), (EN.Certificate.SharedKeys.v04401,
       maskMove493)]⟩,
     ⟨(blockIndex 9), (blockIndex 79), mark9, mark79, template48, [
       (EN.Certificate.SharedKeys.v04139, maskMove237), (EN.Certificate.SharedKeys.v04378,
       maskMove494)]⟩] (by checked_rfl)

end Representatives0448

namespace Representatives0480


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 80), mark9, mark80, template48, [
      (EN.Certificate.SharedKeys.v04192, maskMove237), (EN.Certificate.SharedKeys.v04419,
      maskMove494)]⟩,
     ⟨(blockIndex 9), (blockIndex 82), mark9, mark82, template49, [
       (EN.Certificate.SharedKeys.v04333, maskMove244), (EN.Certificate.SharedKeys.v04455,
       maskMove503)]⟩,
     ⟨(blockIndex 9), (blockIndex 83), mark9, mark83, template49, [
       (EN.Certificate.SharedKeys.v04332, maskMove246), (EN.Certificate.SharedKeys.v04454,
       maskMove507)]⟩,
     ⟨(blockIndex 9), (blockIndex 85), mark9, mark85, template49, [
       (EN.Certificate.SharedKeys.v04357, maskMove244), (EN.Certificate.SharedKeys.v04464,
       maskMove503)]⟩,
     ⟨(blockIndex 9), (blockIndex 86), mark9, mark86, template49, [
       (EN.Certificate.SharedKeys.v04356, maskMove246), (EN.Certificate.SharedKeys.v04463,
       maskMove507)]⟩,
     ⟨(blockIndex 9), (blockIndex 88), mark9, mark88, template50, [
       (EN.Certificate.SharedKeys.v04409, maskMove248), (EN.Certificate.SharedKeys.v04481,
       maskMove511)]⟩,
     ⟨(blockIndex 9), (blockIndex 89), mark9, mark89, template50, [
       (EN.Certificate.SharedKeys.v04408, maskMove250), (EN.Certificate.SharedKeys.v04480,
       maskMove515)]⟩,
     ⟨(blockIndex 9), (blockIndex 91), mark9, mark91, template50, [
       (EN.Certificate.SharedKeys.v04385, maskMove251), (EN.Certificate.SharedKeys.v04470,
       maskMove515)]⟩,
     ⟨(blockIndex 9), (blockIndex 92), mark9, mark92, template50, [
       (EN.Certificate.SharedKeys.v04433, maskMove248), (EN.Certificate.SharedKeys.v04490,
       maskMove511)]⟩,
     ⟨(blockIndex 9), (blockIndex 93), mark9, mark93, template50, [
       (EN.Certificate.SharedKeys.v04432, maskMove250), (EN.Certificate.SharedKeys.v04489,
       maskMove515)]⟩,
     ⟨(blockIndex 10), (blockIndex 10), mark10, mark10, template61, [
       (EN.Certificate.SharedKeys.v00125, maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 11), mark10, mark11, template62, [
       (EN.Certificate.SharedKeys.v00759, maskMove19)]⟩,
     ⟨(blockIndex 10), (blockIndex 12), mark10, mark12, template61, [
       (EN.Certificate.SharedKeys.v00146, maskMove2)]⟩,
     ⟨(blockIndex 10), (blockIndex 13), mark10, mark13, template62, [
       (EN.Certificate.SharedKeys.v00779, maskMove19)]⟩,
     ⟨(blockIndex 10), (blockIndex 16), mark10, mark16, template62, [
       (EN.Certificate.SharedKeys.v00796, maskMove19)]⟩,
     ⟨(blockIndex 10), (blockIndex 17), mark10, mark17, template63, [
       (EN.Certificate.SharedKeys.v00886, maskMove21)]⟩,
     ⟨(blockIndex 10), (blockIndex 18), mark10, mark18, template63, [
       (EN.Certificate.SharedKeys.v00918, maskMove21)]⟩,
     ⟨(blockIndex 10), (blockIndex 20), mark10, mark20, template63, [
       (EN.Certificate.SharedKeys.v00898, maskMove23)]⟩,
     ⟨(blockIndex 10), (blockIndex 21), mark10, mark21, template63, [
       (EN.Certificate.SharedKeys.v00935, maskMove21)]⟩,
     ⟨(blockIndex 10), (blockIndex 22), mark10, mark22, template64, [
       (EN.Certificate.SharedKeys.v00123, maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 23), mark10, mark23, template64, [
       (EN.Certificate.SharedKeys.v00144, maskMove2)]⟩,
     ⟨(blockIndex 10), (blockIndex 25), mark10, mark25, template65, [
       (EN.Certificate.SharedKeys.v00124, maskMove1)]⟩,
     ⟨(blockIndex 10), (blockIndex 26), mark10, mark26, template66, [
       (EN.Certificate.SharedKeys.v00807, maskMove25)]⟩,
     ⟨(blockIndex 10), (blockIndex 27), mark10, mark27, template65, [
       (EN.Certificate.SharedKeys.v00149, maskMove2)]⟩,
     ⟨(blockIndex 10), (blockIndex 28), mark10, mark28, template66, [
       (EN.Certificate.SharedKeys.v00770, maskMove25)]⟩,
     ⟨(blockIndex 10), (blockIndex 29), mark10, mark29, template65, [
       (EN.Certificate.SharedKeys.v00145, maskMove3)]⟩,
     ⟨(blockIndex 10), (blockIndex 30), mark10, mark30, template66, [
       (EN.Certificate.SharedKeys.v00825, maskMove26)]⟩,
     ⟨(blockIndex 10), (blockIndex 31), mark10, mark31, template66, [
       (EN.Certificate.SharedKeys.v00844, maskMove25)]⟩,
     ⟨(blockIndex 10), (blockIndex 32), mark10, mark32, template67, [
       (EN.Certificate.SharedKeys.v00946, maskMove27)]⟩,
     ⟨(blockIndex 10), (blockIndex 33), mark10, mark33, template67, [
       (EN.Certificate.SharedKeys.v00909, maskMove27)]⟩,
     ⟨(blockIndex 10), (blockIndex 34), mark10, mark34, template67, [
       (EN.Certificate.SharedKeys.v00959, maskMove29)]⟩,
     ⟨(blockIndex 10), (blockIndex 35), mark10, mark35, template67, [
       (EN.Certificate.SharedKeys.v00909, maskMove28)]⟩] (by checked_rfl)

end Representatives0480

end EN.Certificate.ReplayFlagActions.Block312
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives0512


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 36), mark10, mark36, template67, [
      (EN.Certificate.SharedKeys.v00974, maskMove27)]⟩,
     ⟨(blockIndex 10), (blockIndex 37), mark10, mark37, template68, [
       (EN.Certificate.SharedKeys.v01281, maskMove31)]⟩,
     ⟨(blockIndex 10), (blockIndex 38), mark10, mark38, template68, [
       (EN.Certificate.SharedKeys.v01298, maskMove32)]⟩,
     ⟨(blockIndex 10), (blockIndex 39), mark10, mark39, template68, [
       (EN.Certificate.SharedKeys.v01318, maskMove31)]⟩,
     ⟨(blockIndex 10), (blockIndex 40), mark10, mark40, template68, [
       (EN.Certificate.SharedKeys.v01339, maskMove31)]⟩,
     ⟨(blockIndex 10), (blockIndex 41), mark10, mark41, template68, [
       (EN.Certificate.SharedKeys.v01360, maskMove31)]⟩,
     ⟨(blockIndex 10), (blockIndex 42), mark10, mark42, template69, [
       (EN.Certificate.SharedKeys.v01529, maskMove33)]⟩,
     ⟨(blockIndex 10), (blockIndex 43), mark10, mark43, template69, [
       (EN.Certificate.SharedKeys.v01546, maskMove34)]⟩,
     ⟨(blockIndex 10), (blockIndex 44), mark10, mark44, template69, [
       (EN.Certificate.SharedKeys.v01566, maskMove33)]⟩,
     ⟨(blockIndex 10), (blockIndex 45), mark10, mark45, template69, [
       (EN.Certificate.SharedKeys.v01471, maskMove33)]⟩,
     ⟨(blockIndex 10), (blockIndex 46), mark10, mark46, template69, [
       (EN.Certificate.SharedKeys.v01587, maskMove33)]⟩,
     ⟨(blockIndex 10), (blockIndex 47), mark10, mark47, template69, [
       (EN.Certificate.SharedKeys.v01608, maskMove33)]⟩,
     ⟨(blockIndex 10), (blockIndex 71), mark10, mark71, template70, [
       (EN.Certificate.SharedKeys.v01374, maskMove45)]⟩,
     ⟨(blockIndex 10), (blockIndex 72), mark10, mark72, template70, [
       (EN.Certificate.SharedKeys.v01311, maskMove45)]⟩,
     ⟨(blockIndex 10), (blockIndex 74), mark10, mark74, template70, [
       (EN.Certificate.SharedKeys.v01390, maskMove45)]⟩,
     ⟨(blockIndex 10), (blockIndex 76), mark10, mark76, template71, [
       (EN.Certificate.SharedKeys.v01622, maskMove47)]⟩,
     ⟨(blockIndex 10), (blockIndex 77), mark10, mark77, template71, [
       (EN.Certificate.SharedKeys.v01559, maskMove47)]⟩,
     ⟨(blockIndex 10), (blockIndex 79), mark10, mark79, template71, [
       (EN.Certificate.SharedKeys.v01485, maskMove47)]⟩,
     ⟨(blockIndex 10), (blockIndex 80), mark10, mark80, template71, [
       (EN.Certificate.SharedKeys.v01638, maskMove47)]⟩,
     ⟨(blockIndex 10), (blockIndex 82), mark10, mark82, template72, [
       (EN.Certificate.SharedKeys.v01700, maskMove49)]⟩,
     ⟨(blockIndex 10), (blockIndex 83), mark10, mark83, template72, [
       (EN.Certificate.SharedKeys.v01715, maskMove51)]⟩,
     ⟨(blockIndex 10), (blockIndex 85), mark10, mark85, template72, [
       (EN.Certificate.SharedKeys.v01732, maskMove49)]⟩,
     ⟨(blockIndex 10), (blockIndex 86), mark10, mark86, template72, [
       (EN.Certificate.SharedKeys.v01743, maskMove56)]⟩,
     ⟨(blockIndex 10), (blockIndex 88), mark10, mark88, template73, [
       (EN.Certificate.SharedKeys.v01781, maskMove60)]⟩,
     ⟨(blockIndex 10), (blockIndex 89), mark10, mark89, template73, [
       (EN.Certificate.SharedKeys.v01796, maskMove62)]⟩,
     ⟨(blockIndex 10), (blockIndex 91), mark10, mark91, template73, [
       (EN.Certificate.SharedKeys.v01765, maskMove60)]⟩,
     ⟨(blockIndex 10), (blockIndex 92), mark10, mark92, template73, [
       (EN.Certificate.SharedKeys.v01813, maskMove60)]⟩,
     ⟨(blockIndex 10), (blockIndex 93), mark10, mark93, template73, [
       (EN.Certificate.SharedKeys.v01824, maskMove67)]⟩,
     ⟨(blockIndex 11), (blockIndex 11), mark11, mark11, template74, [
       (EN.Certificate.SharedKeys.v03875, maskMove86), (EN.Certificate.SharedKeys.v04495,
       maskMove362)]⟩,
     ⟨(blockIndex 11), (blockIndex 12), mark11, mark12, template75, [
       (EN.Certificate.SharedKeys.v00779, maskMove19)]⟩,
     ⟨(blockIndex 11), (blockIndex 13), mark11, mark13, template74, [
       (EN.Certificate.SharedKeys.v03880, maskMove86), (EN.Certificate.SharedKeys.v04501,
       maskMove362)]⟩,
     ⟨(blockIndex 11), (blockIndex 16), mark11, mark16, template74, [
       (EN.Certificate.SharedKeys.v03881, maskMove89), (EN.Certificate.SharedKeys.v04507,
       maskMove363)]⟩] (by checked_rfl)

end Representatives0512

namespace Representatives0544


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 17), mark11, mark17, template76, [
      (EN.Certificate.SharedKeys.v03971, maskMove90), (EN.Certificate.SharedKeys.v04564,
      maskMove364)]⟩,
     ⟨(blockIndex 11), (blockIndex 18), mark11, mark18, template76, [
       (EN.Certificate.SharedKeys.v03984, maskMove90), (EN.Certificate.SharedKeys.v04576,
       maskMove364)]⟩,
     ⟨(blockIndex 11), (blockIndex 20), mark11, mark20, template76, [
       (EN.Certificate.SharedKeys.v03977, maskMove90), (EN.Certificate.SharedKeys.v04569,
       maskMove365)]⟩,
     ⟨(blockIndex 11), (blockIndex 21), mark11, mark21, template76, [
       (EN.Certificate.SharedKeys.v03990, maskMove90), (EN.Certificate.SharedKeys.v04582,
       maskMove364)]⟩,
     ⟨(blockIndex 11), (blockIndex 22), mark11, mark22, template77, [
       (EN.Certificate.SharedKeys.v00756, maskMove19)]⟩,
     ⟨(blockIndex 11), (blockIndex 23), mark11, mark23, template77, [
       (EN.Certificate.SharedKeys.v00775, maskMove19)]⟩,
     ⟨(blockIndex 11), (blockIndex 25), mark11, mark25, template78, [
       (EN.Certificate.SharedKeys.v00757, maskMove20)]⟩,
     ⟨(blockIndex 11), (blockIndex 26), mark11, mark26, template79, [
       (EN.Certificate.SharedKeys.v04699, maskMove105), (EN.Certificate.SharedKeys.v05412,
       maskMove379)]⟩,
     ⟨(blockIndex 11), (blockIndex 27), mark11, mark27, template78, [
       (EN.Certificate.SharedKeys.v00777, maskMove19)]⟩,
     ⟨(blockIndex 11), (blockIndex 28), mark11, mark28, template79, [
       (EN.Certificate.SharedKeys.v04704, maskMove106), (EN.Certificate.SharedKeys.v05418,
       maskMove380)]⟩,
     ⟨(blockIndex 11), (blockIndex 29), mark11, mark29, template78, [
       (EN.Certificate.SharedKeys.v00776, maskMove20)]⟩,
     ⟨(blockIndex 11), (blockIndex 30), mark11, mark30, template79, [
       (EN.Certificate.SharedKeys.v04711, maskMove105), (EN.Certificate.SharedKeys.v05424,
       maskMove379)]⟩,
     ⟨(blockIndex 11), (blockIndex 31), mark11, mark31, template79, [
       (EN.Certificate.SharedKeys.v04725, maskMove105), (EN.Certificate.SharedKeys.v05438,
       maskMove379)]⟩,
     ⟨(blockIndex 11), (blockIndex 32), mark11, mark32, template80, [
       (EN.Certificate.SharedKeys.v04755, maskMove109), (EN.Certificate.SharedKeys.v05542,
       maskMove382)]⟩,
     ⟨(blockIndex 11), (blockIndex 33), mark11, mark33, template80, [
       (EN.Certificate.SharedKeys.v04762, maskMove109), (EN.Certificate.SharedKeys.v05549,
       maskMove382)]⟩,
     ⟨(blockIndex 11), (blockIndex 34), mark11, mark34, template80, [
       (EN.Certificate.SharedKeys.v04768, maskMove109), (EN.Certificate.SharedKeys.v05556,
       maskMove382)]⟩,
     ⟨(blockIndex 11), (blockIndex 35), mark11, mark35, template80, [
       (EN.Certificate.SharedKeys.v04762, maskMove110), (EN.Certificate.SharedKeys.v05500,
       maskMove382)]⟩,
     ⟨(blockIndex 11), (blockIndex 36), mark11, mark36, template80, [
       (EN.Certificate.SharedKeys.v04780, maskMove109), (EN.Certificate.SharedKeys.v05570,
       maskMove382)]⟩,
     ⟨(blockIndex 11), (blockIndex 37), mark11, mark37, template81, [
       (EN.Certificate.SharedKeys.v04993, maskMove126), (EN.Certificate.SharedKeys.v06211,
       maskMove395)]⟩,
     ⟨(blockIndex 11), (blockIndex 38), mark11, mark38, template81, [
       (EN.Certificate.SharedKeys.v04999, maskMove126), (EN.Certificate.SharedKeys.v06218,
       maskMove395)]⟩,
     ⟨(blockIndex 11), (blockIndex 39), mark11, mark39, template81, [
       (EN.Certificate.SharedKeys.v05006, maskMove126), (EN.Certificate.SharedKeys.v06225,
       maskMove395)]⟩,
     ⟨(blockIndex 11), (blockIndex 40), mark11, mark40, template81, [
       (EN.Certificate.SharedKeys.v05000, maskMove127), (EN.Certificate.SharedKeys.v06232,
       maskMove395)]⟩,
     ⟨(blockIndex 11), (blockIndex 41), mark11, mark41, template81, [
       (EN.Certificate.SharedKeys.v05011, maskMove126), (EN.Certificate.SharedKeys.v06246,
       maskMove395)]⟩,
     ⟨(blockIndex 11), (blockIndex 42), mark11, mark42, template82, [
       (EN.Certificate.SharedKeys.v05218, maskMove129), (EN.Certificate.SharedKeys.v06463,
       maskMove398)]⟩,
     ⟨(blockIndex 11), (blockIndex 43), mark11, mark43, template82, [
       (EN.Certificate.SharedKeys.v05232, maskMove129), (EN.Certificate.SharedKeys.v06470,
       maskMove398)]⟩,
     ⟨(blockIndex 11), (blockIndex 44), mark11, mark44, template82, [
       (EN.Certificate.SharedKeys.v05239, maskMove129), (EN.Certificate.SharedKeys.v06477,
       maskMove398)]⟩,
     ⟨(blockIndex 11), (blockIndex 45), mark11, mark45, template82, [
       (EN.Certificate.SharedKeys.v05225, maskMove129), (EN.Certificate.SharedKeys.v06414,
       maskMove398)]⟩,
     ⟨(blockIndex 11), (blockIndex 46), mark11, mark46, template82, [
       (EN.Certificate.SharedKeys.v05246, maskMove129), (EN.Certificate.SharedKeys.v06484,
       maskMove398)]⟩,
     ⟨(blockIndex 11), (blockIndex 47), mark11, mark47, template82, [
       (EN.Certificate.SharedKeys.v05260, maskMove129), (EN.Certificate.SharedKeys.v06498,
       maskMove398)]⟩,
     ⟨(blockIndex 11), (blockIndex 71), mark11, mark71, template83, [
       (EN.Certificate.SharedKeys.v07014, maskMove238), (EN.Certificate.SharedKeys.v07566,
       maskMove495)]⟩,
     ⟨(blockIndex 11), (blockIndex 72), mark11, mark72, template83, [
       (EN.Certificate.SharedKeys.v07021, maskMove238), (EN.Certificate.SharedKeys.v07573,
       maskMove495)]⟩,
     ⟨(blockIndex 11), (blockIndex 74), mark11, mark74, template83, [
       (EN.Certificate.SharedKeys.v07028, maskMove238), (EN.Certificate.SharedKeys.v07584,
       maskMove495)]⟩] (by checked_rfl)

end Representatives0544

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives0576


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 76), mark11, mark76, template84, [
      (EN.Certificate.SharedKeys.v07132, maskMove241), (EN.Certificate.SharedKeys.v07650,
      maskMove498)]⟩,
     ⟨(blockIndex 11), (blockIndex 77), mark11, mark77, template84, [
       (EN.Certificate.SharedKeys.v07139, maskMove241), (EN.Certificate.SharedKeys.v07657,
       maskMove498)]⟩,
     ⟨(blockIndex 11), (blockIndex 79), mark11, mark79, template84, [
       (EN.Certificate.SharedKeys.v07106, maskMove241), (EN.Certificate.SharedKeys.v07633,
       maskMove498)]⟩,
     ⟨(blockIndex 11), (blockIndex 80), mark11, mark80, template84, [
       (EN.Certificate.SharedKeys.v07146, maskMove241), (EN.Certificate.SharedKeys.v07668,
       maskMove498)]⟩,
     ⟨(blockIndex 11), (blockIndex 82), mark11, mark82, template85, [
       (EN.Certificate.SharedKeys.v07410, maskMove252), (EN.Certificate.SharedKeys.v07825,
       maskMove517)]⟩,
     ⟨(blockIndex 11), (blockIndex 83), mark11, mark83, template85, [
       (EN.Certificate.SharedKeys.v07417, maskMove252), (EN.Certificate.SharedKeys.v07832,
       maskMove517)]⟩,
     ⟨(blockIndex 11), (blockIndex 85), mark11, mark85, template85, [
       (EN.Certificate.SharedKeys.v07423, maskMove252), (EN.Certificate.SharedKeys.v07733,
       maskMove517)]⟩,
     ⟨(blockIndex 11), (blockIndex 86), mark11, mark86, template85, [
       (EN.Certificate.SharedKeys.v07429, maskMove252), (EN.Certificate.SharedKeys.v07798,
       maskMove517)]⟩,
     ⟨(blockIndex 11), (blockIndex 88), mark11, mark88, template86, [
       (EN.Certificate.SharedKeys.v07500, maskMove255), (EN.Certificate.SharedKeys.v08025,
       maskMove523)]⟩,
     ⟨(blockIndex 11), (blockIndex 89), mark11, mark89, template86, [
       (EN.Certificate.SharedKeys.v07507, maskMove255), (EN.Certificate.SharedKeys.v08032,
       maskMove523)]⟩,
     ⟨(blockIndex 11), (blockIndex 91), mark11, mark91, template86, [
       (EN.Certificate.SharedKeys.v07482, maskMove255), (EN.Certificate.SharedKeys.v07895,
       maskMove523)]⟩,
     ⟨(blockIndex 11), (blockIndex 92), mark11, mark92, template86, [
       (EN.Certificate.SharedKeys.v07513, maskMove255), (EN.Certificate.SharedKeys.v07933,
       maskMove523)]⟩,
     ⟨(blockIndex 11), (blockIndex 93), mark11, mark93, template86, [
       (EN.Certificate.SharedKeys.v07519, maskMove255), (EN.Certificate.SharedKeys.v07998,
       maskMove523)]⟩,
     ⟨(blockIndex 12), (blockIndex 12), mark12, mark12, template61, [
       (EN.Certificate.SharedKeys.v00116, maskMove4)]⟩,
     ⟨(blockIndex 12), (blockIndex 13), mark12, mark13, template62, [
       (EN.Certificate.SharedKeys.v00816, maskMove19)]⟩,
     ⟨(blockIndex 12), (blockIndex 14), mark12, mark14, template61, [
       (EN.Certificate.SharedKeys.v00140, maskMove5)]⟩,
     ⟨(blockIndex 12), (blockIndex 15), mark12, mark15, template62, [
       (EN.Certificate.SharedKeys.v00833, maskMove19)]⟩,
     ⟨(blockIndex 12), (blockIndex 16), mark12, mark16, template62, [
       (EN.Certificate.SharedKeys.v00853, maskMove19)]⟩,
     ⟨(blockIndex 12), (blockIndex 17), mark12, mark17, template63, [
       (EN.Certificate.SharedKeys.v00918, maskMove21)]⟩,
     ⟨(blockIndex 12), (blockIndex 18), mark12, mark18, template63, [
       (EN.Certificate.SharedKeys.v00950, maskMove23)]⟩,
     ⟨(blockIndex 12), (blockIndex 19), mark12, mark19, template63, [
       (EN.Certificate.SharedKeys.v00963, maskMove23)]⟩,
     ⟨(blockIndex 12), (blockIndex 20), mark12, mark20, template63, [
       (EN.Certificate.SharedKeys.v00913, maskMove23)]⟩,
     ⟨(blockIndex 12), (blockIndex 21), mark12, mark21, template63, [
       (EN.Certificate.SharedKeys.v00978, maskMove23)]⟩,
     ⟨(blockIndex 12), (blockIndex 22), mark12, mark22, template64, [
       (EN.Certificate.SharedKeys.v00144, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 23), mark12, mark23, template64, [
       (EN.Certificate.SharedKeys.v00115, maskMove4)]⟩,
     ⟨(blockIndex 12), (blockIndex 24), mark12, mark24, template64, [
       (EN.Certificate.SharedKeys.v00139, maskMove5)]⟩,
     ⟨(blockIndex 12), (blockIndex 25), mark12, mark25, template65, [
       (EN.Certificate.SharedKeys.v00149, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 26), mark12, mark26, template66, [
       (EN.Certificate.SharedKeys.v00770, maskMove25)]⟩,
     ⟨(blockIndex 12), (blockIndex 27), mark12, mark27, template65, [
       (EN.Certificate.SharedKeys.v00121, maskMove4)]⟩,
     ⟨(blockIndex 12), (blockIndex 28), mark12, mark28, template66, [
       (EN.Certificate.SharedKeys.v00751, maskMove26)]⟩,
     ⟨(blockIndex 12), (blockIndex 29), mark12, mark29, template65, [
       (EN.Certificate.SharedKeys.v00143, maskMove5)]⟩,
     ⟨(blockIndex 12), (blockIndex 30), mark12, mark30, template66, [
       (EN.Certificate.SharedKeys.v00767, maskMove26)]⟩] (by checked_rfl)

end Representatives0576

namespace Representatives0608


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 31), mark12, mark31, template66, [
      (EN.Certificate.SharedKeys.v00788, maskMove26)]⟩,
     ⟨(blockIndex 12), (blockIndex 32), mark12, mark32, template67, [
       (EN.Certificate.SharedKeys.v00909, maskMove27)]⟩,
     ⟨(blockIndex 12), (blockIndex 33), mark12, mark33, template67, [
       (EN.Certificate.SharedKeys.v00878, maskMove29)]⟩,
     ⟨(blockIndex 12), (blockIndex 34), mark12, mark34, template67, [
       (EN.Certificate.SharedKeys.v00906, maskMove29)]⟩,
     ⟨(blockIndex 12), (blockIndex 35), mark12, mark35, template67, [
       (EN.Certificate.SharedKeys.v00894, maskMove29)]⟩,
     ⟨(blockIndex 12), (blockIndex 36), mark12, mark36, template67, [
       (EN.Certificate.SharedKeys.v00927, maskMove29)]⟩,
     ⟨(blockIndex 12), (blockIndex 37), mark12, mark37, template68, [
       (EN.Certificate.SharedKeys.v01298, maskMove32)]⟩,
     ⟨(blockIndex 12), (blockIndex 38), mark12, mark38, template68, [
       (EN.Certificate.SharedKeys.v01277, maskMove32)]⟩,
     ⟨(blockIndex 12), (blockIndex 39), mark12, mark39, template68, [
       (EN.Certificate.SharedKeys.v01314, maskMove32)]⟩,
     ⟨(blockIndex 12), (blockIndex 40), mark12, mark40, template68, [
       (EN.Certificate.SharedKeys.v01356, maskMove32)]⟩,
     ⟨(blockIndex 12), (blockIndex 41), mark12, mark41, template68, [
       (EN.Certificate.SharedKeys.v01335, maskMove32)]⟩,
     ⟨(blockIndex 12), (blockIndex 42), mark12, mark42, template69, [
       (EN.Certificate.SharedKeys.v01546, maskMove34)]⟩,
     ⟨(blockIndex 12), (blockIndex 43), mark12, mark43, template69, [
       (EN.Certificate.SharedKeys.v01525, maskMove34)]⟩,
     ⟨(blockIndex 12), (blockIndex 44), mark12, mark44, template69, [
       (EN.Certificate.SharedKeys.v01562, maskMove34)]⟩,
     ⟨(blockIndex 12), (blockIndex 45), mark12, mark45, template69, [
       (EN.Certificate.SharedKeys.v01467, maskMove34)]⟩,
     ⟨(blockIndex 12), (blockIndex 46), mark12, mark46, template69, [
       (EN.Certificate.SharedKeys.v01604, maskMove34)]⟩,
     ⟨(blockIndex 12), (blockIndex 47), mark12, mark47, template69, [
       (EN.Certificate.SharedKeys.v01583, maskMove34)]⟩,
     ⟨(blockIndex 12), (blockIndex 48), mark12, mark48, template87, [
       (EN.Certificate.SharedKeys.v00145, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 49), mark12, mark49, template88, [
       (EN.Certificate.SharedKeys.v00825, maskMove36)]⟩,
     ⟨(blockIndex 12), (blockIndex 50), mark12, mark50, template87, [
       (EN.Certificate.SharedKeys.v00118, maskMove4)]⟩,
     ⟨(blockIndex 12), (blockIndex 51), mark12, mark51, template88, [
       (EN.Certificate.SharedKeys.v00804, maskMove36)]⟩,
     ⟨(blockIndex 12), (blockIndex 52), mark12, mark52, template87, [
       (EN.Certificate.SharedKeys.v00143, maskMove4)]⟩,
     ⟨(blockIndex 12), (blockIndex 53), mark12, mark53, template88, [
       (EN.Certificate.SharedKeys.v00767, maskMove36)]⟩,
     ⟨(blockIndex 12), (blockIndex 54), mark12, mark54, template88, [
       (EN.Certificate.SharedKeys.v00841, maskMove36)]⟩,
     ⟨(blockIndex 12), (blockIndex 55), mark12, mark55, template89, [
       (EN.Certificate.SharedKeys.v00959, maskMove39)]⟩,
     ⟨(blockIndex 12), (blockIndex 56), mark12, mark56, template89, [
       (EN.Certificate.SharedKeys.v00943, maskMove39)]⟩,
     ⟨(blockIndex 12), (blockIndex 57), mark12, mark57, template89, [
       (EN.Certificate.SharedKeys.v00906, maskMove39)]⟩,
     ⟨(blockIndex 12), (blockIndex 58), mark12, mark58, template89, [
       (EN.Certificate.SharedKeys.v00906, maskMove40)]⟩,
     ⟨(blockIndex 12), (blockIndex 59), mark12, mark59, template89, [
       (EN.Certificate.SharedKeys.v00971, maskMove39)]⟩,
     ⟨(blockIndex 12), (blockIndex 60), mark12, mark60, template90, [
       (EN.Certificate.SharedKeys.v01318, maskMove41)]⟩,
     ⟨(blockIndex 12), (blockIndex 61), mark12, mark61, template90, [
       (EN.Certificate.SharedKeys.v01377, maskMove42)]⟩,
     ⟨(blockIndex 12), (blockIndex 62), mark12, mark62, template90, [
       (EN.Certificate.SharedKeys.v01314, maskMove42)]⟩] (by checked_rfl)

end Representatives0608

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives0640


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 63), mark12, mark63, template90, [
      (EN.Certificate.SharedKeys.v01397, maskMove41)]⟩,
     ⟨(blockIndex 12), (blockIndex 64), mark12, mark64, template90, [
       (EN.Certificate.SharedKeys.v01393, maskMove42)]⟩,
     ⟨(blockIndex 12), (blockIndex 65), mark12, mark65, template91, [
       (EN.Certificate.SharedKeys.v01566, maskMove43)]⟩,
     ⟨(blockIndex 12), (blockIndex 66), mark12, mark66, template91, [
       (EN.Certificate.SharedKeys.v01625, maskMove44)]⟩,
     ⟨(blockIndex 12), (blockIndex 67), mark12, mark67, template91, [
       (EN.Certificate.SharedKeys.v01562, maskMove44)]⟩,
     ⟨(blockIndex 12), (blockIndex 68), mark12, mark68, template91, [
       (EN.Certificate.SharedKeys.v01488, maskMove44)]⟩,
     ⟨(blockIndex 12), (blockIndex 69), mark12, mark69, template91, [
       (EN.Certificate.SharedKeys.v01645, maskMove43)]⟩,
     ⟨(blockIndex 12), (blockIndex 70), mark12, mark70, template91, [
       (EN.Certificate.SharedKeys.v01641, maskMove44)]⟩,
     ⟨(blockIndex 12), (blockIndex 71), mark12, mark71, template70, [
       (EN.Certificate.SharedKeys.v01311, maskMove45)]⟩,
     ⟨(blockIndex 12), (blockIndex 72), mark12, mark72, template70, [
       (EN.Certificate.SharedKeys.v01274, maskMove45)]⟩,
     ⟨(blockIndex 12), (blockIndex 73), mark12, mark73, template70, [
       (EN.Certificate.SharedKeys.v01295, maskMove45)]⟩,
     ⟨(blockIndex 12), (blockIndex 74), mark12, mark74, template70, [
       (EN.Certificate.SharedKeys.v01332, maskMove45)]⟩,
     ⟨(blockIndex 12), (blockIndex 75), mark12, mark75, template70, [
       (EN.Certificate.SharedKeys.v01353, maskMove45)]⟩,
     ⟨(blockIndex 12), (blockIndex 76), mark12, mark76, template71, [
       (EN.Certificate.SharedKeys.v01559, maskMove47)]⟩,
     ⟨(blockIndex 12), (blockIndex 77), mark12, mark77, template71, [
       (EN.Certificate.SharedKeys.v01522, maskMove47)]⟩,
     ⟨(blockIndex 12), (blockIndex 78), mark12, mark78, template71, [
       (EN.Certificate.SharedKeys.v01543, maskMove47)]⟩,
     ⟨(blockIndex 12), (blockIndex 79), mark12, mark79, template71, [
       (EN.Certificate.SharedKeys.v01464, maskMove47)]⟩,
     ⟨(blockIndex 12), (blockIndex 80), mark12, mark80, template71, [
       (EN.Certificate.SharedKeys.v01580, maskMove47)]⟩,
     ⟨(blockIndex 12), (blockIndex 81), mark12, mark81, template71, [
       (EN.Certificate.SharedKeys.v01601, maskMove47)]⟩,
     ⟨(blockIndex 12), (blockIndex 82), mark12, mark82, template72, [
       (EN.Certificate.SharedKeys.v01715, maskMove51)]⟩,
     ⟨(blockIndex 12), (blockIndex 83), mark12, mark83, template72, [
       (EN.Certificate.SharedKeys.v01696, maskMove53)]⟩,
     ⟨(blockIndex 12), (blockIndex 84), mark12, mark84, template72, [
       (EN.Certificate.SharedKeys.v01712, maskMove54)]⟩,
     ⟨(blockIndex 12), (blockIndex 85), mark12, mark85, template72, [
       (EN.Certificate.SharedKeys.v01743, maskMove51)]⟩,
     ⟨(blockIndex 12), (blockIndex 86), mark12, mark86, template72, [
       (EN.Certificate.SharedKeys.v01728, maskMove53)]⟩,
     ⟨(blockIndex 12), (blockIndex 87), mark12, mark87, template72, [
       (EN.Certificate.SharedKeys.v01740, maskMove53)]⟩,
     ⟨(blockIndex 12), (blockIndex 88), mark12, mark88, template73, [
       (EN.Certificate.SharedKeys.v01796, maskMove62)]⟩,
     ⟨(blockIndex 12), (blockIndex 89), mark12, mark89, template73, [
       (EN.Certificate.SharedKeys.v01777, maskMove64)]⟩,
     ⟨(blockIndex 12), (blockIndex 90), mark12, mark90, template73, [
       (EN.Certificate.SharedKeys.v01793, maskMove65)]⟩,
     ⟨(blockIndex 12), (blockIndex 91), mark12, mark91, template73, [
       (EN.Certificate.SharedKeys.v01761, maskMove64)]⟩,
     ⟨(blockIndex 12), (blockIndex 92), mark12, mark92, template73, [
       (EN.Certificate.SharedKeys.v01824, maskMove62)]⟩,
     ⟨(blockIndex 12), (blockIndex 93), mark12, mark93, template73, [
       (EN.Certificate.SharedKeys.v01809, maskMove64)]⟩,
     ⟨(blockIndex 12), (blockIndex 94), mark12, mark94, template73, [
       (EN.Certificate.SharedKeys.v01821, maskMove64)]⟩] (by checked_rfl)

end Representatives0640

namespace Representatives0672


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 13), mark13, mark13, template74, [
      (EN.Certificate.SharedKeys.v03886, maskMove86), (EN.Certificate.SharedKeys.v04518,
      maskMove362)]⟩,
     ⟨(blockIndex 13), (blockIndex 14), mark13, mark14, template75, [
       (EN.Certificate.SharedKeys.v00833, maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 15), mark13, mark15, template74, [
       (EN.Certificate.SharedKeys.v03891, maskMove86), (EN.Certificate.SharedKeys.v04523,
       maskMove362)]⟩,
     ⟨(blockIndex 13), (blockIndex 16), mark13, mark16, template74, [
       (EN.Certificate.SharedKeys.v03896, maskMove87), (EN.Certificate.SharedKeys.v04530,
       maskMove363)]⟩,
     ⟨(blockIndex 13), (blockIndex 17), mark13, mark17, template76, [
       (EN.Certificate.SharedKeys.v03984, maskMove90), (EN.Certificate.SharedKeys.v04576,
       maskMove364)]⟩,
     ⟨(blockIndex 13), (blockIndex 18), mark13, mark18, template76, [
       (EN.Certificate.SharedKeys.v04028, maskMove90), (EN.Certificate.SharedKeys.v04600,
       maskMove365)]⟩,
     ⟨(blockIndex 13), (blockIndex 19), mark13, mark19, template76, [
       (EN.Certificate.SharedKeys.v04034, maskMove90), (EN.Certificate.SharedKeys.v04605,
       maskMove365)]⟩,
     ⟨(blockIndex 13), (blockIndex 20), mark13, mark20, template76, [
       (EN.Certificate.SharedKeys.v04009, maskMove90), (EN.Certificate.SharedKeys.v04575,
       maskMove365)]⟩,
     ⟨(blockIndex 13), (blockIndex 21), mark13, mark21, template76, [
       (EN.Certificate.SharedKeys.v04041, maskMove90), (EN.Certificate.SharedKeys.v04611,
       maskMove365)]⟩,
     ⟨(blockIndex 13), (blockIndex 22), mark13, mark22, template77, [
       (EN.Certificate.SharedKeys.v00775, maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 23), mark13, mark23, template77, [
       (EN.Certificate.SharedKeys.v00812, maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 24), mark13, mark24, template77, [
       (EN.Certificate.SharedKeys.v00830, maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 25), mark13, mark25, template78, [
       (EN.Certificate.SharedKeys.v00777, maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 26), mark13, mark26, template79, [
       (EN.Certificate.SharedKeys.v04704, maskMove106), (EN.Certificate.SharedKeys.v05418,
       maskMove380)]⟩,
     ⟨(blockIndex 13), (blockIndex 27), mark13, mark27, template78, [
       (EN.Certificate.SharedKeys.v00814, maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 28), mark13, mark28, template79, [
       (EN.Certificate.SharedKeys.v04698, maskMove106), (EN.Certificate.SharedKeys.v05411,
       maskMove380)]⟩,
     ⟨(blockIndex 13), (blockIndex 29), mark13, mark29, template78, [
       (EN.Certificate.SharedKeys.v00831, maskMove20)]⟩,
     ⟨(blockIndex 13), (blockIndex 30), mark13, mark30, template79, [
       (EN.Certificate.SharedKeys.v04710, maskMove106), (EN.Certificate.SharedKeys.v05423,
       maskMove380)]⟩,
     ⟨(blockIndex 13), (blockIndex 31), mark13, mark31, template79, [
       (EN.Certificate.SharedKeys.v04717, maskMove106), (EN.Certificate.SharedKeys.v05444,
       maskMove380)]⟩,
     ⟨(blockIndex 13), (blockIndex 32), mark13, mark32, template80, [
       (EN.Certificate.SharedKeys.v04762, maskMove109), (EN.Certificate.SharedKeys.v05549,
       maskMove382)]⟩,
     ⟨(blockIndex 13), (blockIndex 33), mark13, mark33, template80, [
       (EN.Certificate.SharedKeys.v04787, maskMove109), (EN.Certificate.SharedKeys.v05584,
       maskMove382)]⟩,
     ⟨(blockIndex 13), (blockIndex 34), mark13, mark34, template80, [
       (EN.Certificate.SharedKeys.v04800, maskMove109), (EN.Certificate.SharedKeys.v05591,
       maskMove382)]⟩,
     ⟨(blockIndex 13), (blockIndex 35), mark13, mark35, template80, [
       (EN.Certificate.SharedKeys.v04793, maskMove109), (EN.Certificate.SharedKeys.v05507,
       maskMove382)]⟩,
     ⟨(blockIndex 13), (blockIndex 36), mark13, mark36, template80, [
       (EN.Certificate.SharedKeys.v04814, maskMove109), (EN.Certificate.SharedKeys.v05605,
       maskMove382)]⟩,
     ⟨(blockIndex 13), (blockIndex 37), mark13, mark37, template81, [
       (EN.Certificate.SharedKeys.v04999, maskMove126), (EN.Certificate.SharedKeys.v06218,
       maskMove395)]⟩,
     ⟨(blockIndex 13), (blockIndex 38), mark13, mark38, template81, [
       (EN.Certificate.SharedKeys.v05017, maskMove126), (EN.Certificate.SharedKeys.v06260,
       maskMove395)]⟩,
     ⟨(blockIndex 13), (blockIndex 39), mark13, mark39, template81, [
       (EN.Certificate.SharedKeys.v05024, maskMove126), (EN.Certificate.SharedKeys.v06267,
       maskMove395)]⟩,
     ⟨(blockIndex 13), (blockIndex 40), mark13, mark40, template81, [
       (EN.Certificate.SharedKeys.v05029, maskMove126), (EN.Certificate.SharedKeys.v06274,
       maskMove395)]⟩,
     ⟨(blockIndex 13), (blockIndex 41), mark13, mark41, template81, [
       (EN.Certificate.SharedKeys.v05042, maskMove126), (EN.Certificate.SharedKeys.v06288,
       maskMove395)]⟩,
     ⟨(blockIndex 13), (blockIndex 42), mark13, mark42, template82, [
       (EN.Certificate.SharedKeys.v05232, maskMove129), (EN.Certificate.SharedKeys.v06470,
       maskMove398)]⟩,
     ⟨(blockIndex 13), (blockIndex 43), mark13, mark43, template82, [
       (EN.Certificate.SharedKeys.v05309, maskMove129), (EN.Certificate.SharedKeys.v06512,
       maskMove398)]⟩,
     ⟨(blockIndex 13), (blockIndex 44), mark13, mark44, template82, [
       (EN.Certificate.SharedKeys.v05316, maskMove129), (EN.Certificate.SharedKeys.v06519,
       maskMove398)]⟩] (by checked_rfl)

end Representatives0672

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives0704


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 45), mark13, mark45, template82, [
      (EN.Certificate.SharedKeys.v05274, maskMove129), (EN.Certificate.SharedKeys.v06421,
      maskMove398)]⟩,
     ⟨(blockIndex 13), (blockIndex 46), mark13, mark46, template82, [
       (EN.Certificate.SharedKeys.v05323, maskMove129), (EN.Certificate.SharedKeys.v06526,
       maskMove398)]⟩,
     ⟨(blockIndex 13), (blockIndex 47), mark13, mark47, template82, [
       (EN.Certificate.SharedKeys.v05337, maskMove129), (EN.Certificate.SharedKeys.v06540,
       maskMove398)]⟩,
     ⟨(blockIndex 13), (blockIndex 48), mark13, mark48, template92, [
       (EN.Certificate.SharedKeys.v00776, maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 49), mark13, mark49, template93, [
       (EN.Certificate.SharedKeys.v04711, maskMove169), (EN.Certificate.SharedKeys.v05424,
       maskMove435)]⟩,
     ⟨(blockIndex 13), (blockIndex 50), mark13, mark50, template92, [
       (EN.Certificate.SharedKeys.v00813, maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 51), mark13, mark51, template93, [
       (EN.Certificate.SharedKeys.v04730, maskMove170), (EN.Certificate.SharedKeys.v05451,
       maskMove436)]⟩,
     ⟨(blockIndex 13), (blockIndex 52), mark13, mark52, template92, [
       (EN.Certificate.SharedKeys.v00831, maskMove19)]⟩,
     ⟨(blockIndex 13), (blockIndex 53), mark13, mark53, template93, [
       (EN.Certificate.SharedKeys.v04710, maskMove170), (EN.Certificate.SharedKeys.v05423,
       maskMove436)]⟩,
     ⟨(blockIndex 13), (blockIndex 54), mark13, mark54, template93, [
       (EN.Certificate.SharedKeys.v04736, maskMove170), (EN.Certificate.SharedKeys.v05462,
       maskMove435)]⟩,
     ⟨(blockIndex 13), (blockIndex 55), mark13, mark55, template94, [
       (EN.Certificate.SharedKeys.v04768, maskMove173), (EN.Certificate.SharedKeys.v05556,
       maskMove438)]⟩,
     ⟨(blockIndex 13), (blockIndex 56), mark13, mark56, template94, [
       (EN.Certificate.SharedKeys.v04820, maskMove173), (EN.Certificate.SharedKeys.v05619,
       maskMove438)]⟩,
     ⟨(blockIndex 13), (blockIndex 57), mark13, mark57, template94, [
       (EN.Certificate.SharedKeys.v04800, maskMove173), (EN.Certificate.SharedKeys.v05591,
       maskMove438)]⟩,
     ⟨(blockIndex 13), (blockIndex 58), mark13, mark58, template94, [
       (EN.Certificate.SharedKeys.v04800, maskMove174), (EN.Certificate.SharedKeys.v05514,
       maskMove438)]⟩,
     ⟨(blockIndex 13), (blockIndex 59), mark13, mark59, template94, [
       (EN.Certificate.SharedKeys.v04832, maskMove173), (EN.Certificate.SharedKeys.v05633,
       maskMove438)]⟩,
     ⟨(blockIndex 13), (blockIndex 60), mark13, mark60, template95, [
       (EN.Certificate.SharedKeys.v05006, maskMove183), (EN.Certificate.SharedKeys.v06225,
       maskMove447)]⟩,
     ⟨(blockIndex 13), (blockIndex 61), mark13, mark61, template95, [
       (EN.Certificate.SharedKeys.v05049, maskMove183), (EN.Certificate.SharedKeys.v06302,
       maskMove447)]⟩,
     ⟨(blockIndex 13), (blockIndex 62), mark13, mark62, template95, [
       (EN.Certificate.SharedKeys.v05024, maskMove183), (EN.Certificate.SharedKeys.v06267,
       maskMove447)]⟩,
     ⟨(blockIndex 13), (blockIndex 63), mark13, mark63, template95, [
       (EN.Certificate.SharedKeys.v05036, maskMove184), (EN.Certificate.SharedKeys.v06309,
       maskMove447)]⟩,
     ⟨(blockIndex 13), (blockIndex 64), mark13, mark64, template95, [
       (EN.Certificate.SharedKeys.v05060, maskMove183), (EN.Certificate.SharedKeys.v06323,
       maskMove447)]⟩,
     ⟨(blockIndex 13), (blockIndex 65), mark13, mark65, template96, [
       (EN.Certificate.SharedKeys.v05239, maskMove186), (EN.Certificate.SharedKeys.v06477,
       maskMove450)]⟩,
     ⟨(blockIndex 13), (blockIndex 66), mark13, mark66, template96, [
       (EN.Certificate.SharedKeys.v05344, maskMove186), (EN.Certificate.SharedKeys.v06554,
       maskMove450)]⟩,
     ⟨(blockIndex 13), (blockIndex 67), mark13, mark67, template96, [
       (EN.Certificate.SharedKeys.v05316, maskMove186), (EN.Certificate.SharedKeys.v06519,
       maskMove450)]⟩,
     ⟨(blockIndex 13), (blockIndex 68), mark13, mark68, template96, [
       (EN.Certificate.SharedKeys.v05281, maskMove186), (EN.Certificate.SharedKeys.v06428,
       maskMove450)]⟩,
     ⟨(blockIndex 13), (blockIndex 69), mark13, mark69, template96, [
       (EN.Certificate.SharedKeys.v05351, maskMove186), (EN.Certificate.SharedKeys.v06561,
       maskMove450)]⟩,
     ⟨(blockIndex 13), (blockIndex 70), mark13, mark70, template96, [
       (EN.Certificate.SharedKeys.v05365, maskMove186), (EN.Certificate.SharedKeys.v06575,
       maskMove450)]⟩,
     ⟨(blockIndex 13), (blockIndex 71), mark13, mark71, template83, [
       (EN.Certificate.SharedKeys.v07021, maskMove238), (EN.Certificate.SharedKeys.v07573,
       maskMove495)]⟩,
     ⟨(blockIndex 13), (blockIndex 72), mark13, mark72, template83, [
       (EN.Certificate.SharedKeys.v07041, maskMove238), (EN.Certificate.SharedKeys.v07597,
       maskMove495)]⟩,
     ⟨(blockIndex 13), (blockIndex 73), mark13, mark73, template83, [
       (EN.Certificate.SharedKeys.v07047, maskMove238), (EN.Certificate.SharedKeys.v07603,
       maskMove495)]⟩,
     ⟨(blockIndex 13), (blockIndex 74), mark13, mark74, template83, [
       (EN.Certificate.SharedKeys.v07054, maskMove238), (EN.Certificate.SharedKeys.v07610,
       maskMove495)]⟩,
     ⟨(blockIndex 13), (blockIndex 75), mark13, mark75, template83, [
       (EN.Certificate.SharedKeys.v07061, maskMove238), (EN.Certificate.SharedKeys.v07614,
       maskMove495)]⟩,
     ⟨(blockIndex 13), (blockIndex 76), mark13, mark76, template84, [
       (EN.Certificate.SharedKeys.v07139, maskMove241), (EN.Certificate.SharedKeys.v07657,
       maskMove498)]⟩] (by checked_rfl)

end Representatives0704

namespace Representatives0736


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 77), mark13, mark77, template84, [
      (EN.Certificate.SharedKeys.v07159, maskMove241), (EN.Certificate.SharedKeys.v07681,
      maskMove498)]⟩,
     ⟨(blockIndex 13), (blockIndex 78), mark13, mark78, template84, [
       (EN.Certificate.SharedKeys.v07165, maskMove241), (EN.Certificate.SharedKeys.v07687,
       maskMove498)]⟩,
     ⟨(blockIndex 13), (blockIndex 79), mark13, mark79, template84, [
       (EN.Certificate.SharedKeys.v07113, maskMove241), (EN.Certificate.SharedKeys.v07640,
       maskMove498)]⟩,
     ⟨(blockIndex 13), (blockIndex 80), mark13, mark80, template84, [
       (EN.Certificate.SharedKeys.v07172, maskMove241), (EN.Certificate.SharedKeys.v07694,
       maskMove498)]⟩,
     ⟨(blockIndex 13), (blockIndex 81), mark13, mark81, template84, [
       (EN.Certificate.SharedKeys.v07179, maskMove241), (EN.Certificate.SharedKeys.v07698,
       maskMove498)]⟩,
     ⟨(blockIndex 13), (blockIndex 82), mark13, mark82, template85, [
       (EN.Certificate.SharedKeys.v07417, maskMove252), (EN.Certificate.SharedKeys.v07832,
       maskMove517)]⟩,
     ⟨(blockIndex 13), (blockIndex 83), mark13, mark83, template85, [
       (EN.Certificate.SharedKeys.v07442, maskMove252), (EN.Certificate.SharedKeys.v07845,
       maskMove517)]⟩,
     ⟨(blockIndex 13), (blockIndex 84), mark13, mark84, template85, [
       (EN.Certificate.SharedKeys.v07448, maskMove252), (EN.Certificate.SharedKeys.v07851,
       maskMove517)]⟩,
     ⟨(blockIndex 13), (blockIndex 85), mark13, mark85, template85, [
       (EN.Certificate.SharedKeys.v07429, maskMove253), (EN.Certificate.SharedKeys.v07740,
       maskMove517)]⟩,
     ⟨(blockIndex 13), (blockIndex 86), mark13, mark86, template85, [
       (EN.Certificate.SharedKeys.v07455, maskMove252), (EN.Certificate.SharedKeys.v07805,
       maskMove517)]⟩,
     ⟨(blockIndex 13), (blockIndex 87), mark13, mark87, template85, [
       (EN.Certificate.SharedKeys.v07460, maskMove252), (EN.Certificate.SharedKeys.v07812,
       maskMove518)]⟩,
     ⟨(blockIndex 13), (blockIndex 88), mark13, mark88, template86, [
       (EN.Certificate.SharedKeys.v07507, maskMove255), (EN.Certificate.SharedKeys.v08032,
       maskMove523)]⟩,
     ⟨(blockIndex 13), (blockIndex 89), mark13, mark89, template86, [
       (EN.Certificate.SharedKeys.v07532, maskMove255), (EN.Certificate.SharedKeys.v08045,
       maskMove523)]⟩,
     ⟨(blockIndex 13), (blockIndex 90), mark13, mark90, template86, [
       (EN.Certificate.SharedKeys.v07538, maskMove255), (EN.Certificate.SharedKeys.v08051,
       maskMove523)]⟩,
     ⟨(blockIndex 13), (blockIndex 91), mark13, mark91, template86, [
       (EN.Certificate.SharedKeys.v07489, maskMove255), (EN.Certificate.SharedKeys.v07902,
       maskMove523)]⟩,
     ⟨(blockIndex 13), (blockIndex 92), mark13, mark92, template86, [
       (EN.Certificate.SharedKeys.v07519, maskMove256), (EN.Certificate.SharedKeys.v07940,
       maskMove523)]⟩,
     ⟨(blockIndex 13), (blockIndex 93), mark13, mark93, template86, [
       (EN.Certificate.SharedKeys.v07545, maskMove255), (EN.Certificate.SharedKeys.v08005,
       maskMove523)]⟩,
     ⟨(blockIndex 13), (blockIndex 94), mark13, mark94, template86, [
       (EN.Certificate.SharedKeys.v07550, maskMove255), (EN.Certificate.SharedKeys.v08012,
       maskMove524)]⟩,
     ⟨(blockIndex 16), (blockIndex 16), mark16, mark16, template74, [
       (EN.Certificate.SharedKeys.v03892, maskMove88), (EN.Certificate.SharedKeys.v04547,
       maskMove362)]⟩,
     ⟨(blockIndex 16), (blockIndex 17), mark16, mark17, template76, [
       (EN.Certificate.SharedKeys.v03996, maskMove90), (EN.Certificate.SharedKeys.v04588,
       maskMove364)]⟩,
     ⟨(blockIndex 16), (blockIndex 18), mark16, mark18, template76, [
       (EN.Certificate.SharedKeys.v04048, maskMove90), (EN.Certificate.SharedKeys.v04618,
       maskMove364)]⟩,
     ⟨(blockIndex 16), (blockIndex 20), mark16, mark20, template76, [
       (EN.Certificate.SharedKeys.v04021, maskMove90), (EN.Certificate.SharedKeys.v04593,
       maskMove365)]⟩,
     ⟨(blockIndex 16), (blockIndex 21), mark16, mark21, template76, [
       (EN.Certificate.SharedKeys.v04060, maskMove90), (EN.Certificate.SharedKeys.v04629,
       maskMove364)]⟩,
     ⟨(blockIndex 16), (blockIndex 22), mark16, mark22, template77, [
       (EN.Certificate.SharedKeys.v00793, maskMove19)]⟩,
     ⟨(blockIndex 16), (blockIndex 23), mark16, mark23, template77, [
       (EN.Certificate.SharedKeys.v00849, maskMove19)]⟩,
     ⟨(blockIndex 16), (blockIndex 25), mark16, mark25, template78, [
       (EN.Certificate.SharedKeys.v00794, maskMove20)]⟩,
     ⟨(blockIndex 16), (blockIndex 26), mark16, mark26, template79, [
       (EN.Certificate.SharedKeys.v04718, maskMove105), (EN.Certificate.SharedKeys.v05445,
       maskMove379)]⟩,
     ⟨(blockIndex 16), (blockIndex 27), mark16, mark27, template78, [
       (EN.Certificate.SharedKeys.v00851, maskMove19)]⟩,
     ⟨(blockIndex 16), (blockIndex 28), mark16, mark28, template79, [
       (EN.Certificate.SharedKeys.v04724, maskMove106), (EN.Certificate.SharedKeys.v05437,
       maskMove380)]⟩,
     ⟨(blockIndex 16), (blockIndex 29), mark16, mark29, template78, [
       (EN.Certificate.SharedKeys.v00850, maskMove20)]⟩,
     ⟨(blockIndex 16), (blockIndex 30), mark16, mark30, template79, [
       (EN.Certificate.SharedKeys.v04737, maskMove105), (EN.Certificate.SharedKeys.v05461,
       maskMove380)]⟩,
     ⟨(blockIndex 16), (blockIndex 31), mark16, mark31, template79, [
       (EN.Certificate.SharedKeys.v04749, maskMove106), (EN.Certificate.SharedKeys.v05487,
       maskMove380)]⟩] (by checked_rfl)

end Representatives0736

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives0768


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 32), mark16, mark32, template80, [
      (EN.Certificate.SharedKeys.v04774, maskMove109), (EN.Certificate.SharedKeys.v05577,
      maskMove382)]⟩,
     ⟨(blockIndex 16), (blockIndex 33), mark16, mark33, template80, [
       (EN.Certificate.SharedKeys.v04807, maskMove109), (EN.Certificate.SharedKeys.v05612,
       maskMove382)]⟩,
     ⟨(blockIndex 16), (blockIndex 34), mark16, mark34, template80, [
       (EN.Certificate.SharedKeys.v04826, maskMove109), (EN.Certificate.SharedKeys.v05640,
       maskMove382)]⟩,
     ⟨(blockIndex 16), (blockIndex 35), mark16, mark35, template80, [
       (EN.Certificate.SharedKeys.v04807, maskMove110), (EN.Certificate.SharedKeys.v05535,
       maskMove382)]⟩,
     ⟨(blockIndex 16), (blockIndex 36), mark16, mark36, template80, [
       (EN.Certificate.SharedKeys.v04844, maskMove109), (EN.Certificate.SharedKeys.v05675,
       maskMove382)]⟩,
     ⟨(blockIndex 16), (blockIndex 37), mark16, mark37, template81, [
       (EN.Certificate.SharedKeys.v05007, maskMove127), (EN.Certificate.SharedKeys.v06253,
       maskMove395)]⟩,
     ⟨(blockIndex 16), (blockIndex 38), mark16, mark38, template81, [
       (EN.Certificate.SharedKeys.v05035, maskMove126), (EN.Certificate.SharedKeys.v06295,
       maskMove395)]⟩,
     ⟨(blockIndex 16), (blockIndex 39), mark16, mark39, template81, [
       (EN.Certificate.SharedKeys.v05054, maskMove126), (EN.Certificate.SharedKeys.v06330,
       maskMove395)]⟩,
     ⟨(blockIndex 16), (blockIndex 40), mark16, mark40, template81, [
       (EN.Certificate.SharedKeys.v05025, maskMove127), (EN.Certificate.SharedKeys.v06358,
       maskMove395)]⟩,
     ⟨(blockIndex 16), (blockIndex 41), mark16, mark41, template81, [
       (EN.Certificate.SharedKeys.v05061, maskMove127), (EN.Certificate.SharedKeys.v06393,
       maskMove395)]⟩,
     ⟨(blockIndex 16), (blockIndex 42), mark16, mark42, template82, [
       (EN.Certificate.SharedKeys.v05253, maskMove129), (EN.Certificate.SharedKeys.v06505,
       maskMove398)]⟩,
     ⟨(blockIndex 16), (blockIndex 43), mark16, mark43, template82, [
       (EN.Certificate.SharedKeys.v05330, maskMove129), (EN.Certificate.SharedKeys.v06547,
       maskMove398)]⟩,
     ⟨(blockIndex 16), (blockIndex 44), mark16, mark44, template82, [
       (EN.Certificate.SharedKeys.v05358, maskMove129), (EN.Certificate.SharedKeys.v06582,
       maskMove398)]⟩,
     ⟨(blockIndex 16), (blockIndex 45), mark16, mark45, template82, [
       (EN.Certificate.SharedKeys.v05295, maskMove129), (EN.Certificate.SharedKeys.v06456,
       maskMove398)]⟩,
     ⟨(blockIndex 16), (blockIndex 46), mark16, mark46, template82, [
       (EN.Certificate.SharedKeys.v05379, maskMove129), (EN.Certificate.SharedKeys.v06610,
       maskMove398)]⟩,
     ⟨(blockIndex 16), (blockIndex 47), mark16, mark47, template82, [
       (EN.Certificate.SharedKeys.v05400, maskMove129), (EN.Certificate.SharedKeys.v06645,
       maskMove398)]⟩,
     ⟨(blockIndex 16), (blockIndex 71), mark16, mark71, template83, [
       (EN.Certificate.SharedKeys.v07034, maskMove238), (EN.Certificate.SharedKeys.v07590,
       maskMove495)]⟩,
     ⟨(blockIndex 16), (blockIndex 72), mark16, mark72, template83, [
       (EN.Certificate.SharedKeys.v07068, maskMove238), (EN.Certificate.SharedKeys.v07619,
       maskMove495)]⟩,
     ⟨(blockIndex 16), (blockIndex 74), mark16, mark74, template83, [
       (EN.Certificate.SharedKeys.v07088, maskMove238), (EN.Certificate.SharedKeys.v07620,
       maskMove496)]⟩,
     ⟨(blockIndex 16), (blockIndex 76), mark16, mark76, template84, [
       (EN.Certificate.SharedKeys.v07152, maskMove241), (EN.Certificate.SharedKeys.v07674,
       maskMove498)]⟩,
     ⟨(blockIndex 16), (blockIndex 77), mark16, mark77, template84, [
       (EN.Certificate.SharedKeys.v07186, maskMove241), (EN.Certificate.SharedKeys.v07703,
       maskMove498)]⟩,
     ⟨(blockIndex 16), (blockIndex 79), mark16, mark79, template84, [
       (EN.Certificate.SharedKeys.v07126, maskMove241), (EN.Certificate.SharedKeys.v07646,
       maskMove498)]⟩,
     ⟨(blockIndex 16), (blockIndex 80), mark16, mark80, template84, [
       (EN.Certificate.SharedKeys.v07206, maskMove241), (EN.Certificate.SharedKeys.v07704,
       maskMove499)]⟩,
     ⟨(blockIndex 16), (blockIndex 82), mark16, mark82, template85, [
       (EN.Certificate.SharedKeys.v07435, maskMove252), (EN.Certificate.SharedKeys.v07838,
       maskMove517)]⟩,
     ⟨(blockIndex 16), (blockIndex 83), mark16, mark83, template85, [
       (EN.Certificate.SharedKeys.v07466, maskMove252), (EN.Certificate.SharedKeys.v07858,
       maskMove517)]⟩,
     ⟨(blockIndex 16), (blockIndex 85), mark16, mark85, template85, [
       (EN.Certificate.SharedKeys.v07435, maskMove253), (EN.Certificate.SharedKeys.v07746,
       maskMove517)]⟩,
     ⟨(blockIndex 16), (blockIndex 86), mark16, mark86, template85, [
       (EN.Certificate.SharedKeys.v07466, maskMove253), (EN.Certificate.SharedKeys.v07819,
       maskMove517)]⟩,
     ⟨(blockIndex 16), (blockIndex 88), mark16, mark88, template86, [
       (EN.Certificate.SharedKeys.v07525, maskMove255), (EN.Certificate.SharedKeys.v08038,
       maskMove523)]⟩,
     ⟨(blockIndex 16), (blockIndex 89), mark16, mark89, template86, [
       (EN.Certificate.SharedKeys.v07556, maskMove255), (EN.Certificate.SharedKeys.v08058,
       maskMove523)]⟩,
     ⟨(blockIndex 16), (blockIndex 91), mark16, mark91, template86, [
       (EN.Certificate.SharedKeys.v07495, maskMove255), (EN.Certificate.SharedKeys.v07908,
       maskMove523)]⟩,
     ⟨(blockIndex 16), (blockIndex 92), mark16, mark92, template86, [
       (EN.Certificate.SharedKeys.v07525, maskMove256), (EN.Certificate.SharedKeys.v07946,
       maskMove523)]⟩,
     ⟨(blockIndex 16), (blockIndex 93), mark16, mark93, template86, [
       (EN.Certificate.SharedKeys.v07556, maskMove256), (EN.Certificate.SharedKeys.v08019,
       maskMove523)]⟩] (by checked_rfl)

end Representatives0768

namespace Representatives0800


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 17), mark17, mark17, template97, [
      (EN.Certificate.SharedKeys.v04130, maskMove91), (EN.Certificate.SharedKeys.v04645,
      maskMove366)]⟩,
     ⟨(blockIndex 17), (blockIndex 18), mark17, mark18, template97, [
       (EN.Certificate.SharedKeys.v04142, maskMove91), (EN.Certificate.SharedKeys.v04656,
       maskMove366)]⟩,
     ⟨(blockIndex 17), (blockIndex 20), mark17, mark20, template97, [
       (EN.Certificate.SharedKeys.v04136, maskMove92), (EN.Certificate.SharedKeys.v04650,
       maskMove368)]⟩,
     ⟨(blockIndex 17), (blockIndex 21), mark17, mark21, template97, [
       (EN.Certificate.SharedKeys.v04148, maskMove92), (EN.Certificate.SharedKeys.v04662,
       maskMove367)]⟩,
     ⟨(blockIndex 17), (blockIndex 22), mark17, mark22, template98, [
       (EN.Certificate.SharedKeys.v00883, maskMove21)]⟩,
     ⟨(blockIndex 17), (blockIndex 23), mark17, mark23, template98, [
       (EN.Certificate.SharedKeys.v00914, maskMove21)]⟩,
     ⟨(blockIndex 17), (blockIndex 25), mark17, mark25, template99, [
       (EN.Certificate.SharedKeys.v00884, maskMove22)]⟩,
     ⟨(blockIndex 17), (blockIndex 26), mark17, mark26, template100, [
       (EN.Certificate.SharedKeys.v04786, maskMove107), (EN.Certificate.SharedKeys.v05583,
       maskMove381)]⟩,
     ⟨(blockIndex 17), (blockIndex 27), mark17, mark27, template99, [
       (EN.Certificate.SharedKeys.v00916, maskMove21)]⟩,
     ⟨(blockIndex 17), (blockIndex 28), mark17, mark28, template100, [
       (EN.Certificate.SharedKeys.v04761, maskMove107), (EN.Certificate.SharedKeys.v05548,
       maskMove381)]⟩,
     ⟨(blockIndex 17), (blockIndex 29), mark17, mark29, template99, [
       (EN.Certificate.SharedKeys.v00915, maskMove22)]⟩,
     ⟨(blockIndex 17), (blockIndex 30), mark17, mark30, template100, [
       (EN.Certificate.SharedKeys.v04799, maskMove107), (EN.Certificate.SharedKeys.v05590,
       maskMove381)]⟩,
     ⟨(blockIndex 17), (blockIndex 31), mark17, mark31, template100, [
       (EN.Certificate.SharedKeys.v04806, maskMove107), (EN.Certificate.SharedKeys.v05611,
       maskMove381)]⟩,
     ⟨(blockIndex 17), (blockIndex 32), mark17, mark32, template101, [
       (EN.Certificate.SharedKeys.v04856, maskMove111), (EN.Certificate.SharedKeys.v05743,
       maskMove383)]⟩,
     ⟨(blockIndex 17), (blockIndex 33), mark17, mark33, template101, [
       (EN.Certificate.SharedKeys.v04861, maskMove112), (EN.Certificate.SharedKeys.v05749,
       maskMove384)]⟩,
     ⟨(blockIndex 17), (blockIndex 34), mark17, mark34, template101, [
       (EN.Certificate.SharedKeys.v04872, maskMove111), (EN.Certificate.SharedKeys.v05755,
       maskMove383)]⟩,
     ⟨(blockIndex 17), (blockIndex 35), mark17, mark35, template101, [
       (EN.Certificate.SharedKeys.v04861, maskMove113), (EN.Certificate.SharedKeys.v05701,
       maskMove383)]⟩,
     ⟨(blockIndex 17), (blockIndex 36), mark17, mark36, template101, [
       (EN.Certificate.SharedKeys.v04884, maskMove111), (EN.Certificate.SharedKeys.v05769,
       maskMove383)]⟩,
     ⟨(blockIndex 17), (blockIndex 37), mark17, mark37, template102, [
       (EN.Certificate.SharedKeys.v05495, maskMove128), (EN.Certificate.SharedKeys.v06659,
       maskMove396)]⟩,
     ⟨(blockIndex 17), (blockIndex 38), mark17, mark38, template102, [
       (EN.Certificate.SharedKeys.v05502, maskMove128), (EN.Certificate.SharedKeys.v06672,
       maskMove396)]⟩,
     ⟨(blockIndex 17), (blockIndex 39), mark17, mark39, template102, [
       (EN.Certificate.SharedKeys.v05516, maskMove128), (EN.Certificate.SharedKeys.v06679,
       maskMove396)]⟩,
     ⟨(blockIndex 17), (blockIndex 40), mark17, mark40, template102, [
       (EN.Certificate.SharedKeys.v05523, maskMove128), (EN.Certificate.SharedKeys.v06686,
       maskMove396)]⟩,
     ⟨(blockIndex 17), (blockIndex 41), mark17, mark41, template102, [
       (EN.Certificate.SharedKeys.v05537, maskMove128), (EN.Certificate.SharedKeys.v06700,
       maskMove396)]⟩,
     ⟨(blockIndex 17), (blockIndex 42), mark17, mark42, template103, [
       (EN.Certificate.SharedKeys.v05691, maskMove130), (EN.Certificate.SharedKeys.v06859,
       maskMove399)]⟩,
     ⟨(blockIndex 17), (blockIndex 43), mark17, mark43, template103, [
       (EN.Certificate.SharedKeys.v05703, maskMove130), (EN.Certificate.SharedKeys.v06872,
       maskMove399)]⟩,
     ⟨(blockIndex 17), (blockIndex 44), mark17, mark44, template103, [
       (EN.Certificate.SharedKeys.v05717, maskMove130), (EN.Certificate.SharedKeys.v06879,
       maskMove399)]⟩,
     ⟨(blockIndex 17), (blockIndex 45), mark17, mark45, template103, [
       (EN.Certificate.SharedKeys.v05696, maskMove131), (EN.Certificate.SharedKeys.v06821,
       maskMove399)]⟩,
     ⟨(blockIndex 17), (blockIndex 46), mark17, mark46, template103, [
       (EN.Certificate.SharedKeys.v05724, maskMove130), (EN.Certificate.SharedKeys.v06886,
       maskMove399)]⟩,
     ⟨(blockIndex 17), (blockIndex 47), mark17, mark47, template103, [
       (EN.Certificate.SharedKeys.v05738, maskMove130), (EN.Certificate.SharedKeys.v06900,
       maskMove399)]⟩,
     ⟨(blockIndex 17), (blockIndex 71), mark17, mark71, template104, [
       (EN.Certificate.SharedKeys.v07218, maskMove239), (EN.Certificate.SharedKeys.v07751,
       maskMove497)]⟩,
     ⟨(blockIndex 17), (blockIndex 72), mark17, mark72, template104, [
       (EN.Certificate.SharedKeys.v07230, maskMove239), (EN.Certificate.SharedKeys.v07758,
       maskMove497)]⟩,
     ⟨(blockIndex 17), (blockIndex 74), mark17, mark74, template104, [
       (EN.Certificate.SharedKeys.v07237, maskMove239), (EN.Certificate.SharedKeys.v07771,
       maskMove497)]⟩] (by checked_rfl)

end Representatives0800

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives0832


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 76), mark17, mark76, template105, [
      (EN.Certificate.SharedKeys.v07328, maskMove242), (EN.Certificate.SharedKeys.v07951,
      maskMove500)]⟩,
     ⟨(blockIndex 17), (blockIndex 77), mark17, mark77, template105, [
       (EN.Certificate.SharedKeys.v07340, maskMove242), (EN.Certificate.SharedKeys.v07958,
       maskMove500)]⟩,
     ⟨(blockIndex 17), (blockIndex 79), mark17, mark79, template105, [
       (EN.Certificate.SharedKeys.v07305, maskMove242), (EN.Certificate.SharedKeys.v07881,
       maskMove500)]⟩,
     ⟨(blockIndex 17), (blockIndex 80), mark17, mark80, template105, [
       (EN.Certificate.SharedKeys.v07347, maskMove242), (EN.Certificate.SharedKeys.v07971,
       maskMove500)]⟩,
     ⟨(blockIndex 17), (blockIndex 82), mark17, mark82, template106, [
       (EN.Certificate.SharedKeys.v07714, maskMove254), (EN.Certificate.SharedKeys.v08070,
       maskMove519)]⟩,
     ⟨(blockIndex 17), (blockIndex 83), mark17, mark83, template106, [
       (EN.Certificate.SharedKeys.v07727, maskMove254), (EN.Certificate.SharedKeys.v08082,
       maskMove519)]⟩,
     ⟨(blockIndex 17), (blockIndex 85), mark17, mark85, template106, [
       (EN.Certificate.SharedKeys.v07733, maskMove254), (EN.Certificate.SharedKeys.v08088,
       maskMove519)]⟩,
     ⟨(blockIndex 17), (blockIndex 86), mark17, mark86, template106, [
       (EN.Certificate.SharedKeys.v07740, maskMove254), (EN.Certificate.SharedKeys.v08098,
       maskMove519)]⟩,
     ⟨(blockIndex 17), (blockIndex 88), mark17, mark88, template107, [
       (EN.Certificate.SharedKeys.v07914, maskMove257), (EN.Certificate.SharedKeys.v08160,
       maskMove525)]⟩,
     ⟨(blockIndex 17), (blockIndex 89), mark17, mark89, template107, [
       (EN.Certificate.SharedKeys.v07927, maskMove257), (EN.Certificate.SharedKeys.v08172,
       maskMove525)]⟩,
     ⟨(blockIndex 17), (blockIndex 91), mark17, mark91, template107, [
       (EN.Certificate.SharedKeys.v07876, maskMove257), (EN.Certificate.SharedKeys.v08144,
       maskMove525)]⟩,
     ⟨(blockIndex 17), (blockIndex 92), mark17, mark92, template107, [
       (EN.Certificate.SharedKeys.v07933, maskMove257), (EN.Certificate.SharedKeys.v08178,
       maskMove525)]⟩,
     ⟨(blockIndex 17), (blockIndex 93), mark17, mark93, template107, [
       (EN.Certificate.SharedKeys.v07940, maskMove257), (EN.Certificate.SharedKeys.v08188,
       maskMove525)]⟩,
     ⟨(blockIndex 18), (blockIndex 18), mark18, mark18, template97, [
       (EN.Certificate.SharedKeys.v04184, maskMove91), (EN.Certificate.SharedKeys.v04672,
       maskMove370)]⟩,
     ⟨(blockIndex 18), (blockIndex 19), mark18, mark19, template97, [
       (EN.Certificate.SharedKeys.v04189, maskMove91), (EN.Certificate.SharedKeys.v04676,
       maskMove370)]⟩,
     ⟨(blockIndex 18), (blockIndex 20), mark18, mark20, template97, [
       (EN.Certificate.SharedKeys.v04166, maskMove92), (EN.Certificate.SharedKeys.v04655,
       maskMove370)]⟩,
     ⟨(blockIndex 18), (blockIndex 21), mark18, mark21, template97, [
       (EN.Certificate.SharedKeys.v04196, maskMove92), (EN.Certificate.SharedKeys.v04682,
       maskMove368)]⟩,
     ⟨(blockIndex 18), (blockIndex 22), mark18, mark22, template98, [
       (EN.Certificate.SharedKeys.v00914, maskMove21)]⟩,
     ⟨(blockIndex 18), (blockIndex 23), mark18, mark23, template98, [
       (EN.Certificate.SharedKeys.v00947, maskMove23)]⟩,
     ⟨(blockIndex 18), (blockIndex 24), mark18, mark24, template98, [
       (EN.Certificate.SharedKeys.v00961, maskMove23)]⟩,
     ⟨(blockIndex 18), (blockIndex 25), mark18, mark25, template99, [
       (EN.Certificate.SharedKeys.v00916, maskMove21)]⟩,
     ⟨(blockIndex 18), (blockIndex 26), mark18, mark26, template100, [
       (EN.Certificate.SharedKeys.v04761, maskMove107), (EN.Certificate.SharedKeys.v05548,
       maskMove381)]⟩,
     ⟨(blockIndex 18), (blockIndex 27), mark18, mark27, template99, [
       (EN.Certificate.SharedKeys.v00949, maskMove23)]⟩,
     ⟨(blockIndex 18), (blockIndex 28), mark18, mark28, template100, [
       (EN.Certificate.SharedKeys.v04754, maskMove108), (EN.Certificate.SharedKeys.v05541,
       maskMove381)]⟩,
     ⟨(blockIndex 18), (blockIndex 29), mark18, mark29, template99, [
       (EN.Certificate.SharedKeys.v00962, maskMove24)]⟩,
     ⟨(blockIndex 18), (blockIndex 30), mark18, mark30, template100, [
       (EN.Certificate.SharedKeys.v04767, maskMove108), (EN.Certificate.SharedKeys.v05555,
       maskMove381)]⟩,
     ⟨(blockIndex 18), (blockIndex 31), mark18, mark31, template100, [
       (EN.Certificate.SharedKeys.v04773, maskMove108), (EN.Certificate.SharedKeys.v05576,
       maskMove381)]⟩,
     ⟨(blockIndex 18), (blockIndex 32), mark18, mark32, template101, [
       (EN.Certificate.SharedKeys.v04861, maskMove112), (EN.Certificate.SharedKeys.v05749,
       maskMove384)]⟩,
     ⟨(blockIndex 18), (blockIndex 33), mark18, mark33, template101, [
       (EN.Certificate.SharedKeys.v04855, maskMove114), (EN.Certificate.SharedKeys.v05742,
       maskMove384)]⟩,
     ⟨(blockIndex 18), (blockIndex 34), mark18, mark34, template101, [
       (EN.Certificate.SharedKeys.v04871, maskMove114), (EN.Certificate.SharedKeys.v05754,
       maskMove384)]⟩,
     ⟨(blockIndex 18), (blockIndex 35), mark18, mark35, template101, [
       (EN.Certificate.SharedKeys.v04866, maskMove114), (EN.Certificate.SharedKeys.v05708,
       maskMove383)]⟩,
     ⟨(blockIndex 18), (blockIndex 36), mark18, mark36, template101, [
       (EN.Certificate.SharedKeys.v04877, maskMove114), (EN.Certificate.SharedKeys.v05775,
       maskMove384)]⟩] (by checked_rfl)

end Representatives0832

namespace Representatives0864


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 37), mark18, mark37, template102, [
      (EN.Certificate.SharedKeys.v05502, maskMove128), (EN.Certificate.SharedKeys.v06672,
      maskMove396)]⟩,
     ⟨(blockIndex 18), (blockIndex 38), mark18, mark38, template102, [
       (EN.Certificate.SharedKeys.v05544, maskMove128), (EN.Certificate.SharedKeys.v06713,
       maskMove397)]⟩,
     ⟨(blockIndex 18), (blockIndex 39), mark18, mark39, template102, [
       (EN.Certificate.SharedKeys.v05558, maskMove128), (EN.Certificate.SharedKeys.v06719,
       maskMove397)]⟩,
     ⟨(blockIndex 18), (blockIndex 40), mark18, mark40, template102, [
       (EN.Certificate.SharedKeys.v05565, maskMove128), (EN.Certificate.SharedKeys.v06726,
       maskMove396)]⟩,
     ⟨(blockIndex 18), (blockIndex 41), mark18, mark41, template102, [
       (EN.Certificate.SharedKeys.v05579, maskMove128), (EN.Certificate.SharedKeys.v06732,
       maskMove397)]⟩,
     ⟨(blockIndex 18), (blockIndex 42), mark18, mark42, template103, [
       (EN.Certificate.SharedKeys.v05703, maskMove130), (EN.Certificate.SharedKeys.v06872,
       maskMove399)]⟩,
     ⟨(blockIndex 18), (blockIndex 43), mark18, mark43, template103, [
       (EN.Certificate.SharedKeys.v05745, maskMove130), (EN.Certificate.SharedKeys.v06913,
       maskMove400)]⟩,
     ⟨(blockIndex 18), (blockIndex 44), mark18, mark44, template103, [
       (EN.Certificate.SharedKeys.v05757, maskMove130), (EN.Certificate.SharedKeys.v06919,
       maskMove400)]⟩,
     ⟨(blockIndex 18), (blockIndex 45), mark18, mark45, template103, [
       (EN.Certificate.SharedKeys.v05709, maskMove131), (EN.Certificate.SharedKeys.v06827,
       maskMove400)]⟩,
     ⟨(blockIndex 18), (blockIndex 46), mark18, mark46, template103, [
       (EN.Certificate.SharedKeys.v05764, maskMove130), (EN.Certificate.SharedKeys.v06926,
       maskMove399)]⟩,
     ⟨(blockIndex 18), (blockIndex 47), mark18, mark47, template103, [
       (EN.Certificate.SharedKeys.v05778, maskMove130), (EN.Certificate.SharedKeys.v06932,
       maskMove400)]⟩,
     ⟨(blockIndex 18), (blockIndex 48), mark18, mark48, template108, [
       (EN.Certificate.SharedKeys.v00915, maskMove21)]⟩,
     ⟨(blockIndex 18), (blockIndex 49), mark18, mark49, template109, [
       (EN.Certificate.SharedKeys.v04799, maskMove171), (EN.Certificate.SharedKeys.v05590,
       maskMove437)]⟩,
     ⟨(blockIndex 18), (blockIndex 50), mark18, mark50, template108, [
       (EN.Certificate.SharedKeys.v00948, maskMove23)]⟩,
     ⟨(blockIndex 18), (blockIndex 51), mark18, mark51, template109, [
       (EN.Certificate.SharedKeys.v04819, maskMove172), (EN.Certificate.SharedKeys.v05618,
       maskMove437)]⟩,
     ⟨(blockIndex 18), (blockIndex 52), mark18, mark52, template108, [
       (EN.Certificate.SharedKeys.v00962, maskMove23)]⟩,
     ⟨(blockIndex 18), (blockIndex 53), mark18, mark53, template109, [
       (EN.Certificate.SharedKeys.v04767, maskMove172), (EN.Certificate.SharedKeys.v05555,
       maskMove437)]⟩,
     ⟨(blockIndex 18), (blockIndex 54), mark18, mark54, template109, [
       (EN.Certificate.SharedKeys.v04825, maskMove172), (EN.Certificate.SharedKeys.v05639,
       maskMove437)]⟩,
     ⟨(blockIndex 18), (blockIndex 55), mark18, mark55, template110, [
       (EN.Certificate.SharedKeys.v04872, maskMove175), (EN.Certificate.SharedKeys.v05755,
       maskMove439)]⟩,
     ⟨(blockIndex 18), (blockIndex 56), mark18, mark56, template110, [
       (EN.Certificate.SharedKeys.v04888, maskMove178), (EN.Certificate.SharedKeys.v05782,
       maskMove440)]⟩,
     ⟨(blockIndex 18), (blockIndex 57), mark18, mark57, template110, [
       (EN.Certificate.SharedKeys.v04871, maskMove176), (EN.Certificate.SharedKeys.v05754,
       maskMove440)]⟩,
     ⟨(blockIndex 18), (blockIndex 58), mark18, mark58, template110, [
       (EN.Certificate.SharedKeys.v04871, maskMove177), (EN.Certificate.SharedKeys.v05715,
       maskMove439)]⟩,
     ⟨(blockIndex 18), (blockIndex 59), mark18, mark59, template110, [
       (EN.Certificate.SharedKeys.v04893, maskMove176), (EN.Certificate.SharedKeys.v05793,
       maskMove439)]⟩,
     ⟨(blockIndex 18), (blockIndex 60), mark18, mark60, template111, [
       (EN.Certificate.SharedKeys.v05516, maskMove185), (EN.Certificate.SharedKeys.v06679,
       maskMove448)]⟩,
     ⟨(blockIndex 18), (blockIndex 61), mark18, mark61, template111, [
       (EN.Certificate.SharedKeys.v05621, maskMove185), (EN.Certificate.SharedKeys.v06744,
       maskMove449)]⟩,
     ⟨(blockIndex 18), (blockIndex 62), mark18, mark62, template111, [
       (EN.Certificate.SharedKeys.v05558, maskMove185), (EN.Certificate.SharedKeys.v06719,
       maskMove449)]⟩,
     ⟨(blockIndex 18), (blockIndex 63), mark18, mark63, template111, [
       (EN.Certificate.SharedKeys.v05628, maskMove185), (EN.Certificate.SharedKeys.v06751,
       maskMove448)]⟩,
     ⟨(blockIndex 18), (blockIndex 64), mark18, mark64, template111, [
       (EN.Certificate.SharedKeys.v05642, maskMove185), (EN.Certificate.SharedKeys.v06757,
       maskMove449)]⟩,
     ⟨(blockIndex 18), (blockIndex 65), mark18, mark65, template112, [
       (EN.Certificate.SharedKeys.v05717, maskMove187), (EN.Certificate.SharedKeys.v06879,
       maskMove451)]⟩,
     ⟨(blockIndex 18), (blockIndex 66), mark18, mark66, template112, [
       (EN.Certificate.SharedKeys.v05783, maskMove188), (EN.Certificate.SharedKeys.v06944,
       maskMove452)]⟩,
     ⟨(blockIndex 18), (blockIndex 67), mark18, mark67, template112, [
       (EN.Certificate.SharedKeys.v05757, maskMove187), (EN.Certificate.SharedKeys.v06919,
       maskMove452)]⟩,
     ⟨(blockIndex 18), (blockIndex 68), mark18, mark68, template112, [
       (EN.Certificate.SharedKeys.v05716, maskMove188), (EN.Certificate.SharedKeys.v06833,
       maskMove452)]⟩] (by checked_rfl)

end Representatives0864

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives0896


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 69), mark18, mark69, template112, [
      (EN.Certificate.SharedKeys.v05788, maskMove188), (EN.Certificate.SharedKeys.v06951,
      maskMove451)]⟩,
     ⟨(blockIndex 18), (blockIndex 70), mark18, mark70, template112, [
       (EN.Certificate.SharedKeys.v05794, maskMove188), (EN.Certificate.SharedKeys.v06957,
       maskMove452)]⟩,
     ⟨(blockIndex 18), (blockIndex 71), mark18, mark71, template104, [
       (EN.Certificate.SharedKeys.v07230, maskMove239), (EN.Certificate.SharedKeys.v07758,
       maskMove497)]⟩,
     ⟨(blockIndex 18), (blockIndex 72), mark18, mark72, template104, [
       (EN.Certificate.SharedKeys.v07249, maskMove240), (EN.Certificate.SharedKeys.v07784,
       maskMove497)]⟩,
     ⟨(blockIndex 18), (blockIndex 73), mark18, mark73, template104, [
       (EN.Certificate.SharedKeys.v07254, maskMove240), (EN.Certificate.SharedKeys.v07790,
       maskMove497)]⟩,
     ⟨(blockIndex 18), (blockIndex 74), mark18, mark74, template104, [
       (EN.Certificate.SharedKeys.v07260, maskMove240), (EN.Certificate.SharedKeys.v07804,
       maskMove497)]⟩,
     ⟨(blockIndex 18), (blockIndex 75), mark18, mark75, template104, [
       (EN.Certificate.SharedKeys.v07266, maskMove240), (EN.Certificate.SharedKeys.v07811,
       maskMove497)]⟩,
     ⟨(blockIndex 18), (blockIndex 76), mark18, mark76, template105, [
       (EN.Certificate.SharedKeys.v07340, maskMove242), (EN.Certificate.SharedKeys.v07958,
       maskMove500)]⟩,
     ⟨(blockIndex 18), (blockIndex 77), mark18, mark77, template105, [
       (EN.Certificate.SharedKeys.v07359, maskMove243), (EN.Certificate.SharedKeys.v07984,
       maskMove500)]⟩,
     ⟨(blockIndex 18), (blockIndex 78), mark18, mark78, template105, [
       (EN.Certificate.SharedKeys.v07364, maskMove243), (EN.Certificate.SharedKeys.v07990,
       maskMove500)]⟩,
     ⟨(blockIndex 18), (blockIndex 79), mark18, mark79, template105, [
       (EN.Certificate.SharedKeys.v07311, maskMove243), (EN.Certificate.SharedKeys.v07888,
       maskMove500)]⟩,
     ⟨(blockIndex 18), (blockIndex 80), mark18, mark80, template105, [
       (EN.Certificate.SharedKeys.v07370, maskMove243), (EN.Certificate.SharedKeys.v08004,
       maskMove500)]⟩,
     ⟨(blockIndex 18), (blockIndex 81), mark18, mark81, template105, [
       (EN.Certificate.SharedKeys.v07376, maskMove243), (EN.Certificate.SharedKeys.v08011,
       maskMove500)]⟩,
     ⟨(blockIndex 18), (blockIndex 82), mark18, mark82, template106, [
       (EN.Certificate.SharedKeys.v07727, maskMove254), (EN.Certificate.SharedKeys.v08082,
       maskMove519)]⟩,
     ⟨(blockIndex 18), (blockIndex 83), mark18, mark83, template106, [
       (EN.Certificate.SharedKeys.v07785, maskMove254), (EN.Certificate.SharedKeys.v08110,
       maskMove520)]⟩,
     ⟨(blockIndex 18), (blockIndex 84), mark18, mark84, template106, [
       (EN.Certificate.SharedKeys.v07791, maskMove254), (EN.Certificate.SharedKeys.v08115,
       maskMove520)]⟩,
     ⟨(blockIndex 18), (blockIndex 85), mark18, mark85, template106, [
       (EN.Certificate.SharedKeys.v07798, maskMove254), (EN.Certificate.SharedKeys.v08098,
       maskMove521)]⟩,
     ⟨(blockIndex 18), (blockIndex 86), mark18, mark86, template106, [
       (EN.Certificate.SharedKeys.v07805, maskMove254), (EN.Certificate.SharedKeys.v08121,
       maskMove520)]⟩,
     ⟨(blockIndex 18), (blockIndex 87), mark18, mark87, template106, [
       (EN.Certificate.SharedKeys.v07812, maskMove254), (EN.Certificate.SharedKeys.v08125,
       maskMove520)]⟩,
     ⟨(blockIndex 18), (blockIndex 88), mark18, mark88, template107, [
       (EN.Certificate.SharedKeys.v07927, maskMove257), (EN.Certificate.SharedKeys.v08172,
       maskMove525)]⟩,
     ⟨(blockIndex 18), (blockIndex 89), mark18, mark89, template107, [
       (EN.Certificate.SharedKeys.v07985, maskMove257), (EN.Certificate.SharedKeys.v08200,
       maskMove526)]⟩,
     ⟨(blockIndex 18), (blockIndex 90), mark18, mark90, template107, [
       (EN.Certificate.SharedKeys.v07991, maskMove257), (EN.Certificate.SharedKeys.v08205,
       maskMove526)]⟩,
     ⟨(blockIndex 18), (blockIndex 91), mark18, mark91, template107, [
       (EN.Certificate.SharedKeys.v07889, maskMove257), (EN.Certificate.SharedKeys.v08150,
       maskMove526)]⟩,
     ⟨(blockIndex 18), (blockIndex 92), mark18, mark92, template107, [
       (EN.Certificate.SharedKeys.v07998, maskMove257), (EN.Certificate.SharedKeys.v08188,
       maskMove527)]⟩,
     ⟨(blockIndex 18), (blockIndex 93), mark18, mark93, template107, [
       (EN.Certificate.SharedKeys.v08005, maskMove257), (EN.Certificate.SharedKeys.v08211,
       maskMove526)]⟩,
     ⟨(blockIndex 18), (blockIndex 94), mark18, mark94, template107, [
       (EN.Certificate.SharedKeys.v08012, maskMove257), (EN.Certificate.SharedKeys.v08215,
       maskMove526)]⟩,
     ⟨(blockIndex 20), (blockIndex 20), mark20, mark20, template97, [
       (EN.Certificate.SharedKeys.v04159, maskMove91), (EN.Certificate.SharedKeys.v04649,
       maskMove370)]⟩,
     ⟨(blockIndex 20), (blockIndex 21), mark20, mark21, template97, [
       (EN.Certificate.SharedKeys.v04178, maskMove91), (EN.Certificate.SharedKeys.v04666,
       maskMove369)]⟩,
     ⟨(blockIndex 20), (blockIndex 22), mark20, mark22, template98, [
       (EN.Certificate.SharedKeys.v00896, maskMove23)]⟩,
     ⟨(blockIndex 20), (blockIndex 23), mark20, mark23, template98, [
       (EN.Certificate.SharedKeys.v00910, maskMove23)]⟩,
     ⟨(blockIndex 20), (blockIndex 25), mark20, mark25, template99, [
       (EN.Certificate.SharedKeys.v00897, maskMove24)]⟩,
     ⟨(blockIndex 20), (blockIndex 26), mark20, mark26, template100, [
       (EN.Certificate.SharedKeys.v04792, maskMove108), (EN.Certificate.SharedKeys.v05506,
       maskMove381)]⟩] (by checked_rfl)

end Representatives0896

namespace Representatives0928


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 27), mark20, mark27, template99, [
      (EN.Certificate.SharedKeys.v00912, maskMove23)]⟩,
     ⟨(blockIndex 20), (blockIndex 28), mark20, mark28, template100, [
       (EN.Certificate.SharedKeys.v04760, maskMove108), (EN.Certificate.SharedKeys.v05499,
       maskMove381)]⟩,
     ⟨(blockIndex 20), (blockIndex 29), mark20, mark29, template99, [
       (EN.Certificate.SharedKeys.v00911, maskMove24)]⟩,
     ⟨(blockIndex 20), (blockIndex 30), mark20, mark30, template100, [
       (EN.Certificate.SharedKeys.v04798, maskMove108), (EN.Certificate.SharedKeys.v05513,
       maskMove381)]⟩,
     ⟨(blockIndex 20), (blockIndex 31), mark20, mark31, template100, [
       (EN.Certificate.SharedKeys.v04805, maskMove108), (EN.Certificate.SharedKeys.v05534,
       maskMove381)]⟩,
     ⟨(blockIndex 20), (blockIndex 32), mark20, mark32, template101, [
       (EN.Certificate.SharedKeys.v04865, maskMove116), (EN.Certificate.SharedKeys.v05707,
       maskMove384)]⟩,
     ⟨(blockIndex 20), (blockIndex 33), mark20, mark33, template101, [
       (EN.Certificate.SharedKeys.v04860, maskMove116), (EN.Certificate.SharedKeys.v05700,
       maskMove384)]⟩,
     ⟨(blockIndex 20), (blockIndex 34), mark20, mark34, template101, [
       (EN.Certificate.SharedKeys.v04870, maskMove116), (EN.Certificate.SharedKeys.v05714,
       maskMove384)]⟩,
     ⟨(blockIndex 20), (blockIndex 35), mark20, mark35, template101, [
       (EN.Certificate.SharedKeys.v04860, maskMove117), (EN.Certificate.SharedKeys.v05695,
       maskMove384)]⟩,
     ⟨(blockIndex 20), (blockIndex 36), mark20, mark36, template101, [
       (EN.Certificate.SharedKeys.v04882, maskMove116), (EN.Certificate.SharedKeys.v05735,
       maskMove384)]⟩,
     ⟨(blockIndex 20), (blockIndex 37), mark20, mark37, template102, [
       (EN.Certificate.SharedKeys.v05509, maskMove128), (EN.Certificate.SharedKeys.v06665,
       maskMove397)]⟩,
     ⟨(blockIndex 20), (blockIndex 38), mark20, mark38, template102, [
       (EN.Certificate.SharedKeys.v05551, maskMove128), (EN.Certificate.SharedKeys.v06671,
       maskMove397)]⟩,
     ⟨(blockIndex 20), (blockIndex 39), mark20, mark39, template102, [
       (EN.Certificate.SharedKeys.v05593, maskMove128), (EN.Certificate.SharedKeys.v06678,
       maskMove397)]⟩,
     ⟨(blockIndex 20), (blockIndex 40), mark20, mark40, template102, [
       (EN.Certificate.SharedKeys.v05600, maskMove128), (EN.Certificate.SharedKeys.v06692,
       maskMove397)]⟩,
     ⟨(blockIndex 20), (blockIndex 41), mark20, mark41, template102, [
       (EN.Certificate.SharedKeys.v05614, maskMove128), (EN.Certificate.SharedKeys.v06699,
       maskMove397)]⟩,
     ⟨(blockIndex 20), (blockIndex 42), mark20, mark42, template103, [
       (EN.Certificate.SharedKeys.v05710, maskMove130), (EN.Certificate.SharedKeys.v06865,
       maskMove400)]⟩,
     ⟨(blockIndex 20), (blockIndex 43), mark20, mark43, template103, [
       (EN.Certificate.SharedKeys.v05750, maskMove131), (EN.Certificate.SharedKeys.v06871,
       maskMove400)]⟩,
     ⟨(blockIndex 20), (blockIndex 44), mark20, mark44, template103, [
       (EN.Certificate.SharedKeys.v05756, maskMove131), (EN.Certificate.SharedKeys.v06878,
       maskMove400)]⟩,
     ⟨(blockIndex 20), (blockIndex 45), mark20, mark45, template103, [
       (EN.Certificate.SharedKeys.v05702, maskMove131), (EN.Certificate.SharedKeys.v06820,
       maskMove400)]⟩,
     ⟨(blockIndex 20), (blockIndex 46), mark20, mark46, template103, [
       (EN.Certificate.SharedKeys.v05763, maskMove131), (EN.Certificate.SharedKeys.v06892,
       maskMove400)]⟩,
     ⟨(blockIndex 20), (blockIndex 47), mark20, mark47, template103, [
       (EN.Certificate.SharedKeys.v05770, maskMove131), (EN.Certificate.SharedKeys.v06899,
       maskMove400)]⟩,
     ⟨(blockIndex 20), (blockIndex 71), mark20, mark71, template104, [
       (EN.Certificate.SharedKeys.v07223, maskMove240), (EN.Certificate.SharedKeys.v07719,
       maskMove497)]⟩,
     ⟨(blockIndex 20), (blockIndex 72), mark20, mark72, template104, [
       (EN.Certificate.SharedKeys.v07229, maskMove240), (EN.Certificate.SharedKeys.v07726,
       maskMove497)]⟩,
     ⟨(blockIndex 20), (blockIndex 74), mark20, mark74, template104, [
       (EN.Certificate.SharedKeys.v07236, maskMove240), (EN.Certificate.SharedKeys.v07739,
       maskMove497)]⟩,
     ⟨(blockIndex 20), (blockIndex 76), mark20, mark76, template105, [
       (EN.Certificate.SharedKeys.v07333, maskMove243), (EN.Certificate.SharedKeys.v07919,
       maskMove500)]⟩,
     ⟨(blockIndex 20), (blockIndex 77), mark20, mark77, template105, [
       (EN.Certificate.SharedKeys.v07339, maskMove243), (EN.Certificate.SharedKeys.v07926,
       maskMove500)]⟩,
     ⟨(blockIndex 20), (blockIndex 79), mark20, mark79, template105, [
       (EN.Certificate.SharedKeys.v07304, maskMove243), (EN.Certificate.SharedKeys.v07875,
       maskMove500)]⟩,
     ⟨(blockIndex 20), (blockIndex 80), mark20, mark80, template105, [
       (EN.Certificate.SharedKeys.v07346, maskMove243), (EN.Certificate.SharedKeys.v07939,
       maskMove500)]⟩,
     ⟨(blockIndex 20), (blockIndex 82), mark20, mark82, template106, [
       (EN.Certificate.SharedKeys.v07720, maskMove254), (EN.Certificate.SharedKeys.v08075,
       maskMove520)]⟩,
     ⟨(blockIndex 20), (blockIndex 83), mark20, mark83, template106, [
       (EN.Certificate.SharedKeys.v07759, maskMove254), (EN.Certificate.SharedKeys.v08081,
       maskMove520)]⟩,
     ⟨(blockIndex 20), (blockIndex 85), mark20, mark85, template106, [
       (EN.Certificate.SharedKeys.v07765, maskMove254), (EN.Certificate.SharedKeys.v08092,
       maskMove520)]⟩,
     ⟨(blockIndex 20), (blockIndex 86), mark20, mark86, template106, [
       (EN.Certificate.SharedKeys.v07772, maskMove254), (EN.Certificate.SharedKeys.v08097,
       maskMove520)]⟩] (by checked_rfl)

end Representatives0928

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives0960


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 88), mark20, mark88, template107, [
      (EN.Certificate.SharedKeys.v07920, maskMove257), (EN.Certificate.SharedKeys.v08165,
      maskMove526)]⟩,
     ⟨(blockIndex 20), (blockIndex 89), mark20, mark89, template107, [
       (EN.Certificate.SharedKeys.v07959, maskMove257), (EN.Certificate.SharedKeys.v08171,
       maskMove526)]⟩,
     ⟨(blockIndex 20), (blockIndex 91), mark20, mark91, template107, [
       (EN.Certificate.SharedKeys.v07882, maskMove257), (EN.Certificate.SharedKeys.v08143,
       maskMove526)]⟩,
     ⟨(blockIndex 20), (blockIndex 92), mark20, mark92, template107, [
       (EN.Certificate.SharedKeys.v07965, maskMove257), (EN.Certificate.SharedKeys.v08182,
       maskMove526)]⟩,
     ⟨(blockIndex 20), (blockIndex 93), mark20, mark93, template107, [
       (EN.Certificate.SharedKeys.v07972, maskMove257), (EN.Certificate.SharedKeys.v08187,
       maskMove526)]⟩,
     ⟨(blockIndex 21), (blockIndex 21), mark21, mark21, template97, [
       (EN.Certificate.SharedKeys.v04207, maskMove91), (EN.Certificate.SharedKeys.v04692,
       maskMove366)]⟩,
     ⟨(blockIndex 21), (blockIndex 22), mark21, mark22, template98, [
       (EN.Certificate.SharedKeys.v00932, maskMove21)]⟩,
     ⟨(blockIndex 21), (blockIndex 23), mark21, mark23, template98, [
       (EN.Certificate.SharedKeys.v00975, maskMove23)]⟩,
     ⟨(blockIndex 21), (blockIndex 25), mark21, mark25, template99, [
       (EN.Certificate.SharedKeys.v00933, maskMove22)]⟩,
     ⟨(blockIndex 21), (blockIndex 26), mark21, mark26, template100, [
       (EN.Certificate.SharedKeys.v04813, maskMove107), (EN.Certificate.SharedKeys.v05604,
       maskMove381)]⟩,
     ⟨(blockIndex 21), (blockIndex 27), mark21, mark27, template99, [
       (EN.Certificate.SharedKeys.v00977, maskMove23)]⟩,
     ⟨(blockIndex 21), (blockIndex 28), mark21, mark28, template100, [
       (EN.Certificate.SharedKeys.v04779, maskMove108), (EN.Certificate.SharedKeys.v05569,
       maskMove381)]⟩,
     ⟨(blockIndex 21), (blockIndex 29), mark21, mark29, template99, [
       (EN.Certificate.SharedKeys.v00976, maskMove24)]⟩,
     ⟨(blockIndex 21), (blockIndex 30), mark21, mark30, template100, [
       (EN.Certificate.SharedKeys.v04831, maskMove108), (EN.Certificate.SharedKeys.v05632,
       maskMove381)]⟩,
     ⟨(blockIndex 21), (blockIndex 31), mark21, mark31, template100, [
       (EN.Certificate.SharedKeys.v04843, maskMove108), (EN.Certificate.SharedKeys.v05674,
       maskMove381)]⟩,
     ⟨(blockIndex 21), (blockIndex 32), mark21, mark32, template101, [
       (EN.Certificate.SharedKeys.v04878, maskMove111), (EN.Certificate.SharedKeys.v05776,
       maskMove383)]⟩,
     ⟨(blockIndex 21), (blockIndex 33), mark21, mark33, template101, [
       (EN.Certificate.SharedKeys.v04883, maskMove114), (EN.Certificate.SharedKeys.v05768,
       maskMove384)]⟩,
     ⟨(blockIndex 21), (blockIndex 34), mark21, mark34, template101, [
       (EN.Certificate.SharedKeys.v04892, maskMove116), (EN.Certificate.SharedKeys.v05792,
       maskMove384)]⟩,
     ⟨(blockIndex 21), (blockIndex 35), mark21, mark35, template101, [
       (EN.Certificate.SharedKeys.v04883, maskMove115), (EN.Certificate.SharedKeys.v05736,
       maskMove383)]⟩,
     ⟨(blockIndex 21), (blockIndex 36), mark21, mark36, template101, [
       (EN.Certificate.SharedKeys.v04902, maskMove116), (EN.Certificate.SharedKeys.v05818,
       maskMove384)]⟩,
     ⟨(blockIndex 21), (blockIndex 37), mark21, mark37, template102, [
       (EN.Certificate.SharedKeys.v05530, maskMove128), (EN.Certificate.SharedKeys.v06707,
       maskMove396)]⟩,
     ⟨(blockIndex 21), (blockIndex 38), mark21, mark38, template102, [
       (EN.Certificate.SharedKeys.v05572, maskMove128), (EN.Certificate.SharedKeys.v06738,
       maskMove397)]⟩,
     ⟨(blockIndex 21), (blockIndex 39), mark21, mark39, template102, [
       (EN.Certificate.SharedKeys.v05635, maskMove128), (EN.Certificate.SharedKeys.v06763,
       maskMove397)]⟩,
     ⟨(blockIndex 21), (blockIndex 40), mark21, mark40, template102, [
       (EN.Certificate.SharedKeys.v05656, maskMove128), (EN.Certificate.SharedKeys.v06790,
       maskMove396)]⟩,
     ⟨(blockIndex 21), (blockIndex 41), mark21, mark41, template102, [
       (EN.Certificate.SharedKeys.v05677, maskMove128), (EN.Certificate.SharedKeys.v06802,
       maskMove397)]⟩,
     ⟨(blockIndex 21), (blockIndex 42), mark21, mark42, template103, [
       (EN.Certificate.SharedKeys.v05731, maskMove130), (EN.Certificate.SharedKeys.v06907,
       maskMove399)]⟩,
     ⟨(blockIndex 21), (blockIndex 43), mark21, mark43, template103, [
       (EN.Certificate.SharedKeys.v05771, maskMove130), (EN.Certificate.SharedKeys.v06938,
       maskMove400)]⟩,
     ⟨(blockIndex 21), (blockIndex 44), mark21, mark44, template103, [
       (EN.Certificate.SharedKeys.v05795, maskMove130), (EN.Certificate.SharedKeys.v06963,
       maskMove400)]⟩,
     ⟨(blockIndex 21), (blockIndex 45), mark21, mark45, template103, [
       (EN.Certificate.SharedKeys.v05737, maskMove131), (EN.Certificate.SharedKeys.v06852,
       maskMove400)]⟩,
     ⟨(blockIndex 21), (blockIndex 46), mark21, mark46, template103, [
       (EN.Certificate.SharedKeys.v05807, maskMove130), (EN.Certificate.SharedKeys.v06990,
       maskMove399)]⟩,
     ⟨(blockIndex 21), (blockIndex 47), mark21, mark47, template103, [
       (EN.Certificate.SharedKeys.v05819, maskMove131), (EN.Certificate.SharedKeys.v07002,
       maskMove400)]⟩,
     ⟨(blockIndex 21), (blockIndex 71), mark21, mark71, template104, [
       (EN.Certificate.SharedKeys.v07243, maskMove239), (EN.Certificate.SharedKeys.v07777,
       maskMove497)]⟩] (by checked_rfl)

end Representatives0960

namespace Representatives0992


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 72), mark21, mark72, template104, [
      (EN.Certificate.SharedKeys.v07272, maskMove240), (EN.Certificate.SharedKeys.v07818,
      maskMove497)]⟩,
     ⟨(blockIndex 21), (blockIndex 74), mark21, mark74, template104, [
       (EN.Certificate.SharedKeys.v07289, maskMove240), (EN.Certificate.SharedKeys.v07857,
       maskMove497)]⟩,
     ⟨(blockIndex 21), (blockIndex 76), mark21, mark76, template105, [
       (EN.Certificate.SharedKeys.v07353, maskMove242), (EN.Certificate.SharedKeys.v07977,
       maskMove500)]⟩,
     ⟨(blockIndex 21), (blockIndex 77), mark21, mark77, template105, [
       (EN.Certificate.SharedKeys.v07382, maskMove243), (EN.Certificate.SharedKeys.v08018,
       maskMove500)]⟩,
     ⟨(blockIndex 21), (blockIndex 79), mark21, mark79, template105, [
       (EN.Certificate.SharedKeys.v07322, maskMove243), (EN.Certificate.SharedKeys.v07907,
       maskMove500)]⟩,
     ⟨(blockIndex 21), (blockIndex 80), mark21, mark80, template105, [
       (EN.Certificate.SharedKeys.v07399, maskMove243), (EN.Certificate.SharedKeys.v08057,
       maskMove500)]⟩,
     ⟨(blockIndex 21), (blockIndex 82), mark21, mark82, template106, [
       (EN.Certificate.SharedKeys.v07746, maskMove254), (EN.Certificate.SharedKeys.v08104,
       maskMove519)]⟩,
     ⟨(blockIndex 21), (blockIndex 83), mark21, mark83, template106, [
       (EN.Certificate.SharedKeys.v07819, maskMove254), (EN.Certificate.SharedKeys.v08130,
       maskMove520)]⟩,
     ⟨(blockIndex 21), (blockIndex 85), mark21, mark85, template106, [
       (EN.Certificate.SharedKeys.v07838, maskMove254), (EN.Certificate.SharedKeys.v08104,
       maskMove521)]⟩,
     ⟨(blockIndex 21), (blockIndex 86), mark21, mark86, template106, [
       (EN.Certificate.SharedKeys.v07858, maskMove254), (EN.Certificate.SharedKeys.v08130,
       maskMove522)]⟩,
     ⟨(blockIndex 21), (blockIndex 88), mark21, mark88, template107, [
       (EN.Certificate.SharedKeys.v07946, maskMove257), (EN.Certificate.SharedKeys.v08194,
       maskMove525)]⟩,
     ⟨(blockIndex 21), (blockIndex 89), mark21, mark89, template107, [
       (EN.Certificate.SharedKeys.v08019, maskMove257), (EN.Certificate.SharedKeys.v08220,
       maskMove526)]⟩,
     ⟨(blockIndex 21), (blockIndex 91), mark21, mark91, template107, [
       (EN.Certificate.SharedKeys.v07908, maskMove257), (EN.Certificate.SharedKeys.v08155,
       maskMove526)]⟩,
     ⟨(blockIndex 21), (blockIndex 92), mark21, mark92, template107, [
       (EN.Certificate.SharedKeys.v08038, maskMove257), (EN.Certificate.SharedKeys.v08194,
       maskMove527)]⟩,
     ⟨(blockIndex 21), (blockIndex 93), mark21, mark93, template107, [
       (EN.Certificate.SharedKeys.v08058, maskMove257), (EN.Certificate.SharedKeys.v08220,
       maskMove528)]⟩,
     ⟨(blockIndex 22), (blockIndex 22), mark22, mark22, template113, [
       (EN.Certificate.SharedKeys.v00119, maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 23), mark22, mark23, template113, [
       (EN.Certificate.SharedKeys.v00141, maskMove2)]⟩,
     ⟨(blockIndex 22), (blockIndex 25), mark22, mark25, template114, [
       (EN.Certificate.SharedKeys.v00120, maskMove1)]⟩,
     ⟨(blockIndex 22), (blockIndex 26), mark22, mark26, template115, [
       (EN.Certificate.SharedKeys.v00805, maskMove25)]⟩,
     ⟨(blockIndex 22), (blockIndex 27), mark22, mark27, template114, [
       (EN.Certificate.SharedKeys.v00147, maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 28), mark22, mark28, template115, [
       (EN.Certificate.SharedKeys.v00768, maskMove25)]⟩,
     ⟨(blockIndex 22), (blockIndex 29), mark22, mark29, template114, [
       (EN.Certificate.SharedKeys.v00142, maskMove3)]⟩,
     ⟨(blockIndex 22), (blockIndex 30), mark22, mark30, template115, [
       (EN.Certificate.SharedKeys.v00824, maskMove26)]⟩,
     ⟨(blockIndex 22), (blockIndex 31), mark22, mark31, template115, [
       (EN.Certificate.SharedKeys.v00842, maskMove25)]⟩,
     ⟨(blockIndex 22), (blockIndex 32), mark22, mark32, template116, [
       (EN.Certificate.SharedKeys.v00944, maskMove27)]⟩,
     ⟨(blockIndex 22), (blockIndex 33), mark22, mark33, template116, [
       (EN.Certificate.SharedKeys.v00907, maskMove27)]⟩,
     ⟨(blockIndex 22), (blockIndex 34), mark22, mark34, template116, [
       (EN.Certificate.SharedKeys.v00958, maskMove29)]⟩,
     ⟨(blockIndex 22), (blockIndex 35), mark22, mark35, template116, [
       (EN.Certificate.SharedKeys.v00907, maskMove28)]⟩,
     ⟨(blockIndex 22), (blockIndex 36), mark22, mark36, template116, [
       (EN.Certificate.SharedKeys.v00972, maskMove27)]⟩,
     ⟨(blockIndex 22), (blockIndex 37), mark22, mark37, template117, [
       (EN.Certificate.SharedKeys.v01278, maskMove31)]⟩,
     ⟨(blockIndex 22), (blockIndex 38), mark22, mark38, template117, [
       (EN.Certificate.SharedKeys.v01296, maskMove32)]⟩,
     ⟨(blockIndex 22), (blockIndex 39), mark22, mark39, template117, [
       (EN.Certificate.SharedKeys.v01315, maskMove31)]⟩] (by checked_rfl)

end Representatives0992

end EN.Certificate.ReplayFlagActions.Block312
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives1024


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 40), mark22, mark40, template117, [
      (EN.Certificate.SharedKeys.v01336, maskMove31)]⟩,
     ⟨(blockIndex 22), (blockIndex 41), mark22, mark41, template117, [
       (EN.Certificate.SharedKeys.v01357, maskMove31)]⟩,
     ⟨(blockIndex 22), (blockIndex 42), mark22, mark42, template118, [
       (EN.Certificate.SharedKeys.v01526, maskMove33)]⟩,
     ⟨(blockIndex 22), (blockIndex 43), mark22, mark43, template118, [
       (EN.Certificate.SharedKeys.v01544, maskMove34)]⟩,
     ⟨(blockIndex 22), (blockIndex 44), mark22, mark44, template118, [
       (EN.Certificate.SharedKeys.v01563, maskMove33)]⟩,
     ⟨(blockIndex 22), (blockIndex 45), mark22, mark45, template118, [
       (EN.Certificate.SharedKeys.v01468, maskMove33)]⟩,
     ⟨(blockIndex 22), (blockIndex 46), mark22, mark46, template118, [
       (EN.Certificate.SharedKeys.v01584, maskMove33)]⟩,
     ⟨(blockIndex 22), (blockIndex 47), mark22, mark47, template118, [
       (EN.Certificate.SharedKeys.v01605, maskMove33)]⟩,
     ⟨(blockIndex 22), (blockIndex 71), mark22, mark71, template119, [
       (EN.Certificate.SharedKeys.v01373, maskMove45)]⟩,
     ⟨(blockIndex 22), (blockIndex 72), mark22, mark72, template119, [
       (EN.Certificate.SharedKeys.v01310, maskMove45)]⟩,
     ⟨(blockIndex 22), (blockIndex 74), mark22, mark74, template119, [
       (EN.Certificate.SharedKeys.v01389, maskMove45)]⟩,
     ⟨(blockIndex 22), (blockIndex 76), mark22, mark76, template120, [
       (EN.Certificate.SharedKeys.v01621, maskMove47)]⟩,
     ⟨(blockIndex 22), (blockIndex 77), mark22, mark77, template120, [
       (EN.Certificate.SharedKeys.v01558, maskMove47)]⟩,
     ⟨(blockIndex 22), (blockIndex 79), mark22, mark79, template120, [
       (EN.Certificate.SharedKeys.v01484, maskMove47)]⟩,
     ⟨(blockIndex 22), (blockIndex 80), mark22, mark80, template120, [
       (EN.Certificate.SharedKeys.v01637, maskMove47)]⟩,
     ⟨(blockIndex 22), (blockIndex 82), mark22, mark82, template121, [
       (EN.Certificate.SharedKeys.v01698, maskMove49)]⟩,
     ⟨(blockIndex 22), (blockIndex 83), mark22, mark83, template121, [
       (EN.Certificate.SharedKeys.v01713, maskMove51)]⟩,
     ⟨(blockIndex 22), (blockIndex 85), mark22, mark85, template121, [
       (EN.Certificate.SharedKeys.v01730, maskMove49)]⟩,
     ⟨(blockIndex 22), (blockIndex 86), mark22, mark86, template121, [
       (EN.Certificate.SharedKeys.v01741, maskMove56)]⟩,
     ⟨(blockIndex 22), (blockIndex 88), mark22, mark88, template122, [
       (EN.Certificate.SharedKeys.v01779, maskMove60)]⟩,
     ⟨(blockIndex 22), (blockIndex 89), mark22, mark89, template122, [
       (EN.Certificate.SharedKeys.v01794, maskMove62)]⟩,
     ⟨(blockIndex 22), (blockIndex 91), mark22, mark91, template122, [
       (EN.Certificate.SharedKeys.v01763, maskMove60)]⟩,
     ⟨(blockIndex 22), (blockIndex 92), mark22, mark92, template122, [
       (EN.Certificate.SharedKeys.v01811, maskMove60)]⟩,
     ⟨(blockIndex 22), (blockIndex 93), mark22, mark93, template122, [
       (EN.Certificate.SharedKeys.v01822, maskMove67)]⟩,
     ⟨(blockIndex 23), (blockIndex 23), mark23, mark23, template113, [
       (EN.Certificate.SharedKeys.v00114, maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 24), mark23, mark24, template113, [
       (EN.Certificate.SharedKeys.v00138, maskMove5)]⟩,
     ⟨(blockIndex 23), (blockIndex 25), mark23, mark25, template114, [
       (EN.Certificate.SharedKeys.v00147, maskMove0)]⟩,
     ⟨(blockIndex 23), (blockIndex 26), mark23, mark26, template115, [
       (EN.Certificate.SharedKeys.v00768, maskMove25)]⟩,
     ⟨(blockIndex 23), (blockIndex 27), mark23, mark27, template114, [
       (EN.Certificate.SharedKeys.v00120, maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 28), mark23, mark28, template115, [
       (EN.Certificate.SharedKeys.v00750, maskMove26)]⟩,
     ⟨(blockIndex 23), (blockIndex 29), mark23, mark29, template114, [
       (EN.Certificate.SharedKeys.v00142, maskMove5)]⟩,
     ⟨(blockIndex 23), (blockIndex 30), mark23, mark30, template115, [
       (EN.Certificate.SharedKeys.v00766, maskMove26)]⟩] (by checked_rfl)

end Representatives1024

namespace Representatives1056


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 31), mark23, mark31, template115, [
      (EN.Certificate.SharedKeys.v00787, maskMove26)]⟩,
     ⟨(blockIndex 23), (blockIndex 32), mark23, mark32, template116, [
       (EN.Certificate.SharedKeys.v00907, maskMove27)]⟩,
     ⟨(blockIndex 23), (blockIndex 33), mark23, mark33, template116, [
       (EN.Certificate.SharedKeys.v00877, maskMove29)]⟩,
     ⟨(blockIndex 23), (blockIndex 34), mark23, mark34, template116, [
       (EN.Certificate.SharedKeys.v00905, maskMove29)]⟩,
     ⟨(blockIndex 23), (blockIndex 35), mark23, mark35, template116, [
       (EN.Certificate.SharedKeys.v00893, maskMove29)]⟩,
     ⟨(blockIndex 23), (blockIndex 36), mark23, mark36, template116, [
       (EN.Certificate.SharedKeys.v00926, maskMove29)]⟩,
     ⟨(blockIndex 23), (blockIndex 37), mark23, mark37, template117, [
       (EN.Certificate.SharedKeys.v01296, maskMove32)]⟩,
     ⟨(blockIndex 23), (blockIndex 38), mark23, mark38, template117, [
       (EN.Certificate.SharedKeys.v01275, maskMove32)]⟩,
     ⟨(blockIndex 23), (blockIndex 39), mark23, mark39, template117, [
       (EN.Certificate.SharedKeys.v01312, maskMove32)]⟩,
     ⟨(blockIndex 23), (blockIndex 40), mark23, mark40, template117, [
       (EN.Certificate.SharedKeys.v01354, maskMove32)]⟩,
     ⟨(blockIndex 23), (blockIndex 41), mark23, mark41, template117, [
       (EN.Certificate.SharedKeys.v01333, maskMove32)]⟩,
     ⟨(blockIndex 23), (blockIndex 42), mark23, mark42, template118, [
       (EN.Certificate.SharedKeys.v01544, maskMove34)]⟩,
     ⟨(blockIndex 23), (blockIndex 43), mark23, mark43, template118, [
       (EN.Certificate.SharedKeys.v01523, maskMove34)]⟩,
     ⟨(blockIndex 23), (blockIndex 44), mark23, mark44, template118, [
       (EN.Certificate.SharedKeys.v01560, maskMove34)]⟩,
     ⟨(blockIndex 23), (blockIndex 45), mark23, mark45, template118, [
       (EN.Certificate.SharedKeys.v01465, maskMove34)]⟩,
     ⟨(blockIndex 23), (blockIndex 46), mark23, mark46, template118, [
       (EN.Certificate.SharedKeys.v01602, maskMove34)]⟩,
     ⟨(blockIndex 23), (blockIndex 47), mark23, mark47, template118, [
       (EN.Certificate.SharedKeys.v01581, maskMove34)]⟩,
     ⟨(blockIndex 23), (blockIndex 48), mark23, mark48, template123, [
       (EN.Certificate.SharedKeys.v00142, maskMove2)]⟩,
     ⟨(blockIndex 23), (blockIndex 49), mark23, mark49, template124, [
       (EN.Certificate.SharedKeys.v00824, maskMove36)]⟩,
     ⟨(blockIndex 23), (blockIndex 50), mark23, mark50, template123, [
       (EN.Certificate.SharedKeys.v00117, maskMove2)]⟩,
     ⟨(blockIndex 23), (blockIndex 51), mark23, mark51, template124, [
       (EN.Certificate.SharedKeys.v00803, maskMove36)]⟩,
     ⟨(blockIndex 23), (blockIndex 52), mark23, mark52, template123, [
       (EN.Certificate.SharedKeys.v00142, maskMove4)]⟩,
     ⟨(blockIndex 23), (blockIndex 53), mark23, mark53, template124, [
       (EN.Certificate.SharedKeys.v00766, maskMove36)]⟩,
     ⟨(blockIndex 23), (blockIndex 54), mark23, mark54, template124, [
       (EN.Certificate.SharedKeys.v00840, maskMove36)]⟩,
     ⟨(blockIndex 23), (blockIndex 55), mark23, mark55, template125, [
       (EN.Certificate.SharedKeys.v00958, maskMove39)]⟩,
     ⟨(blockIndex 23), (blockIndex 56), mark23, mark56, template125, [
       (EN.Certificate.SharedKeys.v00942, maskMove39)]⟩,
     ⟨(blockIndex 23), (blockIndex 57), mark23, mark57, template125, [
       (EN.Certificate.SharedKeys.v00905, maskMove39)]⟩,
     ⟨(blockIndex 23), (blockIndex 58), mark23, mark58, template125, [
       (EN.Certificate.SharedKeys.v00905, maskMove40)]⟩,
     ⟨(blockIndex 23), (blockIndex 59), mark23, mark59, template125, [
       (EN.Certificate.SharedKeys.v00970, maskMove39)]⟩,
     ⟨(blockIndex 23), (blockIndex 60), mark23, mark60, template126, [
       (EN.Certificate.SharedKeys.v01315, maskMove41)]⟩,
     ⟨(blockIndex 23), (blockIndex 61), mark23, mark61, template126, [
       (EN.Certificate.SharedKeys.v01375, maskMove42)]⟩,
     ⟨(blockIndex 23), (blockIndex 62), mark23, mark62, template126, [
       (EN.Certificate.SharedKeys.v01312, maskMove42)]⟩] (by checked_rfl)

end Representatives1056

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives1088


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 63), mark23, mark63, template126, [
      (EN.Certificate.SharedKeys.v01394, maskMove41)]⟩,
     ⟨(blockIndex 23), (blockIndex 64), mark23, mark64, template126, [
       (EN.Certificate.SharedKeys.v01391, maskMove42)]⟩,
     ⟨(blockIndex 23), (blockIndex 65), mark23, mark65, template127, [
       (EN.Certificate.SharedKeys.v01563, maskMove43)]⟩,
     ⟨(blockIndex 23), (blockIndex 66), mark23, mark66, template127, [
       (EN.Certificate.SharedKeys.v01623, maskMove44)]⟩,
     ⟨(blockIndex 23), (blockIndex 67), mark23, mark67, template127, [
       (EN.Certificate.SharedKeys.v01560, maskMove44)]⟩,
     ⟨(blockIndex 23), (blockIndex 68), mark23, mark68, template127, [
       (EN.Certificate.SharedKeys.v01486, maskMove44)]⟩,
     ⟨(blockIndex 23), (blockIndex 69), mark23, mark69, template127, [
       (EN.Certificate.SharedKeys.v01642, maskMove43)]⟩,
     ⟨(blockIndex 23), (blockIndex 70), mark23, mark70, template127, [
       (EN.Certificate.SharedKeys.v01639, maskMove44)]⟩,
     ⟨(blockIndex 23), (blockIndex 71), mark23, mark71, template119, [
       (EN.Certificate.SharedKeys.v01310, maskMove45)]⟩,
     ⟨(blockIndex 23), (blockIndex 72), mark23, mark72, template119, [
       (EN.Certificate.SharedKeys.v01273, maskMove45)]⟩,
     ⟨(blockIndex 23), (blockIndex 73), mark23, mark73, template119, [
       (EN.Certificate.SharedKeys.v01294, maskMove45)]⟩,
     ⟨(blockIndex 23), (blockIndex 74), mark23, mark74, template119, [
       (EN.Certificate.SharedKeys.v01331, maskMove45)]⟩,
     ⟨(blockIndex 23), (blockIndex 75), mark23, mark75, template119, [
       (EN.Certificate.SharedKeys.v01352, maskMove45)]⟩,
     ⟨(blockIndex 23), (blockIndex 76), mark23, mark76, template120, [
       (EN.Certificate.SharedKeys.v01558, maskMove47)]⟩,
     ⟨(blockIndex 23), (blockIndex 77), mark23, mark77, template120, [
       (EN.Certificate.SharedKeys.v01521, maskMove47)]⟩,
     ⟨(blockIndex 23), (blockIndex 78), mark23, mark78, template120, [
       (EN.Certificate.SharedKeys.v01542, maskMove47)]⟩,
     ⟨(blockIndex 23), (blockIndex 79), mark23, mark79, template120, [
       (EN.Certificate.SharedKeys.v01463, maskMove47)]⟩,
     ⟨(blockIndex 23), (blockIndex 80), mark23, mark80, template120, [
       (EN.Certificate.SharedKeys.v01579, maskMove47)]⟩,
     ⟨(blockIndex 23), (blockIndex 81), mark23, mark81, template120, [
       (EN.Certificate.SharedKeys.v01600, maskMove47)]⟩,
     ⟨(blockIndex 23), (blockIndex 82), mark23, mark82, template121, [
       (EN.Certificate.SharedKeys.v01713, maskMove51)]⟩,
     ⟨(blockIndex 23), (blockIndex 83), mark23, mark83, template121, [
       (EN.Certificate.SharedKeys.v01695, maskMove53)]⟩,
     ⟨(blockIndex 23), (blockIndex 84), mark23, mark84, template121, [
       (EN.Certificate.SharedKeys.v01711, maskMove54)]⟩,
     ⟨(blockIndex 23), (blockIndex 85), mark23, mark85, template121, [
       (EN.Certificate.SharedKeys.v01741, maskMove51)]⟩,
     ⟨(blockIndex 23), (blockIndex 86), mark23, mark86, template121, [
       (EN.Certificate.SharedKeys.v01727, maskMove53)]⟩,
     ⟨(blockIndex 23), (blockIndex 87), mark23, mark87, template121, [
       (EN.Certificate.SharedKeys.v01739, maskMove53)]⟩,
     ⟨(blockIndex 23), (blockIndex 88), mark23, mark88, template122, [
       (EN.Certificate.SharedKeys.v01794, maskMove62)]⟩,
     ⟨(blockIndex 23), (blockIndex 89), mark23, mark89, template122, [
       (EN.Certificate.SharedKeys.v01776, maskMove64)]⟩,
     ⟨(blockIndex 23), (blockIndex 90), mark23, mark90, template122, [
       (EN.Certificate.SharedKeys.v01792, maskMove65)]⟩,
     ⟨(blockIndex 23), (blockIndex 91), mark23, mark91, template122, [
       (EN.Certificate.SharedKeys.v01760, maskMove64)]⟩,
     ⟨(blockIndex 23), (blockIndex 92), mark23, mark92, template122, [
       (EN.Certificate.SharedKeys.v01822, maskMove62)]⟩,
     ⟨(blockIndex 23), (blockIndex 93), mark23, mark93, template122, [
       (EN.Certificate.SharedKeys.v01808, maskMove64)]⟩,
     ⟨(blockIndex 23), (blockIndex 94), mark23, mark94, template122, [
       (EN.Certificate.SharedKeys.v01820, maskMove64)]⟩] (by checked_rfl)

end Representatives1088

namespace Representatives1120


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 25), mark25, mark25, template128, [
      (EN.Certificate.SharedKeys.v00121, maskMove1)]⟩,
     ⟨(blockIndex 25), (blockIndex 26), mark25, mark26, template129, [
       (EN.Certificate.SharedKeys.v00814, maskMove25)]⟩,
     ⟨(blockIndex 25), (blockIndex 27), mark25, mark27, template128, [
       (EN.Certificate.SharedKeys.v00149, maskMove0)]⟩,
     ⟨(blockIndex 25), (blockIndex 28), mark25, mark28, template129, [
       (EN.Certificate.SharedKeys.v00777, maskMove25)]⟩,
     ⟨(blockIndex 25), (blockIndex 29), mark25, mark29, template128, [
       (EN.Certificate.SharedKeys.v00143, maskMove3)]⟩,
     ⟨(blockIndex 25), (blockIndex 30), mark25, mark30, template129, [
       (EN.Certificate.SharedKeys.v00831, maskMove26)]⟩,
     ⟨(blockIndex 25), (blockIndex 31), mark25, mark31, template129, [
       (EN.Certificate.SharedKeys.v00851, maskMove25)]⟩,
     ⟨(blockIndex 25), (blockIndex 32), mark25, mark32, template130, [
       (EN.Certificate.SharedKeys.v00949, maskMove28)]⟩,
     ⟨(blockIndex 25), (blockIndex 33), mark25, mark33, template130, [
       (EN.Certificate.SharedKeys.v00916, maskMove27)]⟩,
     ⟨(blockIndex 25), (blockIndex 34), mark25, mark34, template130, [
       (EN.Certificate.SharedKeys.v00962, maskMove30)]⟩,
     ⟨(blockIndex 25), (blockIndex 35), mark25, mark35, template130, [
       (EN.Certificate.SharedKeys.v00912, maskMove28)]⟩,
     ⟨(blockIndex 25), (blockIndex 36), mark25, mark36, template130, [
       (EN.Certificate.SharedKeys.v00977, maskMove28)]⟩,
     ⟨(blockIndex 25), (blockIndex 37), mark25, mark37, template131, [
       (EN.Certificate.SharedKeys.v01280, maskMove31)]⟩,
     ⟨(blockIndex 25), (blockIndex 38), mark25, mark38, template131, [
       (EN.Certificate.SharedKeys.v01299, maskMove31)]⟩,
     ⟨(blockIndex 25), (blockIndex 39), mark25, mark39, template131, [
       (EN.Certificate.SharedKeys.v01317, maskMove31)]⟩,
     ⟨(blockIndex 25), (blockIndex 40), mark25, mark40, template131, [
       (EN.Certificate.SharedKeys.v01338, maskMove31)]⟩,
     ⟨(blockIndex 25), (blockIndex 41), mark25, mark41, template131, [
       (EN.Certificate.SharedKeys.v01359, maskMove31)]⟩,
     ⟨(blockIndex 25), (blockIndex 42), mark25, mark42, template132, [
       (EN.Certificate.SharedKeys.v01528, maskMove33)]⟩,
     ⟨(blockIndex 25), (blockIndex 43), mark25, mark43, template132, [
       (EN.Certificate.SharedKeys.v01547, maskMove33)]⟩,
     ⟨(blockIndex 25), (blockIndex 44), mark25, mark44, template132, [
       (EN.Certificate.SharedKeys.v01565, maskMove33)]⟩,
     ⟨(blockIndex 25), (blockIndex 45), mark25, mark45, template132, [
       (EN.Certificate.SharedKeys.v01470, maskMove33)]⟩,
     ⟨(blockIndex 25), (blockIndex 46), mark25, mark46, template132, [
       (EN.Certificate.SharedKeys.v01586, maskMove33)]⟩,
     ⟨(blockIndex 25), (blockIndex 47), mark25, mark47, template132, [
       (EN.Certificate.SharedKeys.v01607, maskMove33)]⟩,
     ⟨(blockIndex 25), (blockIndex 48), mark25, mark48, template133, [
       (EN.Certificate.SharedKeys.v00122, maskMove0)]⟩,
     ⟨(blockIndex 25), (blockIndex 49), mark25, mark49, template134, [
       (EN.Certificate.SharedKeys.v00806, maskMove35)]⟩,
     ⟨(blockIndex 25), (blockIndex 50), mark25, mark50, template133, [
       (EN.Certificate.SharedKeys.v00148, maskMove0)]⟩,
     ⟨(blockIndex 25), (blockIndex 51), mark25, mark51, template134, [
       (EN.Certificate.SharedKeys.v00826, maskMove35)]⟩,
     ⟨(blockIndex 25), (blockIndex 52), mark25, mark52, template133, [
       (EN.Certificate.SharedKeys.v00148, maskMove1)]⟩,
     ⟨(blockIndex 25), (blockIndex 53), mark25, mark53, template134, [
       (EN.Certificate.SharedKeys.v00769, maskMove35)]⟩,
     ⟨(blockIndex 25), (blockIndex 54), mark25, mark54, template134, [
       (EN.Certificate.SharedKeys.v00843, maskMove35)]⟩,
     ⟨(blockIndex 25), (blockIndex 55), mark25, mark55, template135, [
       (EN.Certificate.SharedKeys.v00945, maskMove37)]⟩,
     ⟨(blockIndex 25), (blockIndex 56), mark25, mark56, template135, [
       (EN.Certificate.SharedKeys.v00960, maskMove37)]⟩] (by checked_rfl)

end Representatives1120

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives1152


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 57), mark25, mark57, template135, [
      (EN.Certificate.SharedKeys.v00908, maskMove37)]⟩,
     ⟨(blockIndex 25), (blockIndex 58), mark25, mark58, template135, [
       (EN.Certificate.SharedKeys.v00908, maskMove38)]⟩,
     ⟨(blockIndex 25), (blockIndex 59), mark25, mark59, template135, [
       (EN.Certificate.SharedKeys.v00973, maskMove37)]⟩,
     ⟨(blockIndex 25), (blockIndex 60), mark25, mark60, template136, [
       (EN.Certificate.SharedKeys.v01279, maskMove41)]⟩,
     ⟨(blockIndex 25), (blockIndex 61), mark25, mark61, template136, [
       (EN.Certificate.SharedKeys.v01316, maskMove41)]⟩,
     ⟨(blockIndex 25), (blockIndex 62), mark25, mark62, template136, [
       (EN.Certificate.SharedKeys.v01297, maskMove42)]⟩,
     ⟨(blockIndex 25), (blockIndex 63), mark25, mark63, template136, [
       (EN.Certificate.SharedKeys.v01337, maskMove41)]⟩,
     ⟨(blockIndex 25), (blockIndex 64), mark25, mark64, template136, [
       (EN.Certificate.SharedKeys.v01358, maskMove41)]⟩,
     ⟨(blockIndex 25), (blockIndex 65), mark25, mark65, template137, [
       (EN.Certificate.SharedKeys.v01527, maskMove43)]⟩,
     ⟨(blockIndex 25), (blockIndex 66), mark25, mark66, template137, [
       (EN.Certificate.SharedKeys.v01564, maskMove43)]⟩,
     ⟨(blockIndex 25), (blockIndex 67), mark25, mark67, template137, [
       (EN.Certificate.SharedKeys.v01545, maskMove44)]⟩,
     ⟨(blockIndex 25), (blockIndex 68), mark25, mark68, template137, [
       (EN.Certificate.SharedKeys.v01469, maskMove43)]⟩,
     ⟨(blockIndex 25), (blockIndex 69), mark25, mark69, template137, [
       (EN.Certificate.SharedKeys.v01585, maskMove43)]⟩,
     ⟨(blockIndex 25), (blockIndex 70), mark25, mark70, template137, [
       (EN.Certificate.SharedKeys.v01606, maskMove43)]⟩,
     ⟨(blockIndex 25), (blockIndex 71), mark25, mark71, template138, [
       (EN.Certificate.SharedKeys.v01376, maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 72), mark25, mark72, template138, [
       (EN.Certificate.SharedKeys.v01316, maskMove45)]⟩,
     ⟨(blockIndex 25), (blockIndex 73), mark25, mark73, template138, [
       (EN.Certificate.SharedKeys.v01313, maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 74), mark25, mark74, template138, [
       (EN.Certificate.SharedKeys.v01395, maskMove45)]⟩,
     ⟨(blockIndex 25), (blockIndex 75), mark25, mark75, template138, [
       (EN.Certificate.SharedKeys.v01392, maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 76), mark25, mark76, template139, [
       (EN.Certificate.SharedKeys.v01624, maskMove48)]⟩,
     ⟨(blockIndex 25), (blockIndex 77), mark25, mark77, template139, [
       (EN.Certificate.SharedKeys.v01564, maskMove47)]⟩,
     ⟨(blockIndex 25), (blockIndex 78), mark25, mark78, template139, [
       (EN.Certificate.SharedKeys.v01561, maskMove48)]⟩,
     ⟨(blockIndex 25), (blockIndex 79), mark25, mark79, template139, [
       (EN.Certificate.SharedKeys.v01487, maskMove48)]⟩,
     ⟨(blockIndex 25), (blockIndex 80), mark25, mark80, template139, [
       (EN.Certificate.SharedKeys.v01643, maskMove47)]⟩,
     ⟨(blockIndex 25), (blockIndex 81), mark25, mark81, template139, [
       (EN.Certificate.SharedKeys.v01640, maskMove48)]⟩,
     ⟨(blockIndex 25), (blockIndex 82), mark25, mark82, template140, [
       (EN.Certificate.SharedKeys.v01699, maskMove50)]⟩,
     ⟨(blockIndex 25), (blockIndex 83), mark25, mark83, template140, [
       (EN.Certificate.SharedKeys.v01716, maskMove49)]⟩,
     ⟨(blockIndex 25), (blockIndex 84), mark25, mark84, template140, [
       (EN.Certificate.SharedKeys.v01714, maskMove52)]⟩,
     ⟨(blockIndex 25), (blockIndex 85), mark25, mark85, template140, [
       (EN.Certificate.SharedKeys.v01731, maskMove50)]⟩,
     ⟨(blockIndex 25), (blockIndex 86), mark25, mark86, template140, [
       (EN.Certificate.SharedKeys.v01744, maskMove49)]⟩,
     ⟨(blockIndex 25), (blockIndex 87), mark25, mark87, template140, [
       (EN.Certificate.SharedKeys.v01742, maskMove57)]⟩,
     ⟨(blockIndex 25), (blockIndex 88), mark25, mark88, template141, [
       (EN.Certificate.SharedKeys.v01780, maskMove61)]⟩] (by checked_rfl)

end Representatives1152

namespace Representatives1184


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 89), mark25, mark89, template141, [
      (EN.Certificate.SharedKeys.v01797, maskMove60)]⟩,
     ⟨(blockIndex 25), (blockIndex 90), mark25, mark90, template141, [
       (EN.Certificate.SharedKeys.v01795, maskMove63)]⟩,
     ⟨(blockIndex 25), (blockIndex 91), mark25, mark91, template141, [
       (EN.Certificate.SharedKeys.v01764, maskMove61)]⟩,
     ⟨(blockIndex 25), (blockIndex 92), mark25, mark92, template141, [
       (EN.Certificate.SharedKeys.v01812, maskMove61)]⟩,
     ⟨(blockIndex 25), (blockIndex 93), mark25, mark93, template141, [
       (EN.Certificate.SharedKeys.v01825, maskMove60)]⟩,
     ⟨(blockIndex 25), (blockIndex 94), mark25, mark94, template141, [
       (EN.Certificate.SharedKeys.v01823, maskMove68)]⟩,
     ⟨(blockIndex 26), (blockIndex 26), mark26, mark26, template142, [
       (EN.Certificate.SharedKeys.v03884, maskMove132), (EN.Certificate.SharedKeys.v04516,
       maskMove401)]⟩,
     ⟨(blockIndex 26), (blockIndex 27), mark26, mark27, template143, [
       (EN.Certificate.SharedKeys.v00777, maskMove25)]⟩,
     ⟨(blockIndex 26), (blockIndex 28), mark26, mark28, template142, [
       (EN.Certificate.SharedKeys.v03878, maskMove132), (EN.Certificate.SharedKeys.v04499,
       maskMove401)]⟩,
     ⟨(blockIndex 26), (blockIndex 29), mark26, mark29, template143, [
       (EN.Certificate.SharedKeys.v00831, maskMove26)]⟩,
     ⟨(blockIndex 26), (blockIndex 30), mark26, mark30, template142, [
       (EN.Certificate.SharedKeys.v03889, maskMove134), (EN.Certificate.SharedKeys.v04521,
       maskMove403)]⟩,
     ⟨(blockIndex 26), (blockIndex 31), mark26, mark31, template142, [
       (EN.Certificate.SharedKeys.v03895, maskMove133), (EN.Certificate.SharedKeys.v04527,
       maskMove402)]⟩,
     ⟨(blockIndex 26), (blockIndex 32), mark26, mark32, template144, [
       (EN.Certificate.SharedKeys.v04025, maskMove138), (EN.Certificate.SharedKeys.v04598,
       maskMove405)]⟩,
     ⟨(blockIndex 26), (blockIndex 33), mark26, mark33, template144, [
       (EN.Certificate.SharedKeys.v03981, maskMove138), (EN.Certificate.SharedKeys.v04573,
       maskMove405)]⟩,
     ⟨(blockIndex 26), (blockIndex 34), mark26, mark34, template144, [
       (EN.Certificate.SharedKeys.v04031, maskMove139), (EN.Certificate.SharedKeys.v04603,
       maskMove407)]⟩,
     ⟨(blockIndex 26), (blockIndex 35), mark26, mark35, template144, [
       (EN.Certificate.SharedKeys.v04006, maskMove138), (EN.Certificate.SharedKeys.v04573,
       maskMove406)]⟩,
     ⟨(blockIndex 26), (blockIndex 36), mark26, mark36, template144, [
       (EN.Certificate.SharedKeys.v04038, maskMove138), (EN.Certificate.SharedKeys.v04609,
       maskMove405)]⟩,
     ⟨(blockIndex 26), (blockIndex 37), mark26, mark37, template145, [
       (EN.Certificate.SharedKeys.v05015, maskMove144), (EN.Certificate.SharedKeys.v06258,
       maskMove417)]⟩,
     ⟨(blockIndex 26), (blockIndex 38), mark26, mark38, template145, [
       (EN.Certificate.SharedKeys.v04997, maskMove144), (EN.Certificate.SharedKeys.v06216,
       maskMove417)]⟩,
     ⟨(blockIndex 26), (blockIndex 39), mark26, mark39, template145, [
       (EN.Certificate.SharedKeys.v05022, maskMove144), (EN.Certificate.SharedKeys.v06265,
       maskMove417)]⟩,
     ⟨(blockIndex 26), (blockIndex 40), mark26, mark40, template145, [
       (EN.Certificate.SharedKeys.v05040, maskMove144), (EN.Certificate.SharedKeys.v06286,
       maskMove417)]⟩,
     ⟨(blockIndex 26), (blockIndex 41), mark26, mark41, template145, [
       (EN.Certificate.SharedKeys.v05028, maskMove144), (EN.Certificate.SharedKeys.v06272,
       maskMove417)]⟩,
     ⟨(blockIndex 26), (blockIndex 42), mark26, mark42, template146, [
       (EN.Certificate.SharedKeys.v05307, maskMove147), (EN.Certificate.SharedKeys.v06510,
       maskMove420)]⟩,
     ⟨(blockIndex 26), (blockIndex 43), mark26, mark43, template146, [
       (EN.Certificate.SharedKeys.v05230, maskMove147), (EN.Certificate.SharedKeys.v06468,
       maskMove420)]⟩,
     ⟨(blockIndex 26), (blockIndex 44), mark26, mark44, template146, [
       (EN.Certificate.SharedKeys.v05314, maskMove147), (EN.Certificate.SharedKeys.v06517,
       maskMove420)]⟩,
     ⟨(blockIndex 26), (blockIndex 45), mark26, mark45, template146, [
       (EN.Certificate.SharedKeys.v05272, maskMove147), (EN.Certificate.SharedKeys.v06419,
       maskMove420)]⟩,
     ⟨(blockIndex 26), (blockIndex 46), mark26, mark46, template146, [
       (EN.Certificate.SharedKeys.v05335, maskMove147), (EN.Certificate.SharedKeys.v06538,
       maskMove420)]⟩,
     ⟨(blockIndex 26), (blockIndex 47), mark26, mark47, template146, [
       (EN.Certificate.SharedKeys.v05321, maskMove147), (EN.Certificate.SharedKeys.v06524,
       maskMove420)]⟩,
     ⟨(blockIndex 26), (blockIndex 48), mark26, mark48, template147, [
       (EN.Certificate.SharedKeys.v00806, maskMove25)]⟩,
     ⟨(blockIndex 26), (blockIndex 49), mark26, mark49, template148, [
       (EN.Certificate.SharedKeys.v04728, maskMove189), (EN.Certificate.SharedKeys.v05450,
       maskMove454)]⟩,
     ⟨(blockIndex 26), (blockIndex 50), mark26, mark50, template147, [
       (EN.Certificate.SharedKeys.v00769, maskMove25)]⟩,
     ⟨(blockIndex 26), (blockIndex 51), mark26, mark51, template148, [
       (EN.Certificate.SharedKeys.v04707, maskMove189), (EN.Certificate.SharedKeys.v05422,
       maskMove453)]⟩] (by checked_rfl)

end Representatives1184

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives1216


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 52), mark26, mark52, template147, [
      (EN.Certificate.SharedKeys.v00826, maskMove25)]⟩,
     ⟨(blockIndex 26), (blockIndex 53), mark26, mark53, template148, [
       (EN.Certificate.SharedKeys.v04707, maskMove190), (EN.Certificate.SharedKeys.v05422,
       maskMove454)]⟩,
     ⟨(blockIndex 26), (blockIndex 54), mark26, mark54, template148, [
       (EN.Certificate.SharedKeys.v04733, maskMove190), (EN.Certificate.SharedKeys.v05460,
       maskMove453)]⟩,
     ⟨(blockIndex 26), (blockIndex 55), mark26, mark55, template149, [
       (EN.Certificate.SharedKeys.v04817, maskMove193), (EN.Certificate.SharedKeys.v05617,
       maskMove456)]⟩,
     ⟨(blockIndex 26), (blockIndex 56), mark26, mark56, template149, [
       (EN.Certificate.SharedKeys.v04765, maskMove193), (EN.Certificate.SharedKeys.v05554,
       maskMove456)]⟩,
     ⟨(blockIndex 26), (blockIndex 57), mark26, mark57, template149, [
       (EN.Certificate.SharedKeys.v04796, maskMove193), (EN.Certificate.SharedKeys.v05589,
       maskMove456)]⟩,
     ⟨(blockIndex 26), (blockIndex 58), mark26, mark58, template149, [
       (EN.Certificate.SharedKeys.v04796, maskMove194), (EN.Certificate.SharedKeys.v05512,
       maskMove456)]⟩,
     ⟨(blockIndex 26), (blockIndex 59), mark26, mark59, template149, [
       (EN.Certificate.SharedKeys.v04829, maskMove193), (EN.Certificate.SharedKeys.v05631,
       maskMove456)]⟩,
     ⟨(blockIndex 26), (blockIndex 60), mark26, mark60, template150, [
       (EN.Certificate.SharedKeys.v07039, maskMove214), (EN.Certificate.SharedKeys.v07596,
       maskMove471)]⟩,
     ⟨(blockIndex 26), (blockIndex 61), mark26, mark61, template150, [
       (EN.Certificate.SharedKeys.v07019, maskMove214), (EN.Certificate.SharedKeys.v07572,
       maskMove471)]⟩,
     ⟨(blockIndex 26), (blockIndex 62), mark26, mark62, template150, [
       (EN.Certificate.SharedKeys.v07045, maskMove215), (EN.Certificate.SharedKeys.v07602,
       maskMove472)]⟩,
     ⟨(blockIndex 26), (blockIndex 63), mark26, mark63, template150, [
       (EN.Certificate.SharedKeys.v07052, maskMove214), (EN.Certificate.SharedKeys.v07609,
       maskMove471)]⟩,
     ⟨(blockIndex 26), (blockIndex 64), mark26, mark64, template150, [
       (EN.Certificate.SharedKeys.v07059, maskMove214), (EN.Certificate.SharedKeys.v07613,
       maskMove474)]⟩,
     ⟨(blockIndex 26), (blockIndex 65), mark26, mark65, template151, [
       (EN.Certificate.SharedKeys.v07157, maskMove220), (EN.Certificate.SharedKeys.v07680,
       maskMove477)]⟩,
     ⟨(blockIndex 26), (blockIndex 66), mark26, mark66, template151, [
       (EN.Certificate.SharedKeys.v07137, maskMove220), (EN.Certificate.SharedKeys.v07656,
       maskMove477)]⟩,
     ⟨(blockIndex 26), (blockIndex 67), mark26, mark67, template151, [
       (EN.Certificate.SharedKeys.v07163, maskMove221), (EN.Certificate.SharedKeys.v07686,
       maskMove478)]⟩,
     ⟨(blockIndex 26), (blockIndex 68), mark26, mark68, template151, [
       (EN.Certificate.SharedKeys.v07111, maskMove220), (EN.Certificate.SharedKeys.v07639,
       maskMove477)]⟩,
     ⟨(blockIndex 26), (blockIndex 69), mark26, mark69, template151, [
       (EN.Certificate.SharedKeys.v07170, maskMove220), (EN.Certificate.SharedKeys.v07693,
       maskMove477)]⟩,
     ⟨(blockIndex 26), (blockIndex 70), mark26, mark70, template151, [
       (EN.Certificate.SharedKeys.v07177, maskMove220), (EN.Certificate.SharedKeys.v07697,
       maskMove480)]⟩,
     ⟨(blockIndex 26), (blockIndex 71), mark26, mark71, template152, [
       (EN.Certificate.SharedKeys.v05045, maskMove258), (EN.Certificate.SharedKeys.v06299,
       maskMove529)]⟩,
     ⟨(blockIndex 26), (blockIndex 72), mark26, mark72, template152, [
       (EN.Certificate.SharedKeys.v05002, maskMove258), (EN.Certificate.SharedKeys.v06222,
       maskMove529)]⟩,
     ⟨(blockIndex 26), (blockIndex 73), mark26, mark73, template152, [
       (EN.Certificate.SharedKeys.v05020, maskMove258), (EN.Certificate.SharedKeys.v06264,
       maskMove529)]⟩,
     ⟨(blockIndex 26), (blockIndex 74), mark26, mark74, template152, [
       (EN.Certificate.SharedKeys.v05032, maskMove259), (EN.Certificate.SharedKeys.v06306,
       maskMove529)]⟩,
     ⟨(blockIndex 26), (blockIndex 75), mark26, mark75, template152, [
       (EN.Certificate.SharedKeys.v05056, maskMove258), (EN.Certificate.SharedKeys.v06320,
       maskMove529)]⟩,
     ⟨(blockIndex 26), (blockIndex 76), mark26, mark76, template153, [
       (EN.Certificate.SharedKeys.v05340, maskMove261), (EN.Certificate.SharedKeys.v06551,
       maskMove532)]⟩,
     ⟨(blockIndex 26), (blockIndex 77), mark26, mark77, template153, [
       (EN.Certificate.SharedKeys.v05235, maskMove261), (EN.Certificate.SharedKeys.v06474,
       maskMove532)]⟩,
     ⟨(blockIndex 26), (blockIndex 78), mark26, mark78, template153, [
       (EN.Certificate.SharedKeys.v05312, maskMove261), (EN.Certificate.SharedKeys.v06516,
       maskMove532)]⟩,
     ⟨(blockIndex 26), (blockIndex 79), mark26, mark79, template153, [
       (EN.Certificate.SharedKeys.v05277, maskMove261), (EN.Certificate.SharedKeys.v06425,
       maskMove532)]⟩,
     ⟨(blockIndex 26), (blockIndex 80), mark26, mark80, template153, [
       (EN.Certificate.SharedKeys.v05347, maskMove261), (EN.Certificate.SharedKeys.v06558,
       maskMove532)]⟩,
     ⟨(blockIndex 26), (blockIndex 81), mark26, mark81, template153, [
       (EN.Certificate.SharedKeys.v05361, maskMove261), (EN.Certificate.SharedKeys.v06572,
       maskMove532)]⟩,
     ⟨(blockIndex 26), (blockIndex 82), mark26, mark82, template154, [
       (EN.Certificate.SharedKeys.v07440, maskMove272), (EN.Certificate.SharedKeys.v07843,
       maskMove541)]⟩,
     ⟨(blockIndex 26), (blockIndex 83), mark26, mark83, template154, [
       (EN.Certificate.SharedKeys.v07415, maskMove272), (EN.Certificate.SharedKeys.v07830,
       maskMove541)]⟩] (by checked_rfl)

end Representatives1216

namespace Representatives1248


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 84), mark26, mark84, template154, [
      (EN.Certificate.SharedKeys.v07446, maskMove273), (EN.Certificate.SharedKeys.v07849,
      maskMove542)]⟩,
     ⟨(blockIndex 26), (blockIndex 85), mark26, mark85, template154, [
       (EN.Certificate.SharedKeys.v07453, maskMove272), (EN.Certificate.SharedKeys.v07803,
       maskMove541)]⟩,
     ⟨(blockIndex 26), (blockIndex 86), mark26, mark86, template154, [
       (EN.Certificate.SharedKeys.v07427, maskMove274), (EN.Certificate.SharedKeys.v07738,
       maskMove541)]⟩,
     ⟨(blockIndex 26), (blockIndex 87), mark26, mark87, template154, [
       (EN.Certificate.SharedKeys.v07458, maskMove275), (EN.Certificate.SharedKeys.v07809,
       maskMove542)]⟩,
     ⟨(blockIndex 26), (blockIndex 88), mark26, mark88, template155, [
       (EN.Certificate.SharedKeys.v07530, maskMove278), (EN.Certificate.SharedKeys.v08043,
       maskMove549)]⟩,
     ⟨(blockIndex 26), (blockIndex 89), mark26, mark89, template155, [
       (EN.Certificate.SharedKeys.v07505, maskMove278), (EN.Certificate.SharedKeys.v08030,
       maskMove549)]⟩,
     ⟨(blockIndex 26), (blockIndex 90), mark26, mark90, template155, [
       (EN.Certificate.SharedKeys.v07536, maskMove279), (EN.Certificate.SharedKeys.v08049,
       maskMove550)]⟩,
     ⟨(blockIndex 26), (blockIndex 91), mark26, mark91, template155, [
       (EN.Certificate.SharedKeys.v07487, maskMove278), (EN.Certificate.SharedKeys.v07900,
       maskMove549)]⟩,
     ⟨(blockIndex 26), (blockIndex 92), mark26, mark92, template155, [
       (EN.Certificate.SharedKeys.v07543, maskMove278), (EN.Certificate.SharedKeys.v08003,
       maskMove549)]⟩,
     ⟨(blockIndex 26), (blockIndex 93), mark26, mark93, template155, [
       (EN.Certificate.SharedKeys.v07517, maskMove280), (EN.Certificate.SharedKeys.v07938,
       maskMove549)]⟩,
     ⟨(blockIndex 26), (blockIndex 94), mark26, mark94, template155, [
       (EN.Certificate.SharedKeys.v07548, maskMove281), (EN.Certificate.SharedKeys.v08009,
       maskMove550)]⟩,
     ⟨(blockIndex 27), (blockIndex 27), mark27, mark27, template128, [
       (EN.Certificate.SharedKeys.v00124, maskMove4)]⟩,
     ⟨(blockIndex 27), (blockIndex 28), mark27, mark28, template129, [
       (EN.Certificate.SharedKeys.v00757, maskMove26)]⟩,
     ⟨(blockIndex 27), (blockIndex 29), mark27, mark29, template128, [
       (EN.Certificate.SharedKeys.v00145, maskMove5)]⟩,
     ⟨(blockIndex 27), (blockIndex 30), mark27, mark30, template129, [
       (EN.Certificate.SharedKeys.v00776, maskMove26)]⟩,
     ⟨(blockIndex 27), (blockIndex 31), mark27, mark31, template129, [
       (EN.Certificate.SharedKeys.v00794, maskMove26)]⟩,
     ⟨(blockIndex 27), (blockIndex 32), mark27, mark32, template130, [
       (EN.Certificate.SharedKeys.v00916, maskMove27)]⟩,
     ⟨(blockIndex 27), (blockIndex 33), mark27, mark33, template130, [
       (EN.Certificate.SharedKeys.v00884, maskMove29)]⟩,
     ⟨(blockIndex 27), (blockIndex 34), mark27, mark34, template130, [
       (EN.Certificate.SharedKeys.v00915, maskMove29)]⟩,
     ⟨(blockIndex 27), (blockIndex 35), mark27, mark35, template130, [
       (EN.Certificate.SharedKeys.v00897, maskMove30)]⟩,
     ⟨(blockIndex 27), (blockIndex 36), mark27, mark36, template130, [
       (EN.Certificate.SharedKeys.v00933, maskMove29)]⟩,
     ⟨(blockIndex 27), (blockIndex 37), mark27, mark37, template131, [
       (EN.Certificate.SharedKeys.v01299, maskMove31)]⟩,
     ⟨(blockIndex 27), (blockIndex 38), mark27, mark38, template131, [
       (EN.Certificate.SharedKeys.v01280, maskMove32)]⟩,
     ⟨(blockIndex 27), (blockIndex 39), mark27, mark39, template131, [
       (EN.Certificate.SharedKeys.v01317, maskMove32)]⟩,
     ⟨(blockIndex 27), (blockIndex 40), mark27, mark40, template131, [
       (EN.Certificate.SharedKeys.v01359, maskMove32)]⟩,
     ⟨(blockIndex 27), (blockIndex 41), mark27, mark41, template131, [
       (EN.Certificate.SharedKeys.v01338, maskMove32)]⟩,
     ⟨(blockIndex 27), (blockIndex 42), mark27, mark42, template132, [
       (EN.Certificate.SharedKeys.v01547, maskMove33)]⟩,
     ⟨(blockIndex 27), (blockIndex 43), mark27, mark43, template132, [
       (EN.Certificate.SharedKeys.v01528, maskMove34)]⟩,
     ⟨(blockIndex 27), (blockIndex 44), mark27, mark44, template132, [
       (EN.Certificate.SharedKeys.v01565, maskMove34)]⟩,
     ⟨(blockIndex 27), (blockIndex 45), mark27, mark45, template132, [
       (EN.Certificate.SharedKeys.v01470, maskMove34)]⟩,
     ⟨(blockIndex 27), (blockIndex 46), mark27, mark46, template132, [
       (EN.Certificate.SharedKeys.v01607, maskMove34)]⟩,
     ⟨(blockIndex 27), (blockIndex 47), mark27, mark47, template132, [
       (EN.Certificate.SharedKeys.v01586, maskMove34)]⟩] (by checked_rfl)

end Representatives1248

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives1280


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 48), mark27, mark48, template133, [
      (EN.Certificate.SharedKeys.v00148, maskMove0)]⟩,
     ⟨(blockIndex 27), (blockIndex 49), mark27, mark49, template134, [
       (EN.Certificate.SharedKeys.v00826, maskMove35)]⟩,
     ⟨(blockIndex 27), (blockIndex 50), mark27, mark50, template133, [
       (EN.Certificate.SharedKeys.v00122, maskMove2)]⟩,
     ⟨(blockIndex 27), (blockIndex 51), mark27, mark51, template134, [
       (EN.Certificate.SharedKeys.v00806, maskMove36)]⟩,
     ⟨(blockIndex 27), (blockIndex 52), mark27, mark52, template133, [
       (EN.Certificate.SharedKeys.v00148, maskMove5)]⟩,
     ⟨(blockIndex 27), (blockIndex 53), mark27, mark53, template134, [
       (EN.Certificate.SharedKeys.v00769, maskMove36)]⟩,
     ⟨(blockIndex 27), (blockIndex 54), mark27, mark54, template134, [
       (EN.Certificate.SharedKeys.v00843, maskMove36)]⟩,
     ⟨(blockIndex 27), (blockIndex 55), mark27, mark55, template135, [
       (EN.Certificate.SharedKeys.v00960, maskMove37)]⟩,
     ⟨(blockIndex 27), (blockIndex 56), mark27, mark56, template135, [
       (EN.Certificate.SharedKeys.v00945, maskMove39)]⟩,
     ⟨(blockIndex 27), (blockIndex 57), mark27, mark57, template135, [
       (EN.Certificate.SharedKeys.v00908, maskMove39)]⟩,
     ⟨(blockIndex 27), (blockIndex 58), mark27, mark58, template135, [
       (EN.Certificate.SharedKeys.v00908, maskMove40)]⟩,
     ⟨(blockIndex 27), (blockIndex 59), mark27, mark59, template135, [
       (EN.Certificate.SharedKeys.v00973, maskMove39)]⟩,
     ⟨(blockIndex 27), (blockIndex 60), mark27, mark60, template136, [
       (EN.Certificate.SharedKeys.v01316, maskMove41)]⟩,
     ⟨(blockIndex 27), (blockIndex 61), mark27, mark61, template136, [
       (EN.Certificate.SharedKeys.v01376, maskMove42)]⟩,
     ⟨(blockIndex 27), (blockIndex 62), mark27, mark62, template136, [
       (EN.Certificate.SharedKeys.v01313, maskMove42)]⟩,
     ⟨(blockIndex 27), (blockIndex 63), mark27, mark63, template136, [
       (EN.Certificate.SharedKeys.v01395, maskMove41)]⟩,
     ⟨(blockIndex 27), (blockIndex 64), mark27, mark64, template136, [
       (EN.Certificate.SharedKeys.v01392, maskMove42)]⟩,
     ⟨(blockIndex 27), (blockIndex 65), mark27, mark65, template137, [
       (EN.Certificate.SharedKeys.v01564, maskMove43)]⟩,
     ⟨(blockIndex 27), (blockIndex 66), mark27, mark66, template137, [
       (EN.Certificate.SharedKeys.v01624, maskMove44)]⟩,
     ⟨(blockIndex 27), (blockIndex 67), mark27, mark67, template137, [
       (EN.Certificate.SharedKeys.v01561, maskMove44)]⟩,
     ⟨(blockIndex 27), (blockIndex 68), mark27, mark68, template137, [
       (EN.Certificate.SharedKeys.v01487, maskMove44)]⟩,
     ⟨(blockIndex 27), (blockIndex 69), mark27, mark69, template137, [
       (EN.Certificate.SharedKeys.v01643, maskMove43)]⟩,
     ⟨(blockIndex 27), (blockIndex 70), mark27, mark70, template137, [
       (EN.Certificate.SharedKeys.v01640, maskMove44)]⟩,
     ⟨(blockIndex 27), (blockIndex 71), mark27, mark71, template138, [
       (EN.Certificate.SharedKeys.v01316, maskMove45)]⟩,
     ⟨(blockIndex 27), (blockIndex 72), mark27, mark72, template138, [
       (EN.Certificate.SharedKeys.v01279, maskMove45)]⟩,
     ⟨(blockIndex 27), (blockIndex 73), mark27, mark73, template138, [
       (EN.Certificate.SharedKeys.v01297, maskMove46)]⟩,
     ⟨(blockIndex 27), (blockIndex 74), mark27, mark74, template138, [
       (EN.Certificate.SharedKeys.v01337, maskMove45)]⟩,
     ⟨(blockIndex 27), (blockIndex 75), mark27, mark75, template138, [
       (EN.Certificate.SharedKeys.v01358, maskMove45)]⟩,
     ⟨(blockIndex 27), (blockIndex 76), mark27, mark76, template139, [
       (EN.Certificate.SharedKeys.v01564, maskMove47)]⟩,
     ⟨(blockIndex 27), (blockIndex 77), mark27, mark77, template139, [
       (EN.Certificate.SharedKeys.v01527, maskMove47)]⟩,
     ⟨(blockIndex 27), (blockIndex 78), mark27, mark78, template139, [
       (EN.Certificate.SharedKeys.v01545, maskMove48)]⟩,
     ⟨(blockIndex 27), (blockIndex 79), mark27, mark79, template139, [
       (EN.Certificate.SharedKeys.v01469, maskMove47)]⟩] (by checked_rfl)

end Representatives1280

namespace Representatives1312


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 80), mark27, mark80, template139, [
      (EN.Certificate.SharedKeys.v01585, maskMove47)]⟩,
     ⟨(blockIndex 27), (blockIndex 81), mark27, mark81, template139, [
       (EN.Certificate.SharedKeys.v01606, maskMove47)]⟩,
     ⟨(blockIndex 27), (blockIndex 82), mark27, mark82, template140, [
       (EN.Certificate.SharedKeys.v01716, maskMove49)]⟩,
     ⟨(blockIndex 27), (blockIndex 83), mark27, mark83, template140, [
       (EN.Certificate.SharedKeys.v01699, maskMove53)]⟩,
     ⟨(blockIndex 27), (blockIndex 84), mark27, mark84, template140, [
       (EN.Certificate.SharedKeys.v01714, maskMove54)]⟩,
     ⟨(blockIndex 27), (blockIndex 85), mark27, mark85, template140, [
       (EN.Certificate.SharedKeys.v01744, maskMove51)]⟩,
     ⟨(blockIndex 27), (blockIndex 86), mark27, mark86, template140, [
       (EN.Certificate.SharedKeys.v01731, maskMove53)]⟩,
     ⟨(blockIndex 27), (blockIndex 87), mark27, mark87, template140, [
       (EN.Certificate.SharedKeys.v01742, maskMove59)]⟩,
     ⟨(blockIndex 27), (blockIndex 88), mark27, mark88, template141, [
       (EN.Certificate.SharedKeys.v01797, maskMove60)]⟩,
     ⟨(blockIndex 27), (blockIndex 89), mark27, mark89, template141, [
       (EN.Certificate.SharedKeys.v01780, maskMove64)]⟩,
     ⟨(blockIndex 27), (blockIndex 90), mark27, mark90, template141, [
       (EN.Certificate.SharedKeys.v01795, maskMove65)]⟩,
     ⟨(blockIndex 27), (blockIndex 91), mark27, mark91, template141, [
       (EN.Certificate.SharedKeys.v01764, maskMove64)]⟩,
     ⟨(blockIndex 27), (blockIndex 92), mark27, mark92, template141, [
       (EN.Certificate.SharedKeys.v01825, maskMove62)]⟩,
     ⟨(blockIndex 27), (blockIndex 93), mark27, mark93, template141, [
       (EN.Certificate.SharedKeys.v01812, maskMove64)]⟩,
     ⟨(blockIndex 27), (blockIndex 94), mark27, mark94, template141, [
       (EN.Certificate.SharedKeys.v01823, maskMove70)]⟩,
     ⟨(blockIndex 28), (blockIndex 28), mark28, mark28, template142, [
       (EN.Certificate.SharedKeys.v03874, maskMove134), (EN.Certificate.SharedKeys.v04493,
       maskMove403)]⟩,
     ⟨(blockIndex 28), (blockIndex 29), mark28, mark29, template143, [
       (EN.Certificate.SharedKeys.v00776, maskMove26)]⟩,
     ⟨(blockIndex 28), (blockIndex 30), mark28, mark30, template142, [
       (EN.Certificate.SharedKeys.v03877, maskMove134), (EN.Certificate.SharedKeys.v04498,
       maskMove403)]⟩,
     ⟨(blockIndex 28), (blockIndex 31), mark28, mark31, template142, [
       (EN.Certificate.SharedKeys.v03879, maskMove137), (EN.Certificate.SharedKeys.v04504,
       maskMove404)]⟩,
     ⟨(blockIndex 28), (blockIndex 32), mark28, mark32, template144, [
       (EN.Certificate.SharedKeys.v03981, maskMove138), (EN.Certificate.SharedKeys.v04573,
       maskMove405)]⟩,
     ⟨(blockIndex 28), (blockIndex 33), mark28, mark33, template144, [
       (EN.Certificate.SharedKeys.v03968, maskMove139), (EN.Certificate.SharedKeys.v04561,
       maskMove407)]⟩,
     ⟨(blockIndex 28), (blockIndex 34), mark28, mark34, template144, [
       (EN.Certificate.SharedKeys.v03980, maskMove139), (EN.Certificate.SharedKeys.v04572,
       maskMove407)]⟩,
     ⟨(blockIndex 28), (blockIndex 35), mark28, mark35, template144, [
       (EN.Certificate.SharedKeys.v03974, maskMove139), (EN.Certificate.SharedKeys.v04567,
       maskMove407)]⟩,
     ⟨(blockIndex 28), (blockIndex 36), mark28, mark36, template144, [
       (EN.Certificate.SharedKeys.v03987, maskMove139), (EN.Certificate.SharedKeys.v04579,
       maskMove407)]⟩,
     ⟨(blockIndex 28), (blockIndex 37), mark28, mark37, template145, [
       (EN.Certificate.SharedKeys.v04997, maskMove144), (EN.Certificate.SharedKeys.v06216,
       maskMove417)]⟩,
     ⟨(blockIndex 28), (blockIndex 38), mark28, mark38, template145, [
       (EN.Certificate.SharedKeys.v04992, maskMove144), (EN.Certificate.SharedKeys.v06209,
       maskMove417)]⟩,
     ⟨(blockIndex 28), (blockIndex 39), mark28, mark39, template145, [
       (EN.Certificate.SharedKeys.v05004, maskMove144), (EN.Certificate.SharedKeys.v06223,
       maskMove417)]⟩,
     ⟨(blockIndex 28), (blockIndex 40), mark28, mark40, template145, [
       (EN.Certificate.SharedKeys.v05010, maskMove144), (EN.Certificate.SharedKeys.v06244,
       maskMove417)]⟩,
     ⟨(blockIndex 28), (blockIndex 41), mark28, mark41, template145, [
       (EN.Certificate.SharedKeys.v04998, maskMove145), (EN.Certificate.SharedKeys.v06230,
       maskMove417)]⟩,
     ⟨(blockIndex 28), (blockIndex 42), mark28, mark42, template146, [
       (EN.Certificate.SharedKeys.v05230, maskMove147), (EN.Certificate.SharedKeys.v06468,
       maskMove420)]⟩,
     ⟨(blockIndex 28), (blockIndex 43), mark28, mark43, template146, [
       (EN.Certificate.SharedKeys.v05216, maskMove147), (EN.Certificate.SharedKeys.v06461,
       maskMove420)]⟩,
     ⟨(blockIndex 28), (blockIndex 44), mark28, mark44, template146, [
       (EN.Certificate.SharedKeys.v05237, maskMove147), (EN.Certificate.SharedKeys.v06475,
       maskMove420)]⟩] (by checked_rfl)

end Representatives1312

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives1344


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 45), mark28, mark45, template146, [
      (EN.Certificate.SharedKeys.v05223, maskMove147), (EN.Certificate.SharedKeys.v06412,
      maskMove420)]⟩,
     ⟨(blockIndex 28), (blockIndex 46), mark28, mark46, template146, [
       (EN.Certificate.SharedKeys.v05258, maskMove147), (EN.Certificate.SharedKeys.v06496,
       maskMove420)]⟩,
     ⟨(blockIndex 28), (blockIndex 47), mark28, mark47, template146, [
       (EN.Certificate.SharedKeys.v05244, maskMove147), (EN.Certificate.SharedKeys.v06482,
       maskMove420)]⟩,
     ⟨(blockIndex 28), (blockIndex 48), mark28, mark48, template147, [
       (EN.Certificate.SharedKeys.v00769, maskMove25)]⟩,
     ⟨(blockIndex 28), (blockIndex 49), mark28, mark49, template148, [
       (EN.Certificate.SharedKeys.v04707, maskMove189), (EN.Certificate.SharedKeys.v05422,
       maskMove453)]⟩,
     ⟨(blockIndex 28), (blockIndex 50), mark28, mark50, template147, [
       (EN.Certificate.SharedKeys.v00752, maskMove25)]⟩,
     ⟨(blockIndex 28), (blockIndex 51), mark28, mark51, template148, [
       (EN.Certificate.SharedKeys.v04695, maskMove189), (EN.Certificate.SharedKeys.v05410,
       maskMove453)]⟩,
     ⟨(blockIndex 28), (blockIndex 52), mark28, mark52, template147, [
       (EN.Certificate.SharedKeys.v00769, maskMove26)]⟩,
     ⟨(blockIndex 28), (blockIndex 53), mark28, mark53, template148, [
       (EN.Certificate.SharedKeys.v04702, maskMove189), (EN.Certificate.SharedKeys.v05417,
       maskMove454)]⟩,
     ⟨(blockIndex 28), (blockIndex 54), mark28, mark54, template148, [
       (EN.Certificate.SharedKeys.v04721, maskMove189), (EN.Certificate.SharedKeys.v05436,
       maskMove453)]⟩,
     ⟨(blockIndex 28), (blockIndex 55), mark28, mark55, template149, [
       (EN.Certificate.SharedKeys.v04765, maskMove193), (EN.Certificate.SharedKeys.v05554,
       maskMove456)]⟩,
     ⟨(blockIndex 28), (blockIndex 56), mark28, mark56, template149, [
       (EN.Certificate.SharedKeys.v04752, maskMove193), (EN.Certificate.SharedKeys.v05540,
       maskMove456)]⟩,
     ⟨(blockIndex 28), (blockIndex 57), mark28, mark57, template149, [
       (EN.Certificate.SharedKeys.v04758, maskMove193), (EN.Certificate.SharedKeys.v05547,
       maskMove456)]⟩,
     ⟨(blockIndex 28), (blockIndex 58), mark28, mark58, template149, [
       (EN.Certificate.SharedKeys.v04758, maskMove194), (EN.Certificate.SharedKeys.v05498,
       maskMove456)]⟩,
     ⟨(blockIndex 28), (blockIndex 59), mark28, mark59, template149, [
       (EN.Certificate.SharedKeys.v04777, maskMove193), (EN.Certificate.SharedKeys.v05568,
       maskMove456)]⟩,
     ⟨(blockIndex 28), (blockIndex 60), mark28, mark60, template150, [
       (EN.Certificate.SharedKeys.v07019, maskMove214), (EN.Certificate.SharedKeys.v07572,
       maskMove471)]⟩,
     ⟨(blockIndex 28), (blockIndex 61), mark28, mark61, template150, [
       (EN.Certificate.SharedKeys.v07012, maskMove215), (EN.Certificate.SharedKeys.v07565,
       maskMove472)]⟩,
     ⟨(blockIndex 28), (blockIndex 62), mark28, mark62, template150, [
       (EN.Certificate.SharedKeys.v07018, maskMove215), (EN.Certificate.SharedKeys.v07571,
       maskMove472)]⟩,
     ⟨(blockIndex 28), (blockIndex 63), mark28, mark63, template150, [
       (EN.Certificate.SharedKeys.v07026, maskMove214), (EN.Certificate.SharedKeys.v07583,
       maskMove471)]⟩,
     ⟨(blockIndex 28), (blockIndex 64), mark28, mark64, template150, [
       (EN.Certificate.SharedKeys.v07025, maskMove215), (EN.Certificate.SharedKeys.v07582,
       maskMove472)]⟩,
     ⟨(blockIndex 28), (blockIndex 65), mark28, mark65, template151, [
       (EN.Certificate.SharedKeys.v07137, maskMove220), (EN.Certificate.SharedKeys.v07656,
       maskMove477)]⟩,
     ⟨(blockIndex 28), (blockIndex 66), mark28, mark66, template151, [
       (EN.Certificate.SharedKeys.v07130, maskMove221), (EN.Certificate.SharedKeys.v07649,
       maskMove478)]⟩,
     ⟨(blockIndex 28), (blockIndex 67), mark28, mark67, template151, [
       (EN.Certificate.SharedKeys.v07136, maskMove221), (EN.Certificate.SharedKeys.v07655,
       maskMove478)]⟩,
     ⟨(blockIndex 28), (blockIndex 68), mark28, mark68, template151, [
       (EN.Certificate.SharedKeys.v07104, maskMove221), (EN.Certificate.SharedKeys.v07632,
       maskMove478)]⟩,
     ⟨(blockIndex 28), (blockIndex 69), mark28, mark69, template151, [
       (EN.Certificate.SharedKeys.v07144, maskMove220), (EN.Certificate.SharedKeys.v07667,
       maskMove477)]⟩,
     ⟨(blockIndex 28), (blockIndex 70), mark28, mark70, template151, [
       (EN.Certificate.SharedKeys.v07143, maskMove221), (EN.Certificate.SharedKeys.v07666,
       maskMove478)]⟩,
     ⟨(blockIndex 28), (blockIndex 71), mark28, mark71, template152, [
       (EN.Certificate.SharedKeys.v05002, maskMove258), (EN.Certificate.SharedKeys.v06222,
       maskMove529)]⟩,
     ⟨(blockIndex 28), (blockIndex 72), mark28, mark72, template152, [
       (EN.Certificate.SharedKeys.v04991, maskMove258), (EN.Certificate.SharedKeys.v06208,
       maskMove529)]⟩,
     ⟨(blockIndex 28), (blockIndex 73), mark28, mark73, template152, [
       (EN.Certificate.SharedKeys.v04995, maskMove258), (EN.Certificate.SharedKeys.v06215,
       maskMove529)]⟩,
     ⟨(blockIndex 28), (blockIndex 74), mark28, mark74, template152, [
       (EN.Certificate.SharedKeys.v04996, maskMove259), (EN.Certificate.SharedKeys.v06229,
       maskMove529)]⟩,
     ⟨(blockIndex 28), (blockIndex 75), mark28, mark75, template152, [
       (EN.Certificate.SharedKeys.v05009, maskMove258), (EN.Certificate.SharedKeys.v06243,
       maskMove529)]⟩,
     ⟨(blockIndex 28), (blockIndex 76), mark28, mark76, template153, [
       (EN.Certificate.SharedKeys.v05235, maskMove261), (EN.Certificate.SharedKeys.v06474,
       maskMove532)]⟩] (by checked_rfl)

end Representatives1344

namespace Representatives1376


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 77), mark28, mark77, template153, [
      (EN.Certificate.SharedKeys.v05214, maskMove261), (EN.Certificate.SharedKeys.v06460,
      maskMove532)]⟩,
     ⟨(blockIndex 28), (blockIndex 78), mark28, mark78, template153, [
       (EN.Certificate.SharedKeys.v05228, maskMove261), (EN.Certificate.SharedKeys.v06467,
       maskMove532)]⟩,
     ⟨(blockIndex 28), (blockIndex 79), mark28, mark79, template153, [
       (EN.Certificate.SharedKeys.v05221, maskMove261), (EN.Certificate.SharedKeys.v06411,
       maskMove532)]⟩,
     ⟨(blockIndex 28), (blockIndex 80), mark28, mark80, template153, [
       (EN.Certificate.SharedKeys.v05242, maskMove261), (EN.Certificate.SharedKeys.v06481,
       maskMove532)]⟩,
     ⟨(blockIndex 28), (blockIndex 81), mark28, mark81, template153, [
       (EN.Certificate.SharedKeys.v05256, maskMove261), (EN.Certificate.SharedKeys.v06495,
       maskMove532)]⟩,
     ⟨(blockIndex 28), (blockIndex 82), mark28, mark82, template154, [
       (EN.Certificate.SharedKeys.v07415, maskMove272), (EN.Certificate.SharedKeys.v07830,
       maskMove541)]⟩,
     ⟨(blockIndex 28), (blockIndex 83), mark28, mark83, template154, [
       (EN.Certificate.SharedKeys.v07408, maskMove273), (EN.Certificate.SharedKeys.v07823,
       maskMove542)]⟩,
     ⟨(blockIndex 28), (blockIndex 84), mark28, mark84, template154, [
       (EN.Certificate.SharedKeys.v07414, maskMove273), (EN.Certificate.SharedKeys.v07829,
       maskMove542)]⟩,
     ⟨(blockIndex 28), (blockIndex 85), mark28, mark85, template154, [
       (EN.Certificate.SharedKeys.v07427, maskMove272), (EN.Certificate.SharedKeys.v07796,
       maskMove541)]⟩,
     ⟨(blockIndex 28), (blockIndex 86), mark28, mark86, template154, [
       (EN.Certificate.SharedKeys.v07421, maskMove273), (EN.Certificate.SharedKeys.v07731,
       maskMove542)]⟩,
     ⟨(blockIndex 28), (blockIndex 87), mark28, mark87, template154, [
       (EN.Certificate.SharedKeys.v07426, maskMove273), (EN.Certificate.SharedKeys.v07795,
       maskMove542)]⟩,
     ⟨(blockIndex 28), (blockIndex 88), mark28, mark88, template155, [
       (EN.Certificate.SharedKeys.v07505, maskMove278), (EN.Certificate.SharedKeys.v08030,
       maskMove549)]⟩,
     ⟨(blockIndex 28), (blockIndex 89), mark28, mark89, template155, [
       (EN.Certificate.SharedKeys.v07498, maskMove279), (EN.Certificate.SharedKeys.v08023,
       maskMove550)]⟩,
     ⟨(blockIndex 28), (blockIndex 90), mark28, mark90, template155, [
       (EN.Certificate.SharedKeys.v07504, maskMove279), (EN.Certificate.SharedKeys.v08029,
       maskMove550)]⟩,
     ⟨(blockIndex 28), (blockIndex 91), mark28, mark91, template155, [
       (EN.Certificate.SharedKeys.v07480, maskMove279), (EN.Certificate.SharedKeys.v07893,
       maskMove550)]⟩,
     ⟨(blockIndex 28), (blockIndex 92), mark28, mark92, template155, [
       (EN.Certificate.SharedKeys.v07517, maskMove278), (EN.Certificate.SharedKeys.v07996,
       maskMove549)]⟩,
     ⟨(blockIndex 28), (blockIndex 93), mark28, mark93, template155, [
       (EN.Certificate.SharedKeys.v07511, maskMove279), (EN.Certificate.SharedKeys.v07931,
       maskMove550)]⟩,
     ⟨(blockIndex 28), (blockIndex 94), mark28, mark94, template155, [
       (EN.Certificate.SharedKeys.v07516, maskMove279), (EN.Certificate.SharedKeys.v07995,
       maskMove550)]⟩,
     ⟨(blockIndex 29), (blockIndex 29), mark29, mark29, template128, [
       (EN.Certificate.SharedKeys.v00118, maskMove3)]⟩,
     ⟨(blockIndex 29), (blockIndex 30), mark29, mark30, template129, [
       (EN.Certificate.SharedKeys.v00813, maskMove26)]⟩,
     ⟨(blockIndex 29), (blockIndex 31), mark29, mark31, template129, [
       (EN.Certificate.SharedKeys.v00850, maskMove26)]⟩,
     ⟨(blockIndex 29), (blockIndex 32), mark29, mark32, template130, [
       (EN.Certificate.SharedKeys.v00962, maskMove30)]⟩,
     ⟨(blockIndex 29), (blockIndex 33), mark29, mark33, template130, [
       (EN.Certificate.SharedKeys.v00915, maskMove29)]⟩,
     ⟨(blockIndex 29), (blockIndex 34), mark29, mark34, template130, [
       (EN.Certificate.SharedKeys.v00948, maskMove30)]⟩,
     ⟨(blockIndex 29), (blockIndex 35), mark29, mark35, template130, [
       (EN.Certificate.SharedKeys.v00911, maskMove30)]⟩,
     ⟨(blockIndex 29), (blockIndex 36), mark29, mark36, template130, [
       (EN.Certificate.SharedKeys.v00976, maskMove30)]⟩,
     ⟨(blockIndex 29), (blockIndex 37), mark29, mark37, template131, [
       (EN.Certificate.SharedKeys.v01317, maskMove31)]⟩,
     ⟨(blockIndex 29), (blockIndex 38), mark29, mark38, template131, [
       (EN.Certificate.SharedKeys.v01317, maskMove32)]⟩,
     ⟨(blockIndex 29), (blockIndex 39), mark29, mark39, template131, [
       (EN.Certificate.SharedKeys.v01378, maskMove31)]⟩,
     ⟨(blockIndex 29), (blockIndex 40), mark29, mark40, template131, [
       (EN.Certificate.SharedKeys.v01396, maskMove31)]⟩,
     ⟨(blockIndex 29), (blockIndex 41), mark29, mark41, template131, [
       (EN.Certificate.SharedKeys.v01396, maskMove32)]⟩,
     ⟨(blockIndex 29), (blockIndex 42), mark29, mark42, template132, [
       (EN.Certificate.SharedKeys.v01565, maskMove33)]⟩] (by checked_rfl)

end Representatives1376

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives1408


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 43), mark29, mark43, template132, [
      (EN.Certificate.SharedKeys.v01565, maskMove34)]⟩,
     ⟨(blockIndex 29), (blockIndex 44), mark29, mark44, template132, [
       (EN.Certificate.SharedKeys.v01626, maskMove33)]⟩,
     ⟨(blockIndex 29), (blockIndex 45), mark29, mark45, template132, [
       (EN.Certificate.SharedKeys.v01489, maskMove33)]⟩,
     ⟨(blockIndex 29), (blockIndex 46), mark29, mark46, template132, [
       (EN.Certificate.SharedKeys.v01644, maskMove33)]⟩,
     ⟨(blockIndex 29), (blockIndex 47), mark29, mark47, template132, [
       (EN.Certificate.SharedKeys.v01644, maskMove34)]⟩,
     ⟨(blockIndex 29), (blockIndex 48), mark29, mark48, template133, [
       (EN.Certificate.SharedKeys.v00148, maskMove1)]⟩,
     ⟨(blockIndex 29), (blockIndex 49), mark29, mark49, template134, [
       (EN.Certificate.SharedKeys.v00769, maskMove35)]⟩,
     ⟨(blockIndex 29), (blockIndex 50), mark29, mark50, template133, [
       (EN.Certificate.SharedKeys.v00148, maskMove5)]⟩,
     ⟨(blockIndex 29), (blockIndex 51), mark29, mark51, template134, [
       (EN.Certificate.SharedKeys.v00769, maskMove36)]⟩,
     ⟨(blockIndex 29), (blockIndex 52), mark29, mark52, template133, [
       (EN.Certificate.SharedKeys.v00122, maskMove3)]⟩,
     ⟨(blockIndex 29), (blockIndex 53), mark29, mark53, template134, [
       (EN.Certificate.SharedKeys.v00752, maskMove35)]⟩,
     ⟨(blockIndex 29), (blockIndex 54), mark29, mark54, template134, [
       (EN.Certificate.SharedKeys.v00789, maskMove35)]⟩,
     ⟨(blockIndex 29), (blockIndex 55), mark29, mark55, template135, [
       (EN.Certificate.SharedKeys.v00908, maskMove37)]⟩,
     ⟨(blockIndex 29), (blockIndex 56), mark29, mark56, template135, [
       (EN.Certificate.SharedKeys.v00908, maskMove39)]⟩,
     ⟨(blockIndex 29), (blockIndex 57), mark29, mark57, template135, [
       (EN.Certificate.SharedKeys.v00879, maskMove37)]⟩,
     ⟨(blockIndex 29), (blockIndex 58), mark29, mark58, template135, [
       (EN.Certificate.SharedKeys.v00895, maskMove37)]⟩,
     ⟨(blockIndex 29), (blockIndex 59), mark29, mark59, template135, [
       (EN.Certificate.SharedKeys.v00928, maskMove37)]⟩,
     ⟨(blockIndex 29), (blockIndex 60), mark29, mark60, template136, [
       (EN.Certificate.SharedKeys.v01297, maskMove42)]⟩,
     ⟨(blockIndex 29), (blockIndex 61), mark29, mark61, template136, [
       (EN.Certificate.SharedKeys.v01313, maskMove42)]⟩,
     ⟨(blockIndex 29), (blockIndex 62), mark29, mark62, template136, [
       (EN.Certificate.SharedKeys.v01276, maskMove42)]⟩,
     ⟨(blockIndex 29), (blockIndex 63), mark29, mark63, template136, [
       (EN.Certificate.SharedKeys.v01355, maskMove42)]⟩,
     ⟨(blockIndex 29), (blockIndex 64), mark29, mark64, template136, [
       (EN.Certificate.SharedKeys.v01334, maskMove42)]⟩,
     ⟨(blockIndex 29), (blockIndex 65), mark29, mark65, template137, [
       (EN.Certificate.SharedKeys.v01545, maskMove44)]⟩,
     ⟨(blockIndex 29), (blockIndex 66), mark29, mark66, template137, [
       (EN.Certificate.SharedKeys.v01561, maskMove44)]⟩,
     ⟨(blockIndex 29), (blockIndex 67), mark29, mark67, template137, [
       (EN.Certificate.SharedKeys.v01524, maskMove44)]⟩,
     ⟨(blockIndex 29), (blockIndex 68), mark29, mark68, template137, [
       (EN.Certificate.SharedKeys.v01466, maskMove44)]⟩,
     ⟨(blockIndex 29), (blockIndex 69), mark29, mark69, template137, [
       (EN.Certificate.SharedKeys.v01603, maskMove44)]⟩,
     ⟨(blockIndex 29), (blockIndex 70), mark29, mark70, template137, [
       (EN.Certificate.SharedKeys.v01582, maskMove44)]⟩,
     ⟨(blockIndex 29), (blockIndex 71), mark29, mark71, template138, [
       (EN.Certificate.SharedKeys.v01313, maskMove46)]⟩,
     ⟨(blockIndex 29), (blockIndex 72), mark29, mark72, template138, [
       (EN.Certificate.SharedKeys.v01297, maskMove46)]⟩,
     ⟨(blockIndex 29), (blockIndex 73), mark29, mark73, template138, [
       (EN.Certificate.SharedKeys.v01276, maskMove46)]⟩,
     ⟨(blockIndex 29), (blockIndex 74), mark29, mark74, template138, [
       (EN.Certificate.SharedKeys.v01355, maskMove46)]⟩] (by checked_rfl)

end Representatives1408

namespace Representatives1440


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 75), mark29, mark75, template138, [
      (EN.Certificate.SharedKeys.v01334, maskMove46)]⟩,
     ⟨(blockIndex 29), (blockIndex 76), mark29, mark76, template139, [
       (EN.Certificate.SharedKeys.v01561, maskMove48)]⟩,
     ⟨(blockIndex 29), (blockIndex 77), mark29, mark77, template139, [
       (EN.Certificate.SharedKeys.v01545, maskMove48)]⟩,
     ⟨(blockIndex 29), (blockIndex 78), mark29, mark78, template139, [
       (EN.Certificate.SharedKeys.v01524, maskMove48)]⟩,
     ⟨(blockIndex 29), (blockIndex 79), mark29, mark79, template139, [
       (EN.Certificate.SharedKeys.v01466, maskMove48)]⟩,
     ⟨(blockIndex 29), (blockIndex 80), mark29, mark80, template139, [
       (EN.Certificate.SharedKeys.v01603, maskMove48)]⟩,
     ⟨(blockIndex 29), (blockIndex 81), mark29, mark81, template139, [
       (EN.Certificate.SharedKeys.v01582, maskMove48)]⟩,
     ⟨(blockIndex 29), (blockIndex 82), mark29, mark82, template140, [
       (EN.Certificate.SharedKeys.v01714, maskMove52)]⟩,
     ⟨(blockIndex 29), (blockIndex 83), mark29, mark83, template140, [
       (EN.Certificate.SharedKeys.v01714, maskMove54)]⟩,
     ⟨(blockIndex 29), (blockIndex 84), mark29, mark84, template140, [
       (EN.Certificate.SharedKeys.v01697, maskMove52)]⟩,
     ⟨(blockIndex 29), (blockIndex 85), mark29, mark85, template140, [
       (EN.Certificate.SharedKeys.v01742, maskMove52)]⟩,
     ⟨(blockIndex 29), (blockIndex 86), mark29, mark86, template140, [
       (EN.Certificate.SharedKeys.v01742, maskMove54)]⟩,
     ⟨(blockIndex 29), (blockIndex 87), mark29, mark87, template140, [
       (EN.Certificate.SharedKeys.v01729, maskMove52)]⟩,
     ⟨(blockIndex 29), (blockIndex 88), mark29, mark88, template141, [
       (EN.Certificate.SharedKeys.v01795, maskMove63)]⟩,
     ⟨(blockIndex 29), (blockIndex 89), mark29, mark89, template141, [
       (EN.Certificate.SharedKeys.v01795, maskMove65)]⟩,
     ⟨(blockIndex 29), (blockIndex 90), mark29, mark90, template141, [
       (EN.Certificate.SharedKeys.v01778, maskMove63)]⟩,
     ⟨(blockIndex 29), (blockIndex 91), mark29, mark91, template141, [
       (EN.Certificate.SharedKeys.v01762, maskMove63)]⟩,
     ⟨(blockIndex 29), (blockIndex 92), mark29, mark92, template141, [
       (EN.Certificate.SharedKeys.v01823, maskMove63)]⟩,
     ⟨(blockIndex 29), (blockIndex 93), mark29, mark93, template141, [
       (EN.Certificate.SharedKeys.v01823, maskMove65)]⟩,
     ⟨(blockIndex 29), (blockIndex 94), mark29, mark94, template141, [
       (EN.Certificate.SharedKeys.v01810, maskMove63)]⟩,
     ⟨(blockIndex 30), (blockIndex 30), mark30, mark30, template142, [
       (EN.Certificate.SharedKeys.v03883, maskMove134), (EN.Certificate.SharedKeys.v04515,
       maskMove403)]⟩,
     ⟨(blockIndex 30), (blockIndex 31), mark30, mark31, template142, [
       (EN.Certificate.SharedKeys.v03894, maskMove135), (EN.Certificate.SharedKeys.v04526,
       maskMove404)]⟩,
     ⟨(blockIndex 30), (blockIndex 32), mark30, mark32, template144, [
       (EN.Certificate.SharedKeys.v04031, maskMove139), (EN.Certificate.SharedKeys.v04603,
       maskMove407)]⟩,
     ⟨(blockIndex 30), (blockIndex 33), mark30, mark33, template144, [
       (EN.Certificate.SharedKeys.v03980, maskMove139), (EN.Certificate.SharedKeys.v04572,
       maskMove407)]⟩,
     ⟨(blockIndex 30), (blockIndex 34), mark30, mark34, template144, [
       (EN.Certificate.SharedKeys.v04024, maskMove139), (EN.Certificate.SharedKeys.v04597,
       maskMove407)]⟩,
     ⟨(blockIndex 30), (blockIndex 35), mark30, mark35, template144, [
       (EN.Certificate.SharedKeys.v04005, maskMove139), (EN.Certificate.SharedKeys.v04572,
       maskMove408)]⟩,
     ⟨(blockIndex 30), (blockIndex 36), mark30, mark36, template144, [
       (EN.Certificate.SharedKeys.v04037, maskMove139), (EN.Certificate.SharedKeys.v04608,
       maskMove407)]⟩,
     ⟨(blockIndex 30), (blockIndex 37), mark30, mark37, template145, [
       (EN.Certificate.SharedKeys.v05022, maskMove144), (EN.Certificate.SharedKeys.v06265,
       maskMove417)]⟩,
     ⟨(blockIndex 30), (blockIndex 38), mark30, mark38, template145, [
       (EN.Certificate.SharedKeys.v05004, maskMove144), (EN.Certificate.SharedKeys.v06223,
       maskMove417)]⟩,
     ⟨(blockIndex 30), (blockIndex 39), mark30, mark39, template145, [
       (EN.Certificate.SharedKeys.v05047, maskMove144), (EN.Certificate.SharedKeys.v06300,
       maskMove417)]⟩,
     ⟨(blockIndex 30), (blockIndex 40), mark30, mark40, template145, [
       (EN.Certificate.SharedKeys.v05058, maskMove144), (EN.Certificate.SharedKeys.v06321,
       maskMove417)]⟩,
     ⟨(blockIndex 30), (blockIndex 41), mark30, mark41, template145, [
       (EN.Certificate.SharedKeys.v05034, maskMove145), (EN.Certificate.SharedKeys.v06307,
       maskMove417)]⟩] (by checked_rfl)

end Representatives1440

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives1472


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 42), mark30, mark42, template146, [
      (EN.Certificate.SharedKeys.v05314, maskMove147), (EN.Certificate.SharedKeys.v06517,
      maskMove420)]⟩,
     ⟨(blockIndex 30), (blockIndex 43), mark30, mark43, template146, [
       (EN.Certificate.SharedKeys.v05237, maskMove147), (EN.Certificate.SharedKeys.v06475,
       maskMove420)]⟩,
     ⟨(blockIndex 30), (blockIndex 44), mark30, mark44, template146, [
       (EN.Certificate.SharedKeys.v05342, maskMove147), (EN.Certificate.SharedKeys.v06552,
       maskMove420)]⟩,
     ⟨(blockIndex 30), (blockIndex 45), mark30, mark45, template146, [
       (EN.Certificate.SharedKeys.v05279, maskMove147), (EN.Certificate.SharedKeys.v06426,
       maskMove420)]⟩,
     ⟨(blockIndex 30), (blockIndex 46), mark30, mark46, template146, [
       (EN.Certificate.SharedKeys.v05363, maskMove147), (EN.Certificate.SharedKeys.v06573,
       maskMove420)]⟩,
     ⟨(blockIndex 30), (blockIndex 47), mark30, mark47, template146, [
       (EN.Certificate.SharedKeys.v05349, maskMove147), (EN.Certificate.SharedKeys.v06559,
       maskMove420)]⟩,
     ⟨(blockIndex 30), (blockIndex 48), mark30, mark48, template147, [
       (EN.Certificate.SharedKeys.v00826, maskMove25)]⟩,
     ⟨(blockIndex 30), (blockIndex 49), mark30, mark49, template148, [
       (EN.Certificate.SharedKeys.v04707, maskMove190), (EN.Certificate.SharedKeys.v05422,
       maskMove454)]⟩,
     ⟨(blockIndex 30), (blockIndex 50), mark30, mark50, template147, [
       (EN.Certificate.SharedKeys.v00769, maskMove26)]⟩,
     ⟨(blockIndex 30), (blockIndex 51), mark30, mark51, template148, [
       (EN.Certificate.SharedKeys.v04702, maskMove189), (EN.Certificate.SharedKeys.v05417,
       maskMove454)]⟩,
     ⟨(blockIndex 30), (blockIndex 52), mark30, mark52, template147, [
       (EN.Certificate.SharedKeys.v00806, maskMove26)]⟩,
     ⟨(blockIndex 30), (blockIndex 53), mark30, mark53, template148, [
       (EN.Certificate.SharedKeys.v04695, maskMove190), (EN.Certificate.SharedKeys.v05410,
       maskMove454)]⟩,
     ⟨(blockIndex 30), (blockIndex 54), mark30, mark54, template148, [
       (EN.Certificate.SharedKeys.v04714, maskMove190), (EN.Certificate.SharedKeys.v05443,
       maskMove454)]⟩,
     ⟨(blockIndex 30), (blockIndex 55), mark30, mark55, template149, [
       (EN.Certificate.SharedKeys.v04796, maskMove193), (EN.Certificate.SharedKeys.v05589,
       maskMove456)]⟩,
     ⟨(blockIndex 30), (blockIndex 56), mark30, mark56, template149, [
       (EN.Certificate.SharedKeys.v04758, maskMove193), (EN.Certificate.SharedKeys.v05547,
       maskMove456)]⟩,
     ⟨(blockIndex 30), (blockIndex 57), mark30, mark57, template149, [
       (EN.Certificate.SharedKeys.v04783, maskMove193), (EN.Certificate.SharedKeys.v05582,
       maskMove456)]⟩,
     ⟨(blockIndex 30), (blockIndex 58), mark30, mark58, template149, [
       (EN.Certificate.SharedKeys.v04790, maskMove193), (EN.Certificate.SharedKeys.v05505,
       maskMove456)]⟩,
     ⟨(blockIndex 30), (blockIndex 59), mark30, mark59, template149, [
       (EN.Certificate.SharedKeys.v04810, maskMove193), (EN.Certificate.SharedKeys.v05603,
       maskMove456)]⟩,
     ⟨(blockIndex 30), (blockIndex 60), mark30, mark60, template150, [
       (EN.Certificate.SharedKeys.v07045, maskMove215), (EN.Certificate.SharedKeys.v07602,
       maskMove472)]⟩,
     ⟨(blockIndex 30), (blockIndex 61), mark30, mark61, template150, [
       (EN.Certificate.SharedKeys.v07018, maskMove215), (EN.Certificate.SharedKeys.v07571,
       maskMove472)]⟩,
     ⟨(blockIndex 30), (blockIndex 62), mark30, mark62, template150, [
       (EN.Certificate.SharedKeys.v07038, maskMove215), (EN.Certificate.SharedKeys.v07595,
       maskMove472)]⟩,
     ⟨(blockIndex 30), (blockIndex 63), mark30, mark63, template150, [
       (EN.Certificate.SharedKeys.v07058, maskMove215), (EN.Certificate.SharedKeys.v07613,
       maskMove472)]⟩,
     ⟨(blockIndex 30), (blockIndex 64), mark30, mark64, template150, [
       (EN.Certificate.SharedKeys.v07051, maskMove215), (EN.Certificate.SharedKeys.v07608,
       maskMove472)]⟩,
     ⟨(blockIndex 30), (blockIndex 65), mark30, mark65, template151, [
       (EN.Certificate.SharedKeys.v07163, maskMove221), (EN.Certificate.SharedKeys.v07686,
       maskMove478)]⟩,
     ⟨(blockIndex 30), (blockIndex 66), mark30, mark66, template151, [
       (EN.Certificate.SharedKeys.v07136, maskMove221), (EN.Certificate.SharedKeys.v07655,
       maskMove478)]⟩,
     ⟨(blockIndex 30), (blockIndex 67), mark30, mark67, template151, [
       (EN.Certificate.SharedKeys.v07156, maskMove221), (EN.Certificate.SharedKeys.v07679,
       maskMove478)]⟩,
     ⟨(blockIndex 30), (blockIndex 68), mark30, mark68, template151, [
       (EN.Certificate.SharedKeys.v07110, maskMove221), (EN.Certificate.SharedKeys.v07638,
       maskMove478)]⟩,
     ⟨(blockIndex 30), (blockIndex 69), mark30, mark69, template151, [
       (EN.Certificate.SharedKeys.v07176, maskMove221), (EN.Certificate.SharedKeys.v07697,
       maskMove478)]⟩,
     ⟨(blockIndex 30), (blockIndex 70), mark30, mark70, template151, [
       (EN.Certificate.SharedKeys.v07169, maskMove221), (EN.Certificate.SharedKeys.v07692,
       maskMove478)]⟩,
     ⟨(blockIndex 30), (blockIndex 71), mark30, mark71, template152, [
       (EN.Certificate.SharedKeys.v05020, maskMove258), (EN.Certificate.SharedKeys.v06264,
       maskMove529)]⟩,
     ⟨(blockIndex 30), (blockIndex 72), mark30, mark72, template152, [
       (EN.Certificate.SharedKeys.v04995, maskMove258), (EN.Certificate.SharedKeys.v06215,
       maskMove529)]⟩,
     ⟨(blockIndex 30), (blockIndex 73), mark30, mark73, template152, [
       (EN.Certificate.SharedKeys.v05013, maskMove258), (EN.Certificate.SharedKeys.v06257,
       maskMove529)]⟩] (by checked_rfl)

end Representatives1472

namespace Representatives1504


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 74), mark30, mark74, template152, [
      (EN.Certificate.SharedKeys.v05027, maskMove258), (EN.Certificate.SharedKeys.v06271,
      maskMove529)]⟩,
     ⟨(blockIndex 30), (blockIndex 75), mark30, mark75, template152, [
       (EN.Certificate.SharedKeys.v05038, maskMove258), (EN.Certificate.SharedKeys.v06285,
       maskMove529)]⟩,
     ⟨(blockIndex 30), (blockIndex 76), mark30, mark76, template153, [
       (EN.Certificate.SharedKeys.v05312, maskMove261), (EN.Certificate.SharedKeys.v06516,
       maskMove532)]⟩,
     ⟨(blockIndex 30), (blockIndex 77), mark30, mark77, template153, [
       (EN.Certificate.SharedKeys.v05228, maskMove261), (EN.Certificate.SharedKeys.v06467,
       maskMove532)]⟩,
     ⟨(blockIndex 30), (blockIndex 78), mark30, mark78, template153, [
       (EN.Certificate.SharedKeys.v05305, maskMove261), (EN.Certificate.SharedKeys.v06509,
       maskMove532)]⟩,
     ⟨(blockIndex 30), (blockIndex 79), mark30, mark79, template153, [
       (EN.Certificate.SharedKeys.v05270, maskMove261), (EN.Certificate.SharedKeys.v06418,
       maskMove532)]⟩,
     ⟨(blockIndex 30), (blockIndex 80), mark30, mark80, template153, [
       (EN.Certificate.SharedKeys.v05319, maskMove261), (EN.Certificate.SharedKeys.v06523,
       maskMove532)]⟩,
     ⟨(blockIndex 30), (blockIndex 81), mark30, mark81, template153, [
       (EN.Certificate.SharedKeys.v05333, maskMove261), (EN.Certificate.SharedKeys.v06537,
       maskMove532)]⟩,
     ⟨(blockIndex 30), (blockIndex 82), mark30, mark82, template154, [
       (EN.Certificate.SharedKeys.v07446, maskMove273), (EN.Certificate.SharedKeys.v07849,
       maskMove542)]⟩,
     ⟨(blockIndex 30), (blockIndex 83), mark30, mark83, template154, [
       (EN.Certificate.SharedKeys.v07414, maskMove273), (EN.Certificate.SharedKeys.v07829,
       maskMove542)]⟩,
     ⟨(blockIndex 30), (blockIndex 84), mark30, mark84, template154, [
       (EN.Certificate.SharedKeys.v07439, maskMove273), (EN.Certificate.SharedKeys.v07842,
       maskMove542)]⟩,
     ⟨(blockIndex 30), (blockIndex 85), mark30, mark85, template154, [
       (EN.Certificate.SharedKeys.v07458, maskMove273), (EN.Certificate.SharedKeys.v07810,
       maskMove541)]⟩,
     ⟨(blockIndex 30), (blockIndex 86), mark30, mark86, template154, [
       (EN.Certificate.SharedKeys.v07426, maskMove275), (EN.Certificate.SharedKeys.v07737,
       maskMove542)]⟩,
     ⟨(blockIndex 30), (blockIndex 87), mark30, mark87, template154, [
       (EN.Certificate.SharedKeys.v07452, maskMove273), (EN.Certificate.SharedKeys.v07802,
       maskMove542)]⟩,
     ⟨(blockIndex 30), (blockIndex 88), mark30, mark88, template155, [
       (EN.Certificate.SharedKeys.v07536, maskMove279), (EN.Certificate.SharedKeys.v08049,
       maskMove550)]⟩,
     ⟨(blockIndex 30), (blockIndex 89), mark30, mark89, template155, [
       (EN.Certificate.SharedKeys.v07504, maskMove279), (EN.Certificate.SharedKeys.v08029,
       maskMove550)]⟩,
     ⟨(blockIndex 30), (blockIndex 90), mark30, mark90, template155, [
       (EN.Certificate.SharedKeys.v07529, maskMove279), (EN.Certificate.SharedKeys.v08042,
       maskMove550)]⟩,
     ⟨(blockIndex 30), (blockIndex 91), mark30, mark91, template155, [
       (EN.Certificate.SharedKeys.v07486, maskMove279), (EN.Certificate.SharedKeys.v07899,
       maskMove550)]⟩,
     ⟨(blockIndex 30), (blockIndex 92), mark30, mark92, template155, [
       (EN.Certificate.SharedKeys.v07548, maskMove279), (EN.Certificate.SharedKeys.v08010,
       maskMove549)]⟩,
     ⟨(blockIndex 30), (blockIndex 93), mark30, mark93, template155, [
       (EN.Certificate.SharedKeys.v07516, maskMove281), (EN.Certificate.SharedKeys.v07937,
       maskMove550)]⟩,
     ⟨(blockIndex 30), (blockIndex 94), mark30, mark94, template155, [
       (EN.Certificate.SharedKeys.v07542, maskMove279), (EN.Certificate.SharedKeys.v08002,
       maskMove550)]⟩,
     ⟨(blockIndex 31), (blockIndex 31), mark31, mark31, template142, [
       (EN.Certificate.SharedKeys.v03890, maskMove136), (EN.Certificate.SharedKeys.v04545,
       maskMove403)]⟩,
     ⟨(blockIndex 31), (blockIndex 32), mark31, mark32, template144, [
       (EN.Certificate.SharedKeys.v04045, maskMove138), (EN.Certificate.SharedKeys.v04615,
       maskMove405)]⟩,
     ⟨(blockIndex 31), (blockIndex 33), mark31, mark33, template144, [
       (EN.Certificate.SharedKeys.v03993, maskMove139), (EN.Certificate.SharedKeys.v04585,
       maskMove407)]⟩,
     ⟨(blockIndex 31), (blockIndex 34), mark31, mark34, template144, [
       (EN.Certificate.SharedKeys.v04044, maskMove139), (EN.Certificate.SharedKeys.v04614,
       maskMove407)]⟩,
     ⟨(blockIndex 31), (blockIndex 35), mark31, mark35, template144, [
       (EN.Certificate.SharedKeys.v04018, maskMove139), (EN.Certificate.SharedKeys.v04591,
       maskMove408)]⟩,
     ⟨(blockIndex 31), (blockIndex 36), mark31, mark36, template144, [
       (EN.Certificate.SharedKeys.v04057, maskMove139), (EN.Certificate.SharedKeys.v04626,
       maskMove407)]⟩,
     ⟨(blockIndex 31), (blockIndex 37), mark31, mark37, template145, [
       (EN.Certificate.SharedKeys.v05033, maskMove144), (EN.Certificate.SharedKeys.v06293,
       maskMove417)]⟩,
     ⟨(blockIndex 31), (blockIndex 38), mark31, mark38, template145, [
       (EN.Certificate.SharedKeys.v05005, maskMove145), (EN.Certificate.SharedKeys.v06251,
       maskMove417)]⟩,
     ⟨(blockIndex 31), (blockIndex 39), mark31, mark39, template145, [
       (EN.Certificate.SharedKeys.v05053, maskMove144), (EN.Certificate.SharedKeys.v06328,
       maskMove417)]⟩,
     ⟨(blockIndex 31), (blockIndex 40), mark31, mark40, template145, [
       (EN.Certificate.SharedKeys.v05059, maskMove145), (EN.Certificate.SharedKeys.v06391,
       maskMove417)]⟩,
     ⟨(blockIndex 31), (blockIndex 41), mark31, mark41, template145, [
       (EN.Certificate.SharedKeys.v05023, maskMove145), (EN.Certificate.SharedKeys.v06356,
       maskMove417)]⟩] (by checked_rfl)

end Representatives1504

end EN.Certificate.ReplayFlagActions.Block312
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock312.B0003 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives1536


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 42), mark31, mark42, template146, [
      (EN.Certificate.SharedKeys.v05328, maskMove147), (EN.Certificate.SharedKeys.v06545,
      maskMove420)]⟩,
     ⟨(blockIndex 31), (blockIndex 43), mark31, mark43, template146, [
       (EN.Certificate.SharedKeys.v05251, maskMove147), (EN.Certificate.SharedKeys.v06503,
       maskMove420)]⟩,
     ⟨(blockIndex 31), (blockIndex 44), mark31, mark44, template146, [
       (EN.Certificate.SharedKeys.v05356, maskMove147), (EN.Certificate.SharedKeys.v06580,
       maskMove420)]⟩,
     ⟨(blockIndex 31), (blockIndex 45), mark31, mark45, template146, [
       (EN.Certificate.SharedKeys.v05293, maskMove147), (EN.Certificate.SharedKeys.v06454,
       maskMove420)]⟩,
     ⟨(blockIndex 31), (blockIndex 46), mark31, mark46, template146, [
       (EN.Certificate.SharedKeys.v05398, maskMove147), (EN.Certificate.SharedKeys.v06643,
       maskMove420)]⟩,
     ⟨(blockIndex 31), (blockIndex 47), mark31, mark47, template146, [
       (EN.Certificate.SharedKeys.v05377, maskMove147), (EN.Certificate.SharedKeys.v06608,
       maskMove420)]⟩,
     ⟨(blockIndex 31), (blockIndex 48), mark31, mark48, template147, [
       (EN.Certificate.SharedKeys.v00843, maskMove25)]⟩,
     ⟨(blockIndex 31), (blockIndex 49), mark31, mark49, template148, [
       (EN.Certificate.SharedKeys.v04733, maskMove189), (EN.Certificate.SharedKeys.v05460,
       maskMove454)]⟩,
     ⟨(blockIndex 31), (blockIndex 50), mark31, mark50, template147, [
       (EN.Certificate.SharedKeys.v00789, maskMove25)]⟩,
     ⟨(blockIndex 31), (blockIndex 51), mark31, mark51, template148, [
       (EN.Certificate.SharedKeys.v04714, maskMove189), (EN.Certificate.SharedKeys.v05443,
       maskMove453)]⟩,
     ⟨(blockIndex 31), (blockIndex 52), mark31, mark52, template147, [
       (EN.Certificate.SharedKeys.v00843, maskMove26)]⟩,
     ⟨(blockIndex 31), (blockIndex 53), mark31, mark53, template148, [
       (EN.Certificate.SharedKeys.v04721, maskMove190), (EN.Certificate.SharedKeys.v05436,
       maskMove454)]⟩,
     ⟨(blockIndex 31), (blockIndex 54), mark31, mark54, template148, [
       (EN.Certificate.SharedKeys.v04747, maskMove189), (EN.Certificate.SharedKeys.v05486,
       maskMove454)]⟩,
     ⟨(blockIndex 31), (blockIndex 55), mark31, mark55, template149, [
       (EN.Certificate.SharedKeys.v04823, maskMove193), (EN.Certificate.SharedKeys.v05638,
       maskMove456)]⟩,
     ⟨(blockIndex 31), (blockIndex 56), mark31, mark56, template149, [
       (EN.Certificate.SharedKeys.v04771, maskMove193), (EN.Certificate.SharedKeys.v05575,
       maskMove456)]⟩,
     ⟨(blockIndex 31), (blockIndex 57), mark31, mark57, template149, [
       (EN.Certificate.SharedKeys.v04803, maskMove193), (EN.Certificate.SharedKeys.v05610,
       maskMove456)]⟩,
     ⟨(blockIndex 31), (blockIndex 58), mark31, mark58, template149, [
       (EN.Certificate.SharedKeys.v04803, maskMove194), (EN.Certificate.SharedKeys.v05533,
       maskMove456)]⟩,
     ⟨(blockIndex 31), (blockIndex 59), mark31, mark59, template149, [
       (EN.Certificate.SharedKeys.v04841, maskMove193), (EN.Certificate.SharedKeys.v05673,
       maskMove456)]⟩,
     ⟨(blockIndex 31), (blockIndex 60), mark31, mark60, template150, [
       (EN.Certificate.SharedKeys.v07066, maskMove214), (EN.Certificate.SharedKeys.v07618,
       maskMove471)]⟩,
     ⟨(blockIndex 31), (blockIndex 61), mark31, mark61, template150, [
       (EN.Certificate.SharedKeys.v07032, maskMove215), (EN.Certificate.SharedKeys.v07589,
       maskMove472)]⟩,
     ⟨(blockIndex 31), (blockIndex 62), mark31, mark62, template150, [
       (EN.Certificate.SharedKeys.v07065, maskMove215), (EN.Certificate.SharedKeys.v07617,
       maskMove472)]⟩,
     ⟨(blockIndex 31), (blockIndex 63), mark31, mark63, template150, [
       (EN.Certificate.SharedKeys.v07086, maskMove214), (EN.Certificate.SharedKeys.v07618,
       maskMove473)]⟩,
     ⟨(blockIndex 31), (blockIndex 64), mark31, mark64, template150, [
       (EN.Certificate.SharedKeys.v07085, maskMove215), (EN.Certificate.SharedKeys.v07617,
       maskMove474)]⟩,
     ⟨(blockIndex 31), (blockIndex 65), mark31, mark65, template151, [
       (EN.Certificate.SharedKeys.v07184, maskMove220), (EN.Certificate.SharedKeys.v07702,
       maskMove477)]⟩,
     ⟨(blockIndex 31), (blockIndex 66), mark31, mark66, template151, [
       (EN.Certificate.SharedKeys.v07150, maskMove221), (EN.Certificate.SharedKeys.v07673,
       maskMove478)]⟩,
     ⟨(blockIndex 31), (blockIndex 67), mark31, mark67, template151, [
       (EN.Certificate.SharedKeys.v07183, maskMove221), (EN.Certificate.SharedKeys.v07701,
       maskMove478)]⟩,
     ⟨(blockIndex 31), (blockIndex 68), mark31, mark68, template151, [
       (EN.Certificate.SharedKeys.v07124, maskMove221), (EN.Certificate.SharedKeys.v07645,
       maskMove478)]⟩,
     ⟨(blockIndex 31), (blockIndex 69), mark31, mark69, template151, [
       (EN.Certificate.SharedKeys.v07204, maskMove220), (EN.Certificate.SharedKeys.v07702,
       maskMove479)]⟩,
     ⟨(blockIndex 31), (blockIndex 70), mark31, mark70, template151, [
       (EN.Certificate.SharedKeys.v07203, maskMove221), (EN.Certificate.SharedKeys.v07701,
       maskMove480)]⟩,
     ⟨(blockIndex 31), (blockIndex 71), mark31, mark71, template152, [
       (EN.Certificate.SharedKeys.v05052, maskMove258), (EN.Certificate.SharedKeys.v06327,
       maskMove529)]⟩,
     ⟨(blockIndex 31), (blockIndex 72), mark31, mark72, template152, [
       (EN.Certificate.SharedKeys.v05003, maskMove259), (EN.Certificate.SharedKeys.v06250,
       maskMove529)]⟩,
     ⟨(blockIndex 31), (blockIndex 73), mark31, mark73, template152, [
       (EN.Certificate.SharedKeys.v05031, maskMove258), (EN.Certificate.SharedKeys.v06292,
       maskMove529)]⟩] (by checked_rfl)

end Representatives1536

namespace Representatives1568


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 74), mark31, mark74, template152, [
      (EN.Certificate.SharedKeys.v05021, maskMove259), (EN.Certificate.SharedKeys.v06355,
      maskMove529)]⟩,
     ⟨(blockIndex 31), (blockIndex 75), mark31, mark75, template152, [
       (EN.Certificate.SharedKeys.v05057, maskMove259), (EN.Certificate.SharedKeys.v06390,
       maskMove529)]⟩,
     ⟨(blockIndex 31), (blockIndex 76), mark31, mark76, template153, [
       (EN.Certificate.SharedKeys.v05354, maskMove261), (EN.Certificate.SharedKeys.v06579,
       maskMove532)]⟩,
     ⟨(blockIndex 31), (blockIndex 77), mark31, mark77, template153, [
       (EN.Certificate.SharedKeys.v05249, maskMove261), (EN.Certificate.SharedKeys.v06502,
       maskMove532)]⟩,
     ⟨(blockIndex 31), (blockIndex 78), mark31, mark78, template153, [
       (EN.Certificate.SharedKeys.v05326, maskMove261), (EN.Certificate.SharedKeys.v06544,
       maskMove532)]⟩,
     ⟨(blockIndex 31), (blockIndex 79), mark31, mark79, template153, [
       (EN.Certificate.SharedKeys.v05291, maskMove261), (EN.Certificate.SharedKeys.v06453,
       maskMove532)]⟩,
     ⟨(blockIndex 31), (blockIndex 80), mark31, mark80, template153, [
       (EN.Certificate.SharedKeys.v05375, maskMove261), (EN.Certificate.SharedKeys.v06607,
       maskMove532)]⟩,
     ⟨(blockIndex 31), (blockIndex 81), mark31, mark81, template153, [
       (EN.Certificate.SharedKeys.v05396, maskMove261), (EN.Certificate.SharedKeys.v06642,
       maskMove532)]⟩,
     ⟨(blockIndex 31), (blockIndex 82), mark31, mark82, template154, [
       (EN.Certificate.SharedKeys.v07464, maskMove272), (EN.Certificate.SharedKeys.v07856,
       maskMove541)]⟩,
     ⟨(blockIndex 31), (blockIndex 83), mark31, mark83, template154, [
       (EN.Certificate.SharedKeys.v07433, maskMove273), (EN.Certificate.SharedKeys.v07836,
       maskMove542)]⟩,
     ⟨(blockIndex 31), (blockIndex 84), mark31, mark84, template154, [
       (EN.Certificate.SharedKeys.v07463, maskMove273), (EN.Certificate.SharedKeys.v07855,
       maskMove542)]⟩,
     ⟨(blockIndex 31), (blockIndex 85), mark31, mark85, template154, [
       (EN.Certificate.SharedKeys.v07464, maskMove274), (EN.Certificate.SharedKeys.v07817,
       maskMove541)]⟩,
     ⟨(blockIndex 31), (blockIndex 86), mark31, mark86, template154, [
       (EN.Certificate.SharedKeys.v07433, maskMove275), (EN.Certificate.SharedKeys.v07744,
       maskMove542)]⟩,
     ⟨(blockIndex 31), (blockIndex 87), mark31, mark87, template154, [
       (EN.Certificate.SharedKeys.v07463, maskMove275), (EN.Certificate.SharedKeys.v07816,
       maskMove542)]⟩,
     ⟨(blockIndex 31), (blockIndex 88), mark31, mark88, template155, [
       (EN.Certificate.SharedKeys.v07554, maskMove278), (EN.Certificate.SharedKeys.v08056,
       maskMove549)]⟩,
     ⟨(blockIndex 31), (blockIndex 89), mark31, mark89, template155, [
       (EN.Certificate.SharedKeys.v07523, maskMove279), (EN.Certificate.SharedKeys.v08036,
       maskMove550)]⟩,
     ⟨(blockIndex 31), (blockIndex 90), mark31, mark90, template155, [
       (EN.Certificate.SharedKeys.v07553, maskMove279), (EN.Certificate.SharedKeys.v08055,
       maskMove550)]⟩,
     ⟨(blockIndex 31), (blockIndex 91), mark31, mark91, template155, [
       (EN.Certificate.SharedKeys.v07493, maskMove279), (EN.Certificate.SharedKeys.v07906,
       maskMove550)]⟩,
     ⟨(blockIndex 31), (blockIndex 92), mark31, mark92, template155, [
       (EN.Certificate.SharedKeys.v07554, maskMove280), (EN.Certificate.SharedKeys.v08017,
       maskMove549)]⟩,
     ⟨(blockIndex 31), (blockIndex 93), mark31, mark93, template155, [
       (EN.Certificate.SharedKeys.v07523, maskMove281), (EN.Certificate.SharedKeys.v07944,
       maskMove550)]⟩,
     ⟨(blockIndex 31), (blockIndex 94), mark31, mark94, template155, [
       (EN.Certificate.SharedKeys.v07553, maskMove281), (EN.Certificate.SharedKeys.v08016,
       maskMove550)]⟩,
     ⟨(blockIndex 32), (blockIndex 32), mark32, mark32, template156, [
       (EN.Certificate.SharedKeys.v04182, maskMove140), (EN.Certificate.SharedKeys.v04671,
       maskMove409)]⟩,
     ⟨(blockIndex 32), (blockIndex 33), mark32, mark33, template156, [
       (EN.Certificate.SharedKeys.v04140, maskMove140), (EN.Certificate.SharedKeys.v04654,
       maskMove409)]⟩,
     ⟨(blockIndex 32), (blockIndex 34), mark32, mark34, template156, [
       (EN.Certificate.SharedKeys.v04187, maskMove142), (EN.Certificate.SharedKeys.v04675,
       maskMove412)]⟩,
     ⟨(blockIndex 32), (blockIndex 35), mark32, mark35, template156, [
       (EN.Certificate.SharedKeys.v04163, maskMove141), (EN.Certificate.SharedKeys.v04654,
       maskMove411)]⟩,
     ⟨(blockIndex 32), (blockIndex 36), mark32, mark36, template156, [
       (EN.Certificate.SharedKeys.v04193, maskMove141), (EN.Certificate.SharedKeys.v04680,
       maskMove410)]⟩,
     ⟨(blockIndex 32), (blockIndex 37), mark32, mark37, template157, [
       (EN.Certificate.SharedKeys.v05542, maskMove146), (EN.Certificate.SharedKeys.v06712,
       maskMove418)]⟩,
     ⟨(blockIndex 32), (blockIndex 38), mark32, mark38, template157, [
       (EN.Certificate.SharedKeys.v05500, maskMove146), (EN.Certificate.SharedKeys.v06670,
       maskMove418)]⟩,
     ⟨(blockIndex 32), (blockIndex 39), mark32, mark39, template157, [
       (EN.Certificate.SharedKeys.v05556, maskMove146), (EN.Certificate.SharedKeys.v06718,
       maskMove418)]⟩,
     ⟨(blockIndex 32), (blockIndex 40), mark32, mark40, template157, [
       (EN.Certificate.SharedKeys.v05577, maskMove146), (EN.Certificate.SharedKeys.v06731,
       maskMove418)]⟩,
     ⟨(blockIndex 32), (blockIndex 41), mark32, mark41, template157, [
       (EN.Certificate.SharedKeys.v05563, maskMove146), (EN.Certificate.SharedKeys.v06724,
       maskMove418)]⟩,
     ⟨(blockIndex 32), (blockIndex 42), mark32, mark42, template158, [
       (EN.Certificate.SharedKeys.v05743, maskMove148), (EN.Certificate.SharedKeys.v06912,
       maskMove421)]⟩] (by checked_rfl)

end Representatives1568

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives1600


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 43), mark32, mark43, template158, [
      (EN.Certificate.SharedKeys.v05701, maskMove148), (EN.Certificate.SharedKeys.v06870,
      maskMove421)]⟩,
     ⟨(blockIndex 32), (blockIndex 44), mark32, mark44, template158, [
       (EN.Certificate.SharedKeys.v05755, maskMove148), (EN.Certificate.SharedKeys.v06918,
       maskMove421)]⟩,
     ⟨(blockIndex 32), (blockIndex 45), mark32, mark45, template158, [
       (EN.Certificate.SharedKeys.v05707, maskMove149), (EN.Certificate.SharedKeys.v06826,
       maskMove421)]⟩,
     ⟨(blockIndex 32), (blockIndex 46), mark32, mark46, template158, [
       (EN.Certificate.SharedKeys.v05776, maskMove148), (EN.Certificate.SharedKeys.v06931,
       maskMove421)]⟩,
     ⟨(blockIndex 32), (blockIndex 47), mark32, mark47, template158, [
       (EN.Certificate.SharedKeys.v05762, maskMove148), (EN.Certificate.SharedKeys.v06924,
       maskMove421)]⟩,
     ⟨(blockIndex 32), (blockIndex 48), mark32, mark48, template159, [
       (EN.Certificate.SharedKeys.v00945, maskMove27)]⟩,
     ⟨(blockIndex 32), (blockIndex 49), mark32, mark49, template160, [
       (EN.Certificate.SharedKeys.v04817, maskMove191), (EN.Certificate.SharedKeys.v05617,
       maskMove455)]⟩,
     ⟨(blockIndex 32), (blockIndex 50), mark32, mark50, template159, [
       (EN.Certificate.SharedKeys.v00908, maskMove27)]⟩,
     ⟨(blockIndex 32), (blockIndex 51), mark32, mark51, template160, [
       (EN.Certificate.SharedKeys.v04796, maskMove191), (EN.Certificate.SharedKeys.v05589,
       maskMove455)]⟩,
     ⟨(blockIndex 32), (blockIndex 52), mark32, mark52, template159, [
       (EN.Certificate.SharedKeys.v00960, maskMove27)]⟩,
     ⟨(blockIndex 32), (blockIndex 53), mark32, mark53, template160, [
       (EN.Certificate.SharedKeys.v04765, maskMove191), (EN.Certificate.SharedKeys.v05554,
       maskMove455)]⟩,
     ⟨(blockIndex 32), (blockIndex 54), mark32, mark54, template160, [
       (EN.Certificate.SharedKeys.v04823, maskMove191), (EN.Certificate.SharedKeys.v05638,
       maskMove455)]⟩,
     ⟨(blockIndex 32), (blockIndex 55), mark32, mark55, template161, [
       (EN.Certificate.SharedKeys.v04887, maskMove197), (EN.Certificate.SharedKeys.v05781,
       maskMove458)]⟩,
     ⟨(blockIndex 32), (blockIndex 56), mark32, mark56, template161, [
       (EN.Certificate.SharedKeys.v04869, maskMove195), (EN.Certificate.SharedKeys.v05753,
       maskMove457)]⟩,
     ⟨(blockIndex 32), (blockIndex 57), mark32, mark57, template161, [
       (EN.Certificate.SharedKeys.v04869, maskMove197), (EN.Certificate.SharedKeys.v05753,
       maskMove458)]⟩,
     ⟨(blockIndex 32), (blockIndex 58), mark32, mark58, template161, [
       (EN.Certificate.SharedKeys.v04869, maskMove198), (EN.Certificate.SharedKeys.v05713,
       maskMove457)]⟩,
     ⟨(blockIndex 32), (blockIndex 59), mark32, mark59, template161, [
       (EN.Certificate.SharedKeys.v04891, maskMove197), (EN.Certificate.SharedKeys.v05791,
       maskMove457)]⟩,
     ⟨(blockIndex 32), (blockIndex 60), mark32, mark60, template162, [
       (EN.Certificate.SharedKeys.v07248, maskMove216), (EN.Certificate.SharedKeys.v07783,
       maskMove475)]⟩,
     ⟨(blockIndex 32), (blockIndex 61), mark32, mark61, template162, [
       (EN.Certificate.SharedKeys.v07228, maskMove216), (EN.Certificate.SharedKeys.v07757,
       maskMove475)]⟩,
     ⟨(blockIndex 32), (blockIndex 62), mark32, mark62, template162, [
       (EN.Certificate.SharedKeys.v07253, maskMove218), (EN.Certificate.SharedKeys.v07789,
       maskMove476)]⟩,
     ⟨(blockIndex 32), (blockIndex 63), mark32, mark63, template162, [
       (EN.Certificate.SharedKeys.v07259, maskMove216), (EN.Certificate.SharedKeys.v07803,
       maskMove475)]⟩,
     ⟨(blockIndex 32), (blockIndex 64), mark32, mark64, template162, [
       (EN.Certificate.SharedKeys.v07265, maskMove216), (EN.Certificate.SharedKeys.v07810,
       maskMove475)]⟩,
     ⟨(blockIndex 32), (blockIndex 65), mark32, mark65, template163, [
       (EN.Certificate.SharedKeys.v07358, maskMove222), (EN.Certificate.SharedKeys.v07983,
       maskMove481)]⟩,
     ⟨(blockIndex 32), (blockIndex 66), mark32, mark66, template163, [
       (EN.Certificate.SharedKeys.v07338, maskMove222), (EN.Certificate.SharedKeys.v07957,
       maskMove481)]⟩,
     ⟨(blockIndex 32), (blockIndex 67), mark32, mark67, template163, [
       (EN.Certificate.SharedKeys.v07363, maskMove224), (EN.Certificate.SharedKeys.v07989,
       maskMove482)]⟩,
     ⟨(blockIndex 32), (blockIndex 68), mark32, mark68, template163, [
       (EN.Certificate.SharedKeys.v07310, maskMove222), (EN.Certificate.SharedKeys.v07887,
       maskMove481)]⟩,
     ⟨(blockIndex 32), (blockIndex 69), mark32, mark69, template163, [
       (EN.Certificate.SharedKeys.v07369, maskMove222), (EN.Certificate.SharedKeys.v08003,
       maskMove481)]⟩,
     ⟨(blockIndex 32), (blockIndex 70), mark32, mark70, template163, [
       (EN.Certificate.SharedKeys.v07375, maskMove222), (EN.Certificate.SharedKeys.v08010,
       maskMove481)]⟩,
     ⟨(blockIndex 32), (blockIndex 71), mark32, mark71, template164, [
       (EN.Certificate.SharedKeys.v05617, maskMove260), (EN.Certificate.SharedKeys.v06742,
       maskMove530)]⟩,
     ⟨(blockIndex 32), (blockIndex 72), mark32, mark72, template164, [
       (EN.Certificate.SharedKeys.v05512, maskMove260), (EN.Certificate.SharedKeys.v06676,
       maskMove530)]⟩,
     ⟨(blockIndex 32), (blockIndex 73), mark32, mark73, template164, [
       (EN.Certificate.SharedKeys.v05554, maskMove260), (EN.Certificate.SharedKeys.v06717,
       maskMove530)]⟩,
     ⟨(blockIndex 32), (blockIndex 74), mark32, mark74, template164, [
       (EN.Certificate.SharedKeys.v05624, maskMove260), (EN.Certificate.SharedKeys.v06748,
       maskMove530)]⟩] (by checked_rfl)

end Representatives1600

namespace Representatives1632


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 75), mark32, mark75, template164, [
      (EN.Certificate.SharedKeys.v05638, maskMove260), (EN.Certificate.SharedKeys.v06755,
      maskMove530)]⟩,
     ⟨(blockIndex 32), (blockIndex 76), mark32, mark76, template165, [
       (EN.Certificate.SharedKeys.v05781, maskMove262), (EN.Certificate.SharedKeys.v06942,
       maskMove533)]⟩,
     ⟨(blockIndex 32), (blockIndex 77), mark32, mark77, template165, [
       (EN.Certificate.SharedKeys.v05713, maskMove262), (EN.Certificate.SharedKeys.v06876,
       maskMove533)]⟩,
     ⟨(blockIndex 32), (blockIndex 78), mark32, mark78, template165, [
       (EN.Certificate.SharedKeys.v05753, maskMove262), (EN.Certificate.SharedKeys.v06917,
       maskMove533)]⟩,
     ⟨(blockIndex 32), (blockIndex 79), mark32, mark79, template165, [
       (EN.Certificate.SharedKeys.v05713, maskMove263), (EN.Certificate.SharedKeys.v06831,
       maskMove533)]⟩,
     ⟨(blockIndex 32), (blockIndex 80), mark32, mark80, template165, [
       (EN.Certificate.SharedKeys.v05786, maskMove262), (EN.Certificate.SharedKeys.v06948,
       maskMove533)]⟩,
     ⟨(blockIndex 32), (blockIndex 81), mark32, mark81, template165, [
       (EN.Certificate.SharedKeys.v05791, maskMove263), (EN.Certificate.SharedKeys.v06955,
       maskMove533)]⟩,
     ⟨(blockIndex 32), (blockIndex 82), mark32, mark82, template166, [
       (EN.Certificate.SharedKeys.v07783, maskMove276), (EN.Certificate.SharedKeys.v08109,
       maskMove543)]⟩,
     ⟨(blockIndex 32), (blockIndex 83), mark32, mark83, template166, [
       (EN.Certificate.SharedKeys.v07725, maskMove276), (EN.Certificate.SharedKeys.v08080,
       maskMove543)]⟩,
     ⟨(blockIndex 32), (blockIndex 84), mark32, mark84, template166, [
       (EN.Certificate.SharedKeys.v07789, maskMove277), (EN.Certificate.SharedKeys.v08114,
       maskMove545)]⟩,
     ⟨(blockIndex 32), (blockIndex 85), mark32, mark85, template166, [
       (EN.Certificate.SharedKeys.v07803, maskMove276), (EN.Certificate.SharedKeys.v08120,
       maskMove543)]⟩,
     ⟨(blockIndex 32), (blockIndex 86), mark32, mark86, template166, [
       (EN.Certificate.SharedKeys.v07796, maskMove276), (EN.Certificate.SharedKeys.v08096,
       maskMove547)]⟩,
     ⟨(blockIndex 32), (blockIndex 87), mark32, mark87, template166, [
       (EN.Certificate.SharedKeys.v07810, maskMove276), (EN.Certificate.SharedKeys.v08124,
       maskMove548)]⟩,
     ⟨(blockIndex 32), (blockIndex 88), mark32, mark88, template167, [
       (EN.Certificate.SharedKeys.v07983, maskMove282), (EN.Certificate.SharedKeys.v08199,
       maskMove551)]⟩,
     ⟨(blockIndex 32), (blockIndex 89), mark32, mark89, template167, [
       (EN.Certificate.SharedKeys.v07925, maskMove282), (EN.Certificate.SharedKeys.v08170,
       maskMove551)]⟩,
     ⟨(blockIndex 32), (blockIndex 90), mark32, mark90, template167, [
       (EN.Certificate.SharedKeys.v07989, maskMove283), (EN.Certificate.SharedKeys.v08204,
       maskMove553)]⟩,
     ⟨(blockIndex 32), (blockIndex 91), mark32, mark91, template167, [
       (EN.Certificate.SharedKeys.v07887, maskMove282), (EN.Certificate.SharedKeys.v08149,
       maskMove551)]⟩,
     ⟨(blockIndex 32), (blockIndex 92), mark32, mark92, template167, [
       (EN.Certificate.SharedKeys.v08003, maskMove282), (EN.Certificate.SharedKeys.v08210,
       maskMove551)]⟩,
     ⟨(blockIndex 32), (blockIndex 93), mark32, mark93, template167, [
       (EN.Certificate.SharedKeys.v07996, maskMove282), (EN.Certificate.SharedKeys.v08186,
       maskMove555)]⟩,
     ⟨(blockIndex 32), (blockIndex 94), mark32, mark94, template167, [
       (EN.Certificate.SharedKeys.v08010, maskMove282), (EN.Certificate.SharedKeys.v08214,
       maskMove556)]⟩,
     ⟨(blockIndex 33), (blockIndex 33), mark33, mark33, template156, [
       (EN.Certificate.SharedKeys.v04128, maskMove142), (EN.Certificate.SharedKeys.v04643,
       maskMove412)]⟩,
     ⟨(blockIndex 33), (blockIndex 34), mark33, mark34, template156, [
       (EN.Certificate.SharedKeys.v04139, maskMove142), (EN.Certificate.SharedKeys.v04653,
       maskMove412)]⟩,
     ⟨(blockIndex 33), (blockIndex 35), mark33, mark35, template156, [
       (EN.Certificate.SharedKeys.v04133, maskMove143), (EN.Certificate.SharedKeys.v04648,
       maskMove413)]⟩,
     ⟨(blockIndex 33), (blockIndex 36), mark33, mark36, template156, [
       (EN.Certificate.SharedKeys.v04145, maskMove143), (EN.Certificate.SharedKeys.v04659,
       maskMove413)]⟩,
     ⟨(blockIndex 33), (blockIndex 37), mark33, mark37, template157, [
       (EN.Certificate.SharedKeys.v05500, maskMove146), (EN.Certificate.SharedKeys.v06670,
       maskMove418)]⟩,
     ⟨(blockIndex 33), (blockIndex 38), mark33, mark38, template157, [
       (EN.Certificate.SharedKeys.v05493, maskMove146), (EN.Certificate.SharedKeys.v06657,
       maskMove418)]⟩,
     ⟨(blockIndex 33), (blockIndex 39), mark33, mark39, template157, [
       (EN.Certificate.SharedKeys.v05514, maskMove146), (EN.Certificate.SharedKeys.v06677,
       maskMove418)]⟩,
     ⟨(blockIndex 33), (blockIndex 40), mark33, mark40, template157, [
       (EN.Certificate.SharedKeys.v05535, maskMove146), (EN.Certificate.SharedKeys.v06698,
       maskMove418)]⟩,
     ⟨(blockIndex 33), (blockIndex 41), mark33, mark41, template157, [
       (EN.Certificate.SharedKeys.v05521, maskMove146), (EN.Certificate.SharedKeys.v06684,
       maskMove418)]⟩,
     ⟨(blockIndex 33), (blockIndex 42), mark33, mark42, template158, [
       (EN.Certificate.SharedKeys.v05701, maskMove148), (EN.Certificate.SharedKeys.v06870,
       maskMove421)]⟩,
     ⟨(blockIndex 33), (blockIndex 43), mark33, mark43, template158, [
       (EN.Certificate.SharedKeys.v05689, maskMove148), (EN.Certificate.SharedKeys.v06857,
       maskMove421)]⟩,
     ⟨(blockIndex 33), (blockIndex 44), mark33, mark44, template158, [
       (EN.Certificate.SharedKeys.v05715, maskMove148), (EN.Certificate.SharedKeys.v06877,
       maskMove421)]⟩] (by checked_rfl)

end Representatives1632

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives1664


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 45), mark33, mark45, template158, [
      (EN.Certificate.SharedKeys.v05695, maskMove149), (EN.Certificate.SharedKeys.v06819,
      maskMove421)]⟩,
     ⟨(blockIndex 33), (blockIndex 46), mark33, mark46, template158, [
       (EN.Certificate.SharedKeys.v05736, maskMove148), (EN.Certificate.SharedKeys.v06898,
       maskMove421)]⟩,
     ⟨(blockIndex 33), (blockIndex 47), mark33, mark47, template158, [
       (EN.Certificate.SharedKeys.v05722, maskMove148), (EN.Certificate.SharedKeys.v06884,
       maskMove421)]⟩,
     ⟨(blockIndex 33), (blockIndex 48), mark33, mark48, template159, [
       (EN.Certificate.SharedKeys.v00908, maskMove27)]⟩,
     ⟨(blockIndex 33), (blockIndex 49), mark33, mark49, template160, [
       (EN.Certificate.SharedKeys.v04796, maskMove191), (EN.Certificate.SharedKeys.v05589,
       maskMove455)]⟩,
     ⟨(blockIndex 33), (blockIndex 50), mark33, mark50, template159, [
       (EN.Certificate.SharedKeys.v00879, maskMove27)]⟩,
     ⟨(blockIndex 33), (blockIndex 51), mark33, mark51, template160, [
       (EN.Certificate.SharedKeys.v04783, maskMove191), (EN.Certificate.SharedKeys.v05582,
       maskMove455)]⟩,
     ⟨(blockIndex 33), (blockIndex 52), mark33, mark52, template159, [
       (EN.Certificate.SharedKeys.v00908, maskMove29)]⟩,
     ⟨(blockIndex 33), (blockIndex 53), mark33, mark53, template160, [
       (EN.Certificate.SharedKeys.v04758, maskMove191), (EN.Certificate.SharedKeys.v05547,
       maskMove455)]⟩,
     ⟨(blockIndex 33), (blockIndex 54), mark33, mark54, template160, [
       (EN.Certificate.SharedKeys.v04803, maskMove191), (EN.Certificate.SharedKeys.v05610,
       maskMove455)]⟩,
     ⟨(blockIndex 33), (blockIndex 55), mark33, mark55, template161, [
       (EN.Certificate.SharedKeys.v04869, maskMove195), (EN.Certificate.SharedKeys.v05753,
       maskMove457)]⟩,
     ⟨(blockIndex 33), (blockIndex 56), mark33, mark56, template161, [
       (EN.Certificate.SharedKeys.v04853, maskMove195), (EN.Certificate.SharedKeys.v05741,
       maskMove457)]⟩,
     ⟨(blockIndex 33), (blockIndex 57), mark33, mark57, template161, [
       (EN.Certificate.SharedKeys.v04859, maskMove197), (EN.Certificate.SharedKeys.v05748,
       maskMove458)]⟩,
     ⟨(blockIndex 33), (blockIndex 58), mark33, mark58, template161, [
       (EN.Certificate.SharedKeys.v04859, maskMove196), (EN.Certificate.SharedKeys.v05699,
       maskMove457)]⟩,
     ⟨(blockIndex 33), (blockIndex 59), mark33, mark59, template161, [
       (EN.Certificate.SharedKeys.v04881, maskMove195), (EN.Certificate.SharedKeys.v05767,
       maskMove457)]⟩,
     ⟨(blockIndex 33), (blockIndex 60), mark33, mark60, template162, [
       (EN.Certificate.SharedKeys.v07228, maskMove216), (EN.Certificate.SharedKeys.v07757,
       maskMove475)]⟩,
     ⟨(blockIndex 33), (blockIndex 61), mark33, mark61, template162, [
       (EN.Certificate.SharedKeys.v07216, maskMove218), (EN.Certificate.SharedKeys.v07750,
       maskMove476)]⟩,
     ⟨(blockIndex 33), (blockIndex 62), mark33, mark62, template162, [
       (EN.Certificate.SharedKeys.v07227, maskMove218), (EN.Certificate.SharedKeys.v07756,
       maskMove476)]⟩,
     ⟨(blockIndex 33), (blockIndex 63), mark33, mark63, template162, [
       (EN.Certificate.SharedKeys.v07235, maskMove216), (EN.Certificate.SharedKeys.v07770,
       maskMove475)]⟩,
     ⟨(blockIndex 33), (blockIndex 64), mark33, mark64, template162, [
       (EN.Certificate.SharedKeys.v07234, maskMove218), (EN.Certificate.SharedKeys.v07769,
       maskMove476)]⟩,
     ⟨(blockIndex 33), (blockIndex 65), mark33, mark65, template163, [
       (EN.Certificate.SharedKeys.v07338, maskMove222), (EN.Certificate.SharedKeys.v07957,
       maskMove481)]⟩,
     ⟨(blockIndex 33), (blockIndex 66), mark33, mark66, template163, [
       (EN.Certificate.SharedKeys.v07326, maskMove224), (EN.Certificate.SharedKeys.v07950,
       maskMove482)]⟩,
     ⟨(blockIndex 33), (blockIndex 67), mark33, mark67, template163, [
       (EN.Certificate.SharedKeys.v07337, maskMove224), (EN.Certificate.SharedKeys.v07956,
       maskMove482)]⟩,
     ⟨(blockIndex 33), (blockIndex 68), mark33, mark68, template163, [
       (EN.Certificate.SharedKeys.v07303, maskMove224), (EN.Certificate.SharedKeys.v07880,
       maskMove482)]⟩,
     ⟨(blockIndex 33), (blockIndex 69), mark33, mark69, template163, [
       (EN.Certificate.SharedKeys.v07345, maskMove222), (EN.Certificate.SharedKeys.v07970,
       maskMove481)]⟩,
     ⟨(blockIndex 33), (blockIndex 70), mark33, mark70, template163, [
       (EN.Certificate.SharedKeys.v07344, maskMove224), (EN.Certificate.SharedKeys.v07969,
       maskMove482)]⟩,
     ⟨(blockIndex 33), (blockIndex 71), mark33, mark71, template164, [
       (EN.Certificate.SharedKeys.v05512, maskMove260), (EN.Certificate.SharedKeys.v06676,
       maskMove530)]⟩,
     ⟨(blockIndex 33), (blockIndex 72), mark33, mark72, template164, [
       (EN.Certificate.SharedKeys.v05491, maskMove260), (EN.Certificate.SharedKeys.v06656,
       maskMove530)]⟩,
     ⟨(blockIndex 33), (blockIndex 73), mark33, mark73, template164, [
       (EN.Certificate.SharedKeys.v05498, maskMove260), (EN.Certificate.SharedKeys.v06669,
       maskMove530)]⟩,
     ⟨(blockIndex 33), (blockIndex 74), mark33, mark74, template164, [
       (EN.Certificate.SharedKeys.v05519, maskMove260), (EN.Certificate.SharedKeys.v06683,
       maskMove530)]⟩,
     ⟨(blockIndex 33), (blockIndex 75), mark33, mark75, template164, [
       (EN.Certificate.SharedKeys.v05533, maskMove260), (EN.Certificate.SharedKeys.v06697,
       maskMove530)]⟩,
     ⟨(blockIndex 33), (blockIndex 76), mark33, mark76, template165, [
       (EN.Certificate.SharedKeys.v05713, maskMove262), (EN.Certificate.SharedKeys.v06876,
       maskMove533)]⟩] (by checked_rfl)

end Representatives1664

namespace Representatives1696


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 77), mark33, mark77, template165, [
      (EN.Certificate.SharedKeys.v05687, maskMove262), (EN.Certificate.SharedKeys.v06856,
      maskMove533)]⟩,
     ⟨(blockIndex 33), (blockIndex 78), mark33, mark78, template165, [
       (EN.Certificate.SharedKeys.v05699, maskMove262), (EN.Certificate.SharedKeys.v06869,
       maskMove533)]⟩,
     ⟨(blockIndex 33), (blockIndex 79), mark33, mark79, template165, [
       (EN.Certificate.SharedKeys.v05694, maskMove262), (EN.Certificate.SharedKeys.v06818,
       maskMove533)]⟩,
     ⟨(blockIndex 33), (blockIndex 80), mark33, mark80, template165, [
       (EN.Certificate.SharedKeys.v05720, maskMove262), (EN.Certificate.SharedKeys.v06883,
       maskMove533)]⟩,
     ⟨(blockIndex 33), (blockIndex 81), mark33, mark81, template165, [
       (EN.Certificate.SharedKeys.v05734, maskMove262), (EN.Certificate.SharedKeys.v06897,
       maskMove533)]⟩,
     ⟨(blockIndex 33), (blockIndex 82), mark33, mark82, template166, [
       (EN.Certificate.SharedKeys.v07725, maskMove276), (EN.Certificate.SharedKeys.v08080,
       maskMove543)]⟩,
     ⟨(blockIndex 33), (blockIndex 83), mark33, mark83, template166, [
       (EN.Certificate.SharedKeys.v07712, maskMove277), (EN.Certificate.SharedKeys.v08068,
       maskMove545)]⟩,
     ⟨(blockIndex 33), (blockIndex 84), mark33, mark84, template166, [
       (EN.Certificate.SharedKeys.v07724, maskMove277), (EN.Certificate.SharedKeys.v08079,
       maskMove545)]⟩,
     ⟨(blockIndex 33), (blockIndex 85), mark33, mark85, template166, [
       (EN.Certificate.SharedKeys.v07738, maskMove276), (EN.Certificate.SharedKeys.v08096,
       maskMove543)]⟩,
     ⟨(blockIndex 33), (blockIndex 86), mark33, mark86, template166, [
       (EN.Certificate.SharedKeys.v07731, maskMove277), (EN.Certificate.SharedKeys.v08086,
       maskMove545)]⟩,
     ⟨(blockIndex 33), (blockIndex 87), mark33, mark87, template166, [
       (EN.Certificate.SharedKeys.v07737, maskMove277), (EN.Certificate.SharedKeys.v08095,
       maskMove545)]⟩,
     ⟨(blockIndex 33), (blockIndex 88), mark33, mark88, template167, [
       (EN.Certificate.SharedKeys.v07925, maskMove282), (EN.Certificate.SharedKeys.v08170,
       maskMove551)]⟩,
     ⟨(blockIndex 33), (blockIndex 89), mark33, mark89, template167, [
       (EN.Certificate.SharedKeys.v07912, maskMove283), (EN.Certificate.SharedKeys.v08158,
       maskMove553)]⟩,
     ⟨(blockIndex 33), (blockIndex 90), mark33, mark90, template167, [
       (EN.Certificate.SharedKeys.v07924, maskMove283), (EN.Certificate.SharedKeys.v08169,
       maskMove553)]⟩,
     ⟨(blockIndex 33), (blockIndex 91), mark33, mark91, template167, [
       (EN.Certificate.SharedKeys.v07874, maskMove283), (EN.Certificate.SharedKeys.v08142,
       maskMove553)]⟩,
     ⟨(blockIndex 33), (blockIndex 92), mark33, mark92, template167, [
       (EN.Certificate.SharedKeys.v07938, maskMove282), (EN.Certificate.SharedKeys.v08186,
       maskMove551)]⟩,
     ⟨(blockIndex 33), (blockIndex 93), mark33, mark93, template167, [
       (EN.Certificate.SharedKeys.v07931, maskMove283), (EN.Certificate.SharedKeys.v08176,
       maskMove553)]⟩,
     ⟨(blockIndex 33), (blockIndex 94), mark33, mark94, template167, [
       (EN.Certificate.SharedKeys.v07937, maskMove283), (EN.Certificate.SharedKeys.v08185,
       maskMove553)]⟩,
     ⟨(blockIndex 34), (blockIndex 34), mark34, mark34, template156, [
       (EN.Certificate.SharedKeys.v04181, maskMove142), (EN.Certificate.SharedKeys.v04670,
       maskMove412)]⟩,
     ⟨(blockIndex 34), (blockIndex 35), mark34, mark35, template156, [
       (EN.Certificate.SharedKeys.v04162, maskMove143), (EN.Certificate.SharedKeys.v04653,
       maskMove415)]⟩,
     ⟨(blockIndex 34), (blockIndex 36), mark34, mark36, template156, [
       (EN.Certificate.SharedKeys.v04192, maskMove143), (EN.Certificate.SharedKeys.v04679,
       maskMove413)]⟩,
     ⟨(blockIndex 34), (blockIndex 37), mark34, mark37, template157, [
       (EN.Certificate.SharedKeys.v05556, maskMove146), (EN.Certificate.SharedKeys.v06718,
       maskMove418)]⟩,
     ⟨(blockIndex 34), (blockIndex 38), mark34, mark38, template157, [
       (EN.Certificate.SharedKeys.v05514, maskMove146), (EN.Certificate.SharedKeys.v06677,
       maskMove418)]⟩,
     ⟨(blockIndex 34), (blockIndex 39), mark34, mark39, template157, [
       (EN.Certificate.SharedKeys.v05619, maskMove146), (EN.Certificate.SharedKeys.v06743,
       maskMove418)]⟩,
     ⟨(blockIndex 34), (blockIndex 40), mark34, mark40, template157, [
       (EN.Certificate.SharedKeys.v05640, maskMove146), (EN.Certificate.SharedKeys.v06756,
       maskMove418)]⟩,
     ⟨(blockIndex 34), (blockIndex 41), mark34, mark41, template157, [
       (EN.Certificate.SharedKeys.v05626, maskMove146), (EN.Certificate.SharedKeys.v06749,
       maskMove418)]⟩,
     ⟨(blockIndex 34), (blockIndex 42), mark34, mark42, template158, [
       (EN.Certificate.SharedKeys.v05755, maskMove148), (EN.Certificate.SharedKeys.v06918,
       maskMove421)]⟩,
     ⟨(blockIndex 34), (blockIndex 43), mark34, mark43, template158, [
       (EN.Certificate.SharedKeys.v05715, maskMove148), (EN.Certificate.SharedKeys.v06877,
       maskMove421)]⟩,
     ⟨(blockIndex 34), (blockIndex 44), mark34, mark44, template158, [
       (EN.Certificate.SharedKeys.v05782, maskMove149), (EN.Certificate.SharedKeys.v06943,
       maskMove421)]⟩,
     ⟨(blockIndex 34), (blockIndex 45), mark34, mark45, template158, [
       (EN.Certificate.SharedKeys.v05714, maskMove149), (EN.Certificate.SharedKeys.v06832,
       maskMove421)]⟩,
     ⟨(blockIndex 34), (blockIndex 46), mark34, mark46, template158, [
       (EN.Certificate.SharedKeys.v05792, maskMove149), (EN.Certificate.SharedKeys.v06956,
       maskMove421)]⟩,
     ⟨(blockIndex 34), (blockIndex 47), mark34, mark47, template158, [
       (EN.Certificate.SharedKeys.v05787, maskMove149), (EN.Certificate.SharedKeys.v06949,
       maskMove421)]⟩] (by checked_rfl)

end Representatives1696

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives1728


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 48), mark34, mark48, template159, [
      (EN.Certificate.SharedKeys.v00960, maskMove27)]⟩,
     ⟨(blockIndex 34), (blockIndex 49), mark34, mark49, template160, [
       (EN.Certificate.SharedKeys.v04765, maskMove191), (EN.Certificate.SharedKeys.v05554,
       maskMove455)]⟩,
     ⟨(blockIndex 34), (blockIndex 50), mark34, mark50, template159, [
       (EN.Certificate.SharedKeys.v00908, maskMove29)]⟩,
     ⟨(blockIndex 34), (blockIndex 51), mark34, mark51, template160, [
       (EN.Certificate.SharedKeys.v04758, maskMove191), (EN.Certificate.SharedKeys.v05547,
       maskMove455)]⟩,
     ⟨(blockIndex 34), (blockIndex 52), mark34, mark52, template159, [
       (EN.Certificate.SharedKeys.v00945, maskMove29)]⟩,
     ⟨(blockIndex 34), (blockIndex 53), mark34, mark53, template160, [
       (EN.Certificate.SharedKeys.v04752, maskMove191), (EN.Certificate.SharedKeys.v05540,
       maskMove455)]⟩,
     ⟨(blockIndex 34), (blockIndex 54), mark34, mark54, template160, [
       (EN.Certificate.SharedKeys.v04771, maskMove191), (EN.Certificate.SharedKeys.v05575,
       maskMove455)]⟩,
     ⟨(blockIndex 34), (blockIndex 55), mark34, mark55, template161, [
       (EN.Certificate.SharedKeys.v04869, maskMove197), (EN.Certificate.SharedKeys.v05753,
       maskMove458)]⟩,
     ⟨(blockIndex 34), (blockIndex 56), mark34, mark56, template161, [
       (EN.Certificate.SharedKeys.v04859, maskMove197), (EN.Certificate.SharedKeys.v05748,
       maskMove458)]⟩,
     ⟨(blockIndex 34), (blockIndex 57), mark34, mark57, template161, [
       (EN.Certificate.SharedKeys.v04853, maskMove197), (EN.Certificate.SharedKeys.v05741,
       maskMove458)]⟩,
     ⟨(blockIndex 34), (blockIndex 58), mark34, mark58, template161, [
       (EN.Certificate.SharedKeys.v04864, maskMove197), (EN.Certificate.SharedKeys.v05706,
       maskMove457)]⟩,
     ⟨(blockIndex 34), (blockIndex 59), mark34, mark59, template161, [
       (EN.Certificate.SharedKeys.v04875, maskMove197), (EN.Certificate.SharedKeys.v05774,
       maskMove458)]⟩,
     ⟨(blockIndex 34), (blockIndex 60), mark34, mark60, template162, [
       (EN.Certificate.SharedKeys.v07253, maskMove218), (EN.Certificate.SharedKeys.v07789,
       maskMove476)]⟩,
     ⟨(blockIndex 34), (blockIndex 61), mark34, mark61, template162, [
       (EN.Certificate.SharedKeys.v07227, maskMove218), (EN.Certificate.SharedKeys.v07756,
       maskMove476)]⟩,
     ⟨(blockIndex 34), (blockIndex 62), mark34, mark62, template162, [
       (EN.Certificate.SharedKeys.v07247, maskMove218), (EN.Certificate.SharedKeys.v07782,
       maskMove476)]⟩,
     ⟨(blockIndex 34), (blockIndex 63), mark34, mark63, template162, [
       (EN.Certificate.SharedKeys.v07264, maskMove218), (EN.Certificate.SharedKeys.v07809,
       maskMove476)]⟩,
     ⟨(blockIndex 34), (blockIndex 64), mark34, mark64, template162, [
       (EN.Certificate.SharedKeys.v07258, maskMove218), (EN.Certificate.SharedKeys.v07802,
       maskMove476)]⟩,
     ⟨(blockIndex 34), (blockIndex 65), mark34, mark65, template163, [
       (EN.Certificate.SharedKeys.v07363, maskMove224), (EN.Certificate.SharedKeys.v07989,
       maskMove482)]⟩,
     ⟨(blockIndex 34), (blockIndex 66), mark34, mark66, template163, [
       (EN.Certificate.SharedKeys.v07337, maskMove224), (EN.Certificate.SharedKeys.v07956,
       maskMove482)]⟩,
     ⟨(blockIndex 34), (blockIndex 67), mark34, mark67, template163, [
       (EN.Certificate.SharedKeys.v07357, maskMove224), (EN.Certificate.SharedKeys.v07982,
       maskMove482)]⟩,
     ⟨(blockIndex 34), (blockIndex 68), mark34, mark68, template163, [
       (EN.Certificate.SharedKeys.v07309, maskMove224), (EN.Certificate.SharedKeys.v07886,
       maskMove482)]⟩,
     ⟨(blockIndex 34), (blockIndex 69), mark34, mark69, template163, [
       (EN.Certificate.SharedKeys.v07374, maskMove224), (EN.Certificate.SharedKeys.v08009,
       maskMove482)]⟩,
     ⟨(blockIndex 34), (blockIndex 70), mark34, mark70, template163, [
       (EN.Certificate.SharedKeys.v07368, maskMove224), (EN.Certificate.SharedKeys.v08002,
       maskMove482)]⟩,
     ⟨(blockIndex 34), (blockIndex 71), mark34, mark71, template164, [
       (EN.Certificate.SharedKeys.v05554, maskMove260), (EN.Certificate.SharedKeys.v06717,
       maskMove530)]⟩,
     ⟨(blockIndex 34), (blockIndex 72), mark34, mark72, template164, [
       (EN.Certificate.SharedKeys.v05498, maskMove260), (EN.Certificate.SharedKeys.v06669,
       maskMove530)]⟩,
     ⟨(blockIndex 34), (blockIndex 73), mark34, mark73, template164, [
       (EN.Certificate.SharedKeys.v05540, maskMove260), (EN.Certificate.SharedKeys.v06711,
       maskMove530)]⟩,
     ⟨(blockIndex 34), (blockIndex 74), mark34, mark74, template164, [
       (EN.Certificate.SharedKeys.v05561, maskMove260), (EN.Certificate.SharedKeys.v06723,
       maskMove530)]⟩,
     ⟨(blockIndex 34), (blockIndex 75), mark34, mark75, template164, [
       (EN.Certificate.SharedKeys.v05575, maskMove260), (EN.Certificate.SharedKeys.v06730,
       maskMove530)]⟩,
     ⟨(blockIndex 34), (blockIndex 76), mark34, mark76, template165, [
       (EN.Certificate.SharedKeys.v05753, maskMove262), (EN.Certificate.SharedKeys.v06917,
       maskMove533)]⟩,
     ⟨(blockIndex 34), (blockIndex 77), mark34, mark77, template165, [
       (EN.Certificate.SharedKeys.v05699, maskMove262), (EN.Certificate.SharedKeys.v06869,
       maskMove533)]⟩,
     ⟨(blockIndex 34), (blockIndex 78), mark34, mark78, template165, [
       (EN.Certificate.SharedKeys.v05741, maskMove262), (EN.Certificate.SharedKeys.v06911,
       maskMove533)]⟩,
     ⟨(blockIndex 34), (blockIndex 79), mark34, mark79, template165, [
       (EN.Certificate.SharedKeys.v05706, maskMove263), (EN.Certificate.SharedKeys.v06825,
       maskMove533)]⟩] (by checked_rfl)

end Representatives1728

namespace Representatives1760


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 80), mark34, mark80, template165, [
      (EN.Certificate.SharedKeys.v05760, maskMove262), (EN.Certificate.SharedKeys.v06923,
      maskMove533)]⟩,
     ⟨(blockIndex 34), (blockIndex 81), mark34, mark81, template165, [
       (EN.Certificate.SharedKeys.v05774, maskMove262), (EN.Certificate.SharedKeys.v06930,
       maskMove533)]⟩,
     ⟨(blockIndex 34), (blockIndex 82), mark34, mark82, template166, [
       (EN.Certificate.SharedKeys.v07789, maskMove277), (EN.Certificate.SharedKeys.v08114,
       maskMove545)]⟩,
     ⟨(blockIndex 34), (blockIndex 83), mark34, mark83, template166, [
       (EN.Certificate.SharedKeys.v07724, maskMove277), (EN.Certificate.SharedKeys.v08079,
       maskMove545)]⟩,
     ⟨(blockIndex 34), (blockIndex 84), mark34, mark84, template166, [
       (EN.Certificate.SharedKeys.v07782, maskMove277), (EN.Certificate.SharedKeys.v08108,
       maskMove545)]⟩,
     ⟨(blockIndex 34), (blockIndex 85), mark34, mark85, template166, [
       (EN.Certificate.SharedKeys.v07809, maskMove277), (EN.Certificate.SharedKeys.v08124,
       maskMove545)]⟩,
     ⟨(blockIndex 34), (blockIndex 86), mark34, mark86, template166, [
       (EN.Certificate.SharedKeys.v07795, maskMove277), (EN.Certificate.SharedKeys.v08095,
       maskMove548)]⟩,
     ⟨(blockIndex 34), (blockIndex 87), mark34, mark87, template166, [
       (EN.Certificate.SharedKeys.v07802, maskMove277), (EN.Certificate.SharedKeys.v08119,
       maskMove545)]⟩,
     ⟨(blockIndex 34), (blockIndex 88), mark34, mark88, template167, [
       (EN.Certificate.SharedKeys.v07989, maskMove283), (EN.Certificate.SharedKeys.v08204,
       maskMove553)]⟩,
     ⟨(blockIndex 34), (blockIndex 89), mark34, mark89, template167, [
       (EN.Certificate.SharedKeys.v07924, maskMove283), (EN.Certificate.SharedKeys.v08169,
       maskMove553)]⟩,
     ⟨(blockIndex 34), (blockIndex 90), mark34, mark90, template167, [
       (EN.Certificate.SharedKeys.v07982, maskMove283), (EN.Certificate.SharedKeys.v08198,
       maskMove553)]⟩,
     ⟨(blockIndex 34), (blockIndex 91), mark34, mark91, template167, [
       (EN.Certificate.SharedKeys.v07886, maskMove283), (EN.Certificate.SharedKeys.v08148,
       maskMove553)]⟩,
     ⟨(blockIndex 34), (blockIndex 92), mark34, mark92, template167, [
       (EN.Certificate.SharedKeys.v08009, maskMove283), (EN.Certificate.SharedKeys.v08214,
       maskMove553)]⟩,
     ⟨(blockIndex 34), (blockIndex 93), mark34, mark93, template167, [
       (EN.Certificate.SharedKeys.v07995, maskMove283), (EN.Certificate.SharedKeys.v08185,
       maskMove556)]⟩,
     ⟨(blockIndex 34), (blockIndex 94), mark34, mark94, template167, [
       (EN.Certificate.SharedKeys.v08002, maskMove283), (EN.Certificate.SharedKeys.v08209,
       maskMove553)]⟩,
     ⟨(blockIndex 35), (blockIndex 35), mark35, mark35, template156, [
       (EN.Certificate.SharedKeys.v04157, maskMove142), (EN.Certificate.SharedKeys.v04648,
       maskMove416)]⟩,
     ⟨(blockIndex 35), (blockIndex 36), mark35, mark36, template156, [
       (EN.Certificate.SharedKeys.v04175, maskMove142), (EN.Certificate.SharedKeys.v04665,
       maskMove414)]⟩,
     ⟨(blockIndex 35), (blockIndex 37), mark35, mark37, template157, [
       (EN.Certificate.SharedKeys.v05549, maskMove146), (EN.Certificate.SharedKeys.v06670,
       maskMove419)]⟩,
     ⟨(blockIndex 35), (blockIndex 38), mark35, mark38, template157, [
       (EN.Certificate.SharedKeys.v05507, maskMove146), (EN.Certificate.SharedKeys.v06664,
       maskMove418)]⟩,
     ⟨(blockIndex 35), (blockIndex 39), mark35, mark39, template157, [
       (EN.Certificate.SharedKeys.v05591, maskMove146), (EN.Certificate.SharedKeys.v06677,
       maskMove419)]⟩,
     ⟨(blockIndex 35), (blockIndex 40), mark35, mark40, template157, [
       (EN.Certificate.SharedKeys.v05612, maskMove146), (EN.Certificate.SharedKeys.v06698,
       maskMove419)]⟩,
     ⟨(blockIndex 35), (blockIndex 41), mark35, mark41, template157, [
       (EN.Certificate.SharedKeys.v05598, maskMove146), (EN.Certificate.SharedKeys.v06691,
       maskMove419)]⟩,
     ⟨(blockIndex 35), (blockIndex 42), mark35, mark42, template158, [
       (EN.Certificate.SharedKeys.v05749, maskMove149), (EN.Certificate.SharedKeys.v06870,
       maskMove422)]⟩,
     ⟨(blockIndex 35), (blockIndex 43), mark35, mark43, template158, [
       (EN.Certificate.SharedKeys.v05708, maskMove148), (EN.Certificate.SharedKeys.v06864,
       maskMove421)]⟩,
     ⟨(blockIndex 35), (blockIndex 44), mark35, mark44, template158, [
       (EN.Certificate.SharedKeys.v05754, maskMove149), (EN.Certificate.SharedKeys.v06877,
       maskMove422)]⟩,
     ⟨(blockIndex 35), (blockIndex 45), mark35, mark45, template158, [
       (EN.Certificate.SharedKeys.v05700, maskMove149), (EN.Certificate.SharedKeys.v06819,
       maskMove422)]⟩,
     ⟨(blockIndex 35), (blockIndex 46), mark35, mark46, template158, [
       (EN.Certificate.SharedKeys.v05768, maskMove149), (EN.Certificate.SharedKeys.v06898,
       maskMove422)]⟩,
     ⟨(blockIndex 35), (blockIndex 47), mark35, mark47, template158, [
       (EN.Certificate.SharedKeys.v05761, maskMove149), (EN.Certificate.SharedKeys.v06891,
       maskMove422)]⟩,
     ⟨(blockIndex 35), (blockIndex 48), mark35, mark48, template159, [
       (EN.Certificate.SharedKeys.v00908, maskMove28)]⟩,
     ⟨(blockIndex 35), (blockIndex 49), mark35, mark49, template160, [
       (EN.Certificate.SharedKeys.v04796, maskMove192), (EN.Certificate.SharedKeys.v05512,
       maskMove455)]⟩,
     ⟨(blockIndex 35), (blockIndex 50), mark35, mark50, template159, [
       (EN.Certificate.SharedKeys.v00895, maskMove27)]⟩,
     ⟨(blockIndex 35), (blockIndex 51), mark35, mark51, template160, [
       (EN.Certificate.SharedKeys.v04790, maskMove191), (EN.Certificate.SharedKeys.v05505,
       maskMove455)]⟩] (by checked_rfl)

end Representatives1760

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives1792


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 52), mark35, mark52, template159, [
      (EN.Certificate.SharedKeys.v00908, maskMove30)]⟩,
     ⟨(blockIndex 35), (blockIndex 53), mark35, mark53, template160, [
       (EN.Certificate.SharedKeys.v04758, maskMove192), (EN.Certificate.SharedKeys.v05498,
       maskMove455)]⟩,
     ⟨(blockIndex 35), (blockIndex 54), mark35, mark54, template160, [
       (EN.Certificate.SharedKeys.v04803, maskMove192), (EN.Certificate.SharedKeys.v05533,
       maskMove455)]⟩,
     ⟨(blockIndex 35), (blockIndex 55), mark35, mark55, template161, [
       (EN.Certificate.SharedKeys.v04869, maskMove200), (EN.Certificate.SharedKeys.v05713,
       maskMove458)]⟩,
     ⟨(blockIndex 35), (blockIndex 56), mark35, mark56, template161, [
       (EN.Certificate.SharedKeys.v04864, maskMove195), (EN.Certificate.SharedKeys.v05706,
       maskMove458)]⟩,
     ⟨(blockIndex 35), (blockIndex 57), mark35, mark57, template161, [
       (EN.Certificate.SharedKeys.v04859, maskMove199), (EN.Certificate.SharedKeys.v05699,
       maskMove458)]⟩,
     ⟨(blockIndex 35), (blockIndex 58), mark35, mark58, template161, [
       (EN.Certificate.SharedKeys.v04859, maskMove201), (EN.Certificate.SharedKeys.v05694,
       maskMove458)]⟩,
     ⟨(blockIndex 35), (blockIndex 59), mark35, mark59, template161, [
       (EN.Certificate.SharedKeys.v04881, maskMove200), (EN.Certificate.SharedKeys.v05734,
       maskMove458)]⟩,
     ⟨(blockIndex 35), (blockIndex 60), mark35, mark60, template162, [
       (EN.Certificate.SharedKeys.v07228, maskMove217), (EN.Certificate.SharedKeys.v07725,
       maskMove475)]⟩,
     ⟨(blockIndex 35), (blockIndex 61), mark35, mark61, template162, [
       (EN.Certificate.SharedKeys.v07222, maskMove218), (EN.Certificate.SharedKeys.v07718,
       maskMove476)]⟩,
     ⟨(blockIndex 35), (blockIndex 62), mark35, mark62, template162, [
       (EN.Certificate.SharedKeys.v07227, maskMove219), (EN.Certificate.SharedKeys.v07724,
       maskMove476)]⟩,
     ⟨(blockIndex 35), (blockIndex 63), mark35, mark63, template162, [
       (EN.Certificate.SharedKeys.v07235, maskMove217), (EN.Certificate.SharedKeys.v07738,
       maskMove475)]⟩,
     ⟨(blockIndex 35), (blockIndex 64), mark35, mark64, template162, [
       (EN.Certificate.SharedKeys.v07234, maskMove219), (EN.Certificate.SharedKeys.v07737,
       maskMove476)]⟩,
     ⟨(blockIndex 35), (blockIndex 65), mark35, mark65, template163, [
       (EN.Certificate.SharedKeys.v07338, maskMove223), (EN.Certificate.SharedKeys.v07925,
       maskMove481)]⟩,
     ⟨(blockIndex 35), (blockIndex 66), mark35, mark66, template163, [
       (EN.Certificate.SharedKeys.v07332, maskMove224), (EN.Certificate.SharedKeys.v07918,
       maskMove482)]⟩,
     ⟨(blockIndex 35), (blockIndex 67), mark35, mark67, template163, [
       (EN.Certificate.SharedKeys.v07337, maskMove225), (EN.Certificate.SharedKeys.v07924,
       maskMove482)]⟩,
     ⟨(blockIndex 35), (blockIndex 68), mark35, mark68, template163, [
       (EN.Certificate.SharedKeys.v07303, maskMove225), (EN.Certificate.SharedKeys.v07874,
       maskMove482)]⟩,
     ⟨(blockIndex 35), (blockIndex 69), mark35, mark69, template163, [
       (EN.Certificate.SharedKeys.v07345, maskMove223), (EN.Certificate.SharedKeys.v07938,
       maskMove481)]⟩,
     ⟨(blockIndex 35), (blockIndex 70), mark35, mark70, template163, [
       (EN.Certificate.SharedKeys.v07344, maskMove225), (EN.Certificate.SharedKeys.v07937,
       maskMove482)]⟩,
     ⟨(blockIndex 35), (blockIndex 71), mark35, mark71, template164, [
       (EN.Certificate.SharedKeys.v05589, maskMove260), (EN.Certificate.SharedKeys.v06676,
       maskMove531)]⟩,
     ⟨(blockIndex 35), (blockIndex 72), mark35, mark72, template164, [
       (EN.Certificate.SharedKeys.v05505, maskMove260), (EN.Certificate.SharedKeys.v06663,
       maskMove530)]⟩,
     ⟨(blockIndex 35), (blockIndex 73), mark35, mark73, template164, [
       (EN.Certificate.SharedKeys.v05547, maskMove260), (EN.Certificate.SharedKeys.v06669,
       maskMove531)]⟩,
     ⟨(blockIndex 35), (blockIndex 74), mark35, mark74, template164, [
       (EN.Certificate.SharedKeys.v05596, maskMove260), (EN.Certificate.SharedKeys.v06690,
       maskMove531)]⟩,
     ⟨(blockIndex 35), (blockIndex 75), mark35, mark75, template164, [
       (EN.Certificate.SharedKeys.v05610, maskMove260), (EN.Certificate.SharedKeys.v06697,
       maskMove531)]⟩,
     ⟨(blockIndex 35), (blockIndex 76), mark35, mark76, template165, [
       (EN.Certificate.SharedKeys.v05753, maskMove263), (EN.Certificate.SharedKeys.v06876,
       maskMove534)]⟩,
     ⟨(blockIndex 35), (blockIndex 77), mark35, mark77, template165, [
       (EN.Certificate.SharedKeys.v05706, maskMove262), (EN.Certificate.SharedKeys.v06863,
       maskMove533)]⟩,
     ⟨(blockIndex 35), (blockIndex 78), mark35, mark78, template165, [
       (EN.Certificate.SharedKeys.v05748, maskMove262), (EN.Certificate.SharedKeys.v06869,
       maskMove534)]⟩,
     ⟨(blockIndex 35), (blockIndex 79), mark35, mark79, template165, [
       (EN.Certificate.SharedKeys.v05699, maskMove263), (EN.Certificate.SharedKeys.v06818,
       maskMove534)]⟩,
     ⟨(blockIndex 35), (blockIndex 80), mark35, mark80, template165, [
       (EN.Certificate.SharedKeys.v05760, maskMove263), (EN.Certificate.SharedKeys.v06890,
       maskMove534)]⟩,
     ⟨(blockIndex 35), (blockIndex 81), mark35, mark81, template165, [
       (EN.Certificate.SharedKeys.v05767, maskMove263), (EN.Certificate.SharedKeys.v06897,
       maskMove534)]⟩,
     ⟨(blockIndex 35), (blockIndex 82), mark35, mark82, template166, [
       (EN.Certificate.SharedKeys.v07757, maskMove276), (EN.Certificate.SharedKeys.v08080,
       maskMove544)]⟩,
     ⟨(blockIndex 35), (blockIndex 83), mark35, mark83, template166, [
       (EN.Certificate.SharedKeys.v07718, maskMove277), (EN.Certificate.SharedKeys.v08074,
       maskMove545)]⟩] (by checked_rfl)

end Representatives1792

namespace Representatives1824


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 84), mark35, mark84, template166, [
      (EN.Certificate.SharedKeys.v07756, maskMove277), (EN.Certificate.SharedKeys.v08079,
      maskMove546)]⟩,
     ⟨(blockIndex 35), (blockIndex 85), mark35, mark85, template166, [
       (EN.Certificate.SharedKeys.v07770, maskMove276), (EN.Certificate.SharedKeys.v08096,
       maskMove544)]⟩,
     ⟨(blockIndex 35), (blockIndex 86), mark35, mark86, template166, [
       (EN.Certificate.SharedKeys.v07763, maskMove277), (EN.Certificate.SharedKeys.v08091,
       maskMove546)]⟩,
     ⟨(blockIndex 35), (blockIndex 87), mark35, mark87, template166, [
       (EN.Certificate.SharedKeys.v07769, maskMove277), (EN.Certificate.SharedKeys.v08095,
       maskMove546)]⟩,
     ⟨(blockIndex 35), (blockIndex 88), mark35, mark88, template167, [
       (EN.Certificate.SharedKeys.v07957, maskMove282), (EN.Certificate.SharedKeys.v08170,
       maskMove552)]⟩,
     ⟨(blockIndex 35), (blockIndex 89), mark35, mark89, template167, [
       (EN.Certificate.SharedKeys.v07918, maskMove283), (EN.Certificate.SharedKeys.v08164,
       maskMove553)]⟩,
     ⟨(blockIndex 35), (blockIndex 90), mark35, mark90, template167, [
       (EN.Certificate.SharedKeys.v07956, maskMove283), (EN.Certificate.SharedKeys.v08169,
       maskMove554)]⟩,
     ⟨(blockIndex 35), (blockIndex 91), mark35, mark91, template167, [
       (EN.Certificate.SharedKeys.v07880, maskMove283), (EN.Certificate.SharedKeys.v08142,
       maskMove554)]⟩,
     ⟨(blockIndex 35), (blockIndex 92), mark35, mark92, template167, [
       (EN.Certificate.SharedKeys.v07970, maskMove282), (EN.Certificate.SharedKeys.v08186,
       maskMove552)]⟩,
     ⟨(blockIndex 35), (blockIndex 93), mark35, mark93, template167, [
       (EN.Certificate.SharedKeys.v07963, maskMove283), (EN.Certificate.SharedKeys.v08181,
       maskMove554)]⟩,
     ⟨(blockIndex 35), (blockIndex 94), mark35, mark94, template167, [
       (EN.Certificate.SharedKeys.v07969, maskMove283), (EN.Certificate.SharedKeys.v08185,
       maskMove554)]⟩,
     ⟨(blockIndex 36), (blockIndex 36), mark36, mark36, template156, [
       (EN.Certificate.SharedKeys.v04205, maskMove142), (EN.Certificate.SharedKeys.v04690,
       maskMove412)]⟩,
     ⟨(blockIndex 36), (blockIndex 37), mark36, mark37, template157, [
       (EN.Certificate.SharedKeys.v05570, maskMove146), (EN.Certificate.SharedKeys.v06737,
       maskMove418)]⟩,
     ⟨(blockIndex 36), (blockIndex 38), mark36, mark38, template157, [
       (EN.Certificate.SharedKeys.v05528, maskMove146), (EN.Certificate.SharedKeys.v06705,
       maskMove418)]⟩,
     ⟨(blockIndex 36), (blockIndex 39), mark36, mark39, template157, [
       (EN.Certificate.SharedKeys.v05633, maskMove146), (EN.Certificate.SharedKeys.v06762,
       maskMove418)]⟩,
     ⟨(blockIndex 36), (blockIndex 40), mark36, mark40, template157, [
       (EN.Certificate.SharedKeys.v05675, maskMove146), (EN.Certificate.SharedKeys.v06801,
       maskMove418)]⟩,
     ⟨(blockIndex 36), (blockIndex 41), mark36, mark41, template157, [
       (EN.Certificate.SharedKeys.v05654, maskMove146), (EN.Certificate.SharedKeys.v06788,
       maskMove418)]⟩,
     ⟨(blockIndex 36), (blockIndex 42), mark36, mark42, template158, [
       (EN.Certificate.SharedKeys.v05769, maskMove148), (EN.Certificate.SharedKeys.v06937,
       maskMove421)]⟩,
     ⟨(blockIndex 36), (blockIndex 43), mark36, mark43, template158, [
       (EN.Certificate.SharedKeys.v05729, maskMove148), (EN.Certificate.SharedKeys.v06905,
       maskMove421)]⟩,
     ⟨(blockIndex 36), (blockIndex 44), mark36, mark44, template158, [
       (EN.Certificate.SharedKeys.v05793, maskMove148), (EN.Certificate.SharedKeys.v06962,
       maskMove421)]⟩,
     ⟨(blockIndex 36), (blockIndex 45), mark36, mark45, template158, [
       (EN.Certificate.SharedKeys.v05735, maskMove149), (EN.Certificate.SharedKeys.v06851,
       maskMove421)]⟩,
     ⟨(blockIndex 36), (blockIndex 46), mark36, mark46, template158, [
       (EN.Certificate.SharedKeys.v05818, maskMove149), (EN.Certificate.SharedKeys.v07001,
       maskMove421)]⟩,
     ⟨(blockIndex 36), (blockIndex 47), mark36, mark47, template158, [
       (EN.Certificate.SharedKeys.v05805, maskMove148), (EN.Certificate.SharedKeys.v06988,
       maskMove421)]⟩,
     ⟨(blockIndex 36), (blockIndex 48), mark36, mark48, template159, [
       (EN.Certificate.SharedKeys.v00973, maskMove27)]⟩,
     ⟨(blockIndex 36), (blockIndex 49), mark36, mark49, template160, [
       (EN.Certificate.SharedKeys.v04829, maskMove191), (EN.Certificate.SharedKeys.v05631,
       maskMove455)]⟩,
     ⟨(blockIndex 36), (blockIndex 50), mark36, mark50, template159, [
       (EN.Certificate.SharedKeys.v00928, maskMove27)]⟩,
     ⟨(blockIndex 36), (blockIndex 51), mark36, mark51, template160, [
       (EN.Certificate.SharedKeys.v04810, maskMove191), (EN.Certificate.SharedKeys.v05603,
       maskMove455)]⟩,
     ⟨(blockIndex 36), (blockIndex 52), mark36, mark52, template159, [
       (EN.Certificate.SharedKeys.v00973, maskMove29)]⟩,
     ⟨(blockIndex 36), (blockIndex 53), mark36, mark53, template160, [
       (EN.Certificate.SharedKeys.v04777, maskMove191), (EN.Certificate.SharedKeys.v05568,
       maskMove455)]⟩,
     ⟨(blockIndex 36), (blockIndex 54), mark36, mark54, template160, [
       (EN.Certificate.SharedKeys.v04841, maskMove191), (EN.Certificate.SharedKeys.v05673,
       maskMove455)]⟩,
     ⟨(blockIndex 36), (blockIndex 55), mark36, mark55, template161, [
       (EN.Certificate.SharedKeys.v04891, maskMove195), (EN.Certificate.SharedKeys.v05791,
       maskMove458)]⟩,
     ⟨(blockIndex 36), (blockIndex 56), mark36, mark56, template161, [
       (EN.Certificate.SharedKeys.v04875, maskMove195), (EN.Certificate.SharedKeys.v05774,
       maskMove457)]⟩] (by checked_rfl)

end Representatives1824

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives1856


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 57), mark36, mark57, template161, [
      (EN.Certificate.SharedKeys.v04881, maskMove197), (EN.Certificate.SharedKeys.v05767,
      maskMove458)]⟩,
     ⟨(blockIndex 36), (blockIndex 58), mark36, mark58, template161, [
       (EN.Certificate.SharedKeys.v04881, maskMove198), (EN.Certificate.SharedKeys.v05734,
       maskMove457)]⟩,
     ⟨(blockIndex 36), (blockIndex 59), mark36, mark59, template161, [
       (EN.Certificate.SharedKeys.v04901, maskMove197), (EN.Certificate.SharedKeys.v05817,
       maskMove458)]⟩,
     ⟨(blockIndex 36), (blockIndex 60), mark36, mark60, template162, [
       (EN.Certificate.SharedKeys.v07271, maskMove216), (EN.Certificate.SharedKeys.v07817,
       maskMove475)]⟩,
     ⟨(blockIndex 36), (blockIndex 61), mark36, mark61, template162, [
       (EN.Certificate.SharedKeys.v07241, maskMove218), (EN.Certificate.SharedKeys.v07776,
       maskMove476)]⟩,
     ⟨(blockIndex 36), (blockIndex 62), mark36, mark62, template162, [
       (EN.Certificate.SharedKeys.v07270, maskMove218), (EN.Certificate.SharedKeys.v07816,
       maskMove476)]⟩,
     ⟨(blockIndex 36), (blockIndex 63), mark36, mark63, template162, [
       (EN.Certificate.SharedKeys.v07288, maskMove216), (EN.Certificate.SharedKeys.v07856,
       maskMove475)]⟩,
     ⟨(blockIndex 36), (blockIndex 64), mark36, mark64, template162, [
       (EN.Certificate.SharedKeys.v07287, maskMove218), (EN.Certificate.SharedKeys.v07855,
       maskMove476)]⟩,
     ⟨(blockIndex 36), (blockIndex 65), mark36, mark65, template163, [
       (EN.Certificate.SharedKeys.v07381, maskMove222), (EN.Certificate.SharedKeys.v08017,
       maskMove481)]⟩,
     ⟨(blockIndex 36), (blockIndex 66), mark36, mark66, template163, [
       (EN.Certificate.SharedKeys.v07351, maskMove224), (EN.Certificate.SharedKeys.v07976,
       maskMove482)]⟩,
     ⟨(blockIndex 36), (blockIndex 67), mark36, mark67, template163, [
       (EN.Certificate.SharedKeys.v07380, maskMove224), (EN.Certificate.SharedKeys.v08016,
       maskMove482)]⟩,
     ⟨(blockIndex 36), (blockIndex 68), mark36, mark68, template163, [
       (EN.Certificate.SharedKeys.v07321, maskMove224), (EN.Certificate.SharedKeys.v07906,
       maskMove482)]⟩,
     ⟨(blockIndex 36), (blockIndex 69), mark36, mark69, template163, [
       (EN.Certificate.SharedKeys.v07398, maskMove222), (EN.Certificate.SharedKeys.v08056,
       maskMove481)]⟩,
     ⟨(blockIndex 36), (blockIndex 70), mark36, mark70, template163, [
       (EN.Certificate.SharedKeys.v07397, maskMove224), (EN.Certificate.SharedKeys.v08055,
       maskMove482)]⟩,
     ⟨(blockIndex 36), (blockIndex 71), mark36, mark71, template164, [
       (EN.Certificate.SharedKeys.v05631, maskMove260), (EN.Certificate.SharedKeys.v06761,
       maskMove530)]⟩,
     ⟨(blockIndex 36), (blockIndex 72), mark36, mark72, template164, [
       (EN.Certificate.SharedKeys.v05526, maskMove260), (EN.Certificate.SharedKeys.v06704,
       maskMove530)]⟩,
     ⟨(blockIndex 36), (blockIndex 73), mark36, mark73, template164, [
       (EN.Certificate.SharedKeys.v05568, maskMove260), (EN.Certificate.SharedKeys.v06736,
       maskMove530)]⟩,
     ⟨(blockIndex 36), (blockIndex 74), mark36, mark74, template164, [
       (EN.Certificate.SharedKeys.v05652, maskMove260), (EN.Certificate.SharedKeys.v06787,
       maskMove530)]⟩,
     ⟨(blockIndex 36), (blockIndex 75), mark36, mark75, template164, [
       (EN.Certificate.SharedKeys.v05673, maskMove260), (EN.Certificate.SharedKeys.v06800,
       maskMove530)]⟩,
     ⟨(blockIndex 36), (blockIndex 76), mark36, mark76, template165, [
       (EN.Certificate.SharedKeys.v05791, maskMove262), (EN.Certificate.SharedKeys.v06961,
       maskMove533)]⟩,
     ⟨(blockIndex 36), (blockIndex 77), mark36, mark77, template165, [
       (EN.Certificate.SharedKeys.v05727, maskMove262), (EN.Certificate.SharedKeys.v06904,
       maskMove533)]⟩,
     ⟨(blockIndex 36), (blockIndex 78), mark36, mark78, template165, [
       (EN.Certificate.SharedKeys.v05767, maskMove262), (EN.Certificate.SharedKeys.v06936,
       maskMove533)]⟩,
     ⟨(blockIndex 36), (blockIndex 79), mark36, mark79, template165, [
       (EN.Certificate.SharedKeys.v05734, maskMove263), (EN.Certificate.SharedKeys.v06850,
       maskMove533)]⟩,
     ⟨(blockIndex 36), (blockIndex 80), mark36, mark80, template165, [
       (EN.Certificate.SharedKeys.v05803, maskMove262), (EN.Certificate.SharedKeys.v06987,
       maskMove533)]⟩,
     ⟨(blockIndex 36), (blockIndex 81), mark36, mark81, template165, [
       (EN.Certificate.SharedKeys.v05817, maskMove262), (EN.Certificate.SharedKeys.v07000,
       maskMove533)]⟩,
     ⟨(blockIndex 36), (blockIndex 82), mark36, mark82, template166, [
       (EN.Certificate.SharedKeys.v07817, maskMove276), (EN.Certificate.SharedKeys.v08129,
       maskMove543)]⟩,
     ⟨(blockIndex 36), (blockIndex 83), mark36, mark83, template166, [
       (EN.Certificate.SharedKeys.v07744, maskMove277), (EN.Certificate.SharedKeys.v08102,
       maskMove545)]⟩,
     ⟨(blockIndex 36), (blockIndex 84), mark36, mark84, template166, [
       (EN.Certificate.SharedKeys.v07816, maskMove277), (EN.Certificate.SharedKeys.v08128,
       maskMove545)]⟩,
     ⟨(blockIndex 36), (blockIndex 85), mark36, mark85, template166, [
       (EN.Certificate.SharedKeys.v07856, maskMove276), (EN.Certificate.SharedKeys.v08129,
       maskMove547)]⟩,
     ⟨(blockIndex 36), (blockIndex 86), mark36, mark86, template166, [
       (EN.Certificate.SharedKeys.v07836, maskMove277), (EN.Certificate.SharedKeys.v08102,
       maskMove548)]⟩,
     ⟨(blockIndex 36), (blockIndex 87), mark36, mark87, template166, [
       (EN.Certificate.SharedKeys.v07855, maskMove277), (EN.Certificate.SharedKeys.v08128,
       maskMove548)]⟩,
     ⟨(blockIndex 36), (blockIndex 88), mark36, mark88, template167, [
       (EN.Certificate.SharedKeys.v08017, maskMove282), (EN.Certificate.SharedKeys.v08219,
       maskMove551)]⟩] (by checked_rfl)

end Representatives1856

namespace Representatives1888


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 89), mark36, mark89, template167, [
      (EN.Certificate.SharedKeys.v07944, maskMove283), (EN.Certificate.SharedKeys.v08192,
      maskMove553)]⟩,
     ⟨(blockIndex 36), (blockIndex 90), mark36, mark90, template167, [
       (EN.Certificate.SharedKeys.v08016, maskMove283), (EN.Certificate.SharedKeys.v08218,
       maskMove553)]⟩,
     ⟨(blockIndex 36), (blockIndex 91), mark36, mark91, template167, [
       (EN.Certificate.SharedKeys.v07906, maskMove283), (EN.Certificate.SharedKeys.v08154,
       maskMove553)]⟩,
     ⟨(blockIndex 36), (blockIndex 92), mark36, mark92, template167, [
       (EN.Certificate.SharedKeys.v08056, maskMove282), (EN.Certificate.SharedKeys.v08219,
       maskMove555)]⟩,
     ⟨(blockIndex 36), (blockIndex 93), mark36, mark93, template167, [
       (EN.Certificate.SharedKeys.v08036, maskMove283), (EN.Certificate.SharedKeys.v08192,
       maskMove556)]⟩,
     ⟨(blockIndex 36), (blockIndex 94), mark36, mark94, template167, [
       (EN.Certificate.SharedKeys.v08055, maskMove283), (EN.Certificate.SharedKeys.v08218,
       maskMove556)]⟩,
     ⟨(blockIndex 37), (blockIndex 37), mark37, mark37, template168, [
       (EN.Certificate.SharedKeys.v07412, maskMove150), (EN.Certificate.SharedKeys.v09091,
       maskMove423)]⟩,
     ⟨(blockIndex 37), (blockIndex 38), mark37, mark38, template168, [
       (EN.Certificate.SharedKeys.v07424, maskMove152), (EN.Certificate.SharedKeys.v09096,
       maskMove425)]⟩,
     ⟨(blockIndex 37), (blockIndex 39), mark37, mark39, template168, [
       (EN.Certificate.SharedKeys.v07437, maskMove150), (EN.Certificate.SharedKeys.v09102,
       maskMove423)]⟩,
     ⟨(blockIndex 37), (blockIndex 40), mark37, mark40, template168, [
       (EN.Certificate.SharedKeys.v07419, maskMove151), (EN.Certificate.SharedKeys.v09114,
       maskMove424)]⟩,
     ⟨(blockIndex 37), (blockIndex 41), mark37, mark41, template168, [
       (EN.Certificate.SharedKeys.v07431, maskMove151), (EN.Certificate.SharedKeys.v09121,
       maskMove424)]⟩,
     ⟨(blockIndex 37), (blockIndex 42), mark37, mark42, template169, [
       (EN.Certificate.SharedKeys.v08342, maskMove154), (EN.Certificate.SharedKeys.v09220,
       maskMove427)]⟩,
     ⟨(blockIndex 37), (blockIndex 43), mark37, mark43, template169, [
       (EN.Certificate.SharedKeys.v08348, maskMove155), (EN.Certificate.SharedKeys.v09226,
       maskMove428)]⟩,
     ⟨(blockIndex 37), (blockIndex 44), mark37, mark44, template169, [
       (EN.Certificate.SharedKeys.v08362, maskMove154), (EN.Certificate.SharedKeys.v09233,
       maskMove427)]⟩,
     ⟨(blockIndex 37), (blockIndex 45), mark37, mark45, template169, [
       (EN.Certificate.SharedKeys.v08355, maskMove154), (EN.Certificate.SharedKeys.v09187,
       maskMove427)]⟩,
     ⟨(blockIndex 37), (blockIndex 46), mark37, mark46, template169, [
       (EN.Certificate.SharedKeys.v08369, maskMove154), (EN.Certificate.SharedKeys.v09247,
       maskMove427)]⟩,
     ⟨(blockIndex 37), (blockIndex 47), mark37, mark47, template169, [
       (EN.Certificate.SharedKeys.v08383, maskMove154), (EN.Certificate.SharedKeys.v09254,
       maskMove427)]⟩,
     ⟨(blockIndex 37), (blockIndex 48), mark37, mark48, template170, [
       (EN.Certificate.SharedKeys.v01279, maskMove31)]⟩,
     ⟨(blockIndex 37), (blockIndex 49), mark37, mark49, template171, [
       (EN.Certificate.SharedKeys.v07039, maskMove202), (EN.Certificate.SharedKeys.v07596,
       maskMove459)]⟩,
     ⟨(blockIndex 37), (blockIndex 50), mark37, mark50, template170, [
       (EN.Certificate.SharedKeys.v01297, maskMove32)]⟩,
     ⟨(blockIndex 37), (blockIndex 51), mark37, mark51, template171, [
       (EN.Certificate.SharedKeys.v07045, maskMove203), (EN.Certificate.SharedKeys.v07602,
       maskMove460)]⟩,
     ⟨(blockIndex 37), (blockIndex 52), mark37, mark52, template170, [
       (EN.Certificate.SharedKeys.v01316, maskMove31)]⟩,
     ⟨(blockIndex 37), (blockIndex 53), mark37, mark53, template171, [
       (EN.Certificate.SharedKeys.v07019, maskMove202), (EN.Certificate.SharedKeys.v07572,
       maskMove459)]⟩,
     ⟨(blockIndex 37), (blockIndex 54), mark37, mark54, template171, [
       (EN.Certificate.SharedKeys.v07066, maskMove202), (EN.Certificate.SharedKeys.v07618,
       maskMove459)]⟩,
     ⟨(blockIndex 37), (blockIndex 55), mark37, mark55, template172, [
       (EN.Certificate.SharedKeys.v07248, maskMove206), (EN.Certificate.SharedKeys.v07783,
       maskMove467)]⟩,
     ⟨(blockIndex 37), (blockIndex 56), mark37, mark56, template172, [
       (EN.Certificate.SharedKeys.v07253, maskMove208), (EN.Certificate.SharedKeys.v07789,
       maskMove468)]⟩,
     ⟨(blockIndex 37), (blockIndex 57), mark37, mark57, template172, [
       (EN.Certificate.SharedKeys.v07228, maskMove206), (EN.Certificate.SharedKeys.v07757,
       maskMove467)]⟩,
     ⟨(blockIndex 37), (blockIndex 58), mark37, mark58, template172, [
       (EN.Certificate.SharedKeys.v07228, maskMove207), (EN.Certificate.SharedKeys.v07725,
       maskMove467)]⟩,
     ⟨(blockIndex 37), (blockIndex 59), mark37, mark59, template172, [
       (EN.Certificate.SharedKeys.v07271, maskMove206), (EN.Certificate.SharedKeys.v07817,
       maskMove467)]⟩,
     ⟨(blockIndex 37), (blockIndex 60), mark37, mark60, template173, [
       (EN.Certificate.SharedKeys.v09746, maskMove227), (EN.Certificate.SharedKeys.v10278,
       maskMove484)]⟩,
     ⟨(blockIndex 37), (blockIndex 61), mark37, mark61, template173, [
       (EN.Certificate.SharedKeys.v09750, maskMove226), (EN.Certificate.SharedKeys.v10284,
       maskMove483)]⟩,
     ⟨(blockIndex 37), (blockIndex 62), mark37, mark62, template173, [
       (EN.Certificate.SharedKeys.v09750, maskMove227), (EN.Certificate.SharedKeys.v10284,
       maskMove484)]⟩] (by checked_rfl)

end Representatives1888

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives1920


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 63), mark37, mark63, template173, [
      (EN.Certificate.SharedKeys.v09753, maskMove228), (EN.Certificate.SharedKeys.v10296,
      maskMove483)]⟩,
     ⟨(blockIndex 37), (blockIndex 64), mark37, mark64, template173, [
       (EN.Certificate.SharedKeys.v09757, maskMove226), (EN.Certificate.SharedKeys.v10303,
       maskMove483)]⟩,
     ⟨(blockIndex 37), (blockIndex 65), mark37, mark65, template174, [
       (EN.Certificate.SharedKeys.v09858, maskMove231), (EN.Certificate.SharedKeys.v10477,
       maskMove486)]⟩,
     ⟨(blockIndex 37), (blockIndex 66), mark37, mark66, template174, [
       (EN.Certificate.SharedKeys.v09865, maskMove231), (EN.Certificate.SharedKeys.v10484,
       maskMove486)]⟩,
     ⟨(blockIndex 37), (blockIndex 67), mark37, mark67, template174, [
       (EN.Certificate.SharedKeys.v09872, maskMove231), (EN.Certificate.SharedKeys.v10491,
       maskMove486)]⟩,
     ⟨(blockIndex 37), (blockIndex 68), mark37, mark68, template174, [
       (EN.Certificate.SharedKeys.v09809, maskMove231), (EN.Certificate.SharedKeys.v10421,
       maskMove486)]⟩,
     ⟨(blockIndex 37), (blockIndex 69), mark37, mark69, template174, [
       (EN.Certificate.SharedKeys.v09879, maskMove231), (EN.Certificate.SharedKeys.v10505,
       maskMove486)]⟩,
     ⟨(blockIndex 37), (blockIndex 70), mark37, mark70, template174, [
       (EN.Certificate.SharedKeys.v09886, maskMove231), (EN.Certificate.SharedKeys.v10512,
       maskMove486)]⟩,
     ⟨(blockIndex 37), (blockIndex 71), mark37, mark71, template175, [
       (EN.Certificate.SharedKeys.v09760, maskMove264), (EN.Certificate.SharedKeys.v10309,
       maskMove535)]⟩,
     ⟨(blockIndex 37), (blockIndex 72), mark37, mark72, template175, [
       (EN.Certificate.SharedKeys.v09749, maskMove264), (EN.Certificate.SharedKeys.v10283,
       maskMove535)]⟩,
     ⟨(blockIndex 37), (blockIndex 73), mark37, mark73, template175, [
       (EN.Certificate.SharedKeys.v09766, maskMove265), (EN.Certificate.SharedKeys.v10315,
       maskMove536)]⟩,
     ⟨(blockIndex 37), (blockIndex 74), mark37, mark74, template175, [
       (EN.Certificate.SharedKeys.v09772, maskMove264), (EN.Certificate.SharedKeys.v10328,
       maskMove535)]⟩,
     ⟨(blockIndex 37), (blockIndex 75), mark37, mark75, template175, [
       (EN.Certificate.SharedKeys.v09776, maskMove264), (EN.Certificate.SharedKeys.v10335,
       maskMove535)]⟩,
     ⟨(blockIndex 37), (blockIndex 76), mark37, mark76, template176, [
       (EN.Certificate.SharedKeys.v09906, maskMove269), (EN.Certificate.SharedKeys.v10532,
       maskMove538)]⟩,
     ⟨(blockIndex 37), (blockIndex 77), mark37, mark77, template176, [
       (EN.Certificate.SharedKeys.v09864, maskMove269), (EN.Certificate.SharedKeys.v10483,
       maskMove538)]⟩,
     ⟨(blockIndex 37), (blockIndex 78), mark37, mark78, template176, [
       (EN.Certificate.SharedKeys.v09913, maskMove269), (EN.Certificate.SharedKeys.v10539,
       maskMove538)]⟩,
     ⟨(blockIndex 37), (blockIndex 79), mark37, mark79, template176, [
       (EN.Certificate.SharedKeys.v09815, maskMove269), (EN.Certificate.SharedKeys.v10427,
       maskMove538)]⟩,
     ⟨(blockIndex 37), (blockIndex 80), mark37, mark80, template176, [
       (EN.Certificate.SharedKeys.v09920, maskMove269), (EN.Certificate.SharedKeys.v10553,
       maskMove538)]⟩,
     ⟨(blockIndex 37), (blockIndex 81), mark37, mark81, template176, [
       (EN.Certificate.SharedKeys.v09927, maskMove269), (EN.Certificate.SharedKeys.v10560,
       maskMove538)]⟩,
     ⟨(blockIndex 37), (blockIndex 82), mark37, mark82, template177, [
       (EN.Certificate.SharedKeys.v10932, maskMove284), (EN.Certificate.SharedKeys.v11199,
       maskMove557)]⟩,
     ⟨(blockIndex 37), (blockIndex 83), mark37, mark83, template177, [
       (EN.Certificate.SharedKeys.v10935, maskMove285), (EN.Certificate.SharedKeys.v11205,
       maskMove558)]⟩,
     ⟨(blockIndex 37), (blockIndex 84), mark37, mark84, template177, [
       (EN.Certificate.SharedKeys.v10942, maskMove284), (EN.Certificate.SharedKeys.v11212,
       maskMove557)]⟩,
     ⟨(blockIndex 37), (blockIndex 85), mark37, mark85, template177, [
       (EN.Certificate.SharedKeys.v10938, maskMove288), (EN.Certificate.SharedKeys.v11138,
       maskMove557)]⟩,
     ⟨(blockIndex 37), (blockIndex 86), mark37, mark86, template177, [
       (EN.Certificate.SharedKeys.v10948, maskMove287), (EN.Certificate.SharedKeys.v11144,
       maskMove558)]⟩,
     ⟨(blockIndex 37), (blockIndex 87), mark37, mark87, template177, [
       (EN.Certificate.SharedKeys.v10952, maskMove284), (EN.Certificate.SharedKeys.v11179,
       maskMove557)]⟩,
     ⟨(blockIndex 37), (blockIndex 88), mark37, mark88, template178, [
       (EN.Certificate.SharedKeys.v10998, maskMove294), (EN.Certificate.SharedKeys.v11424,
       maskMove563)]⟩,
     ⟨(blockIndex 37), (blockIndex 89), mark37, mark89, template178, [
       (EN.Certificate.SharedKeys.v11004, maskMove295), (EN.Certificate.SharedKeys.v11430,
       maskMove564)]⟩,
     ⟨(blockIndex 37), (blockIndex 90), mark37, mark90, template178, [
       (EN.Certificate.SharedKeys.v11011, maskMove294), (EN.Certificate.SharedKeys.v11437,
       maskMove563)]⟩,
     ⟨(blockIndex 37), (blockIndex 91), mark37, mark91, template178, [
       (EN.Certificate.SharedKeys.v10979, maskMove294), (EN.Certificate.SharedKeys.v11284,
       maskMove563)]⟩,
     ⟨(blockIndex 37), (blockIndex 92), mark37, mark92, template178, [
       (EN.Certificate.SharedKeys.v11018, maskMove294), (EN.Certificate.SharedKeys.v11363,
       maskMove563)]⟩,
     ⟨(blockIndex 37), (blockIndex 93), mark37, mark93, template178, [
       (EN.Certificate.SharedKeys.v11023, maskMove297), (EN.Certificate.SharedKeys.v11369,
       maskMove564)]⟩,
     ⟨(blockIndex 37), (blockIndex 94), mark37, mark94, template178, [
       (EN.Certificate.SharedKeys.v11029, maskMove294), (EN.Certificate.SharedKeys.v11404,
       maskMove563)]⟩] (by checked_rfl)

end Representatives1920

namespace Representatives1952


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 38), mark38, mark38, template168, [
      (EN.Certificate.SharedKeys.v07411, maskMove152), (EN.Certificate.SharedKeys.v09090,
      maskMove425)]⟩,
     ⟨(blockIndex 38), (blockIndex 39), mark38, mark39, template168, [
       (EN.Certificate.SharedKeys.v07436, maskMove152), (EN.Certificate.SharedKeys.v09101,
       maskMove425)]⟩,
     ⟨(blockIndex 38), (blockIndex 40), mark38, mark40, template168, [
       (EN.Certificate.SharedKeys.v07430, maskMove153), (EN.Certificate.SharedKeys.v09120,
       maskMove426)]⟩,
     ⟨(blockIndex 38), (blockIndex 41), mark38, mark41, template168, [
       (EN.Certificate.SharedKeys.v07418, maskMove153), (EN.Certificate.SharedKeys.v09113,
       maskMove426)]⟩,
     ⟨(blockIndex 38), (blockIndex 42), mark38, mark42, template169, [
       (EN.Certificate.SharedKeys.v08348, maskMove155), (EN.Certificate.SharedKeys.v09226,
       maskMove428)]⟩,
     ⟨(blockIndex 38), (blockIndex 43), mark38, mark43, template169, [
       (EN.Certificate.SharedKeys.v08341, maskMove155), (EN.Certificate.SharedKeys.v09219,
       maskMove428)]⟩,
     ⟨(blockIndex 38), (blockIndex 44), mark38, mark44, template169, [
       (EN.Certificate.SharedKeys.v08361, maskMove155), (EN.Certificate.SharedKeys.v09232,
       maskMove428)]⟩,
     ⟨(blockIndex 38), (blockIndex 45), mark38, mark45, template169, [
       (EN.Certificate.SharedKeys.v08354, maskMove155), (EN.Certificate.SharedKeys.v09186,
       maskMove428)]⟩,
     ⟨(blockIndex 38), (blockIndex 46), mark38, mark46, template169, [
       (EN.Certificate.SharedKeys.v08382, maskMove155), (EN.Certificate.SharedKeys.v09253,
       maskMove428)]⟩,
     ⟨(blockIndex 38), (blockIndex 47), mark38, mark47, template169, [
       (EN.Certificate.SharedKeys.v08368, maskMove155), (EN.Certificate.SharedKeys.v09246,
       maskMove428)]⟩,
     ⟨(blockIndex 38), (blockIndex 48), mark38, mark48, template170, [
       (EN.Certificate.SharedKeys.v01297, maskMove32)]⟩,
     ⟨(blockIndex 38), (blockIndex 49), mark38, mark49, template171, [
       (EN.Certificate.SharedKeys.v07045, maskMove203), (EN.Certificate.SharedKeys.v07602,
       maskMove460)]⟩,
     ⟨(blockIndex 38), (blockIndex 50), mark38, mark50, template170, [
       (EN.Certificate.SharedKeys.v01276, maskMove32)]⟩,
     ⟨(blockIndex 38), (blockIndex 51), mark38, mark51, template171, [
       (EN.Certificate.SharedKeys.v07038, maskMove203), (EN.Certificate.SharedKeys.v07595,
       maskMove460)]⟩,
     ⟨(blockIndex 38), (blockIndex 52), mark38, mark52, template170, [
       (EN.Certificate.SharedKeys.v01313, maskMove32)]⟩,
     ⟨(blockIndex 38), (blockIndex 53), mark38, mark53, template171, [
       (EN.Certificate.SharedKeys.v07018, maskMove203), (EN.Certificate.SharedKeys.v07571,
       maskMove460)]⟩,
     ⟨(blockIndex 38), (blockIndex 54), mark38, mark54, template171, [
       (EN.Certificate.SharedKeys.v07065, maskMove203), (EN.Certificate.SharedKeys.v07617,
       maskMove460)]⟩,
     ⟨(blockIndex 38), (blockIndex 55), mark38, mark55, template172, [
       (EN.Certificate.SharedKeys.v07253, maskMove208), (EN.Certificate.SharedKeys.v07789,
       maskMove468)]⟩,
     ⟨(blockIndex 38), (blockIndex 56), mark38, mark56, template172, [
       (EN.Certificate.SharedKeys.v07247, maskMove208), (EN.Certificate.SharedKeys.v07782,
       maskMove468)]⟩,
     ⟨(blockIndex 38), (blockIndex 57), mark38, mark57, template172, [
       (EN.Certificate.SharedKeys.v07227, maskMove208), (EN.Certificate.SharedKeys.v07756,
       maskMove468)]⟩,
     ⟨(blockIndex 38), (blockIndex 58), mark38, mark58, template172, [
       (EN.Certificate.SharedKeys.v07227, maskMove209), (EN.Certificate.SharedKeys.v07724,
       maskMove468)]⟩,
     ⟨(blockIndex 38), (blockIndex 59), mark38, mark59, template172, [
       (EN.Certificate.SharedKeys.v07270, maskMove208), (EN.Certificate.SharedKeys.v07816,
       maskMove468)]⟩,
     ⟨(blockIndex 38), (blockIndex 60), mark38, mark60, template173, [
       (EN.Certificate.SharedKeys.v09750, maskMove226), (EN.Certificate.SharedKeys.v10284,
       maskMove483)]⟩,
     ⟨(blockIndex 38), (blockIndex 61), mark38, mark61, template173, [
       (EN.Certificate.SharedKeys.v09761, maskMove226), (EN.Certificate.SharedKeys.v10310,
       maskMove483)]⟩,
     ⟨(blockIndex 38), (blockIndex 62), mark38, mark62, template173, [
       (EN.Certificate.SharedKeys.v09767, maskMove227), (EN.Certificate.SharedKeys.v10316,
       maskMove484)]⟩,
     ⟨(blockIndex 38), (blockIndex 63), mark38, mark63, template173, [
       (EN.Certificate.SharedKeys.v09773, maskMove226), (EN.Certificate.SharedKeys.v10329,
       maskMove483)]⟩,
     ⟨(blockIndex 38), (blockIndex 64), mark38, mark64, template173, [
       (EN.Certificate.SharedKeys.v09777, maskMove226), (EN.Certificate.SharedKeys.v10336,
       maskMove483)]⟩,
     ⟨(blockIndex 38), (blockIndex 65), mark38, mark65, template174, [
       (EN.Certificate.SharedKeys.v09865, maskMove231), (EN.Certificate.SharedKeys.v10484,
       maskMove486)]⟩,
     ⟨(blockIndex 38), (blockIndex 66), mark38, mark66, template174, [
       (EN.Certificate.SharedKeys.v09907, maskMove231), (EN.Certificate.SharedKeys.v10533,
       maskMove486)]⟩,
     ⟨(blockIndex 38), (blockIndex 67), mark38, mark67, template174, [
       (EN.Certificate.SharedKeys.v09914, maskMove231), (EN.Certificate.SharedKeys.v10540,
       maskMove486)]⟩,
     ⟨(blockIndex 38), (blockIndex 68), mark38, mark68, template174, [
       (EN.Certificate.SharedKeys.v09816, maskMove231), (EN.Certificate.SharedKeys.v10428,
       maskMove486)]⟩,
     ⟨(blockIndex 38), (blockIndex 69), mark38, mark69, template174, [
       (EN.Certificate.SharedKeys.v09921, maskMove231), (EN.Certificate.SharedKeys.v10554,
       maskMove486)]⟩] (by checked_rfl)

end Representatives1952

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives1984


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 70), mark38, mark70, template174, [
      (EN.Certificate.SharedKeys.v09928, maskMove231), (EN.Certificate.SharedKeys.v10561,
      maskMove486)]⟩,
     ⟨(blockIndex 38), (blockIndex 71), mark38, mark71, template175, [
       (EN.Certificate.SharedKeys.v09749, maskMove264), (EN.Certificate.SharedKeys.v10283,
       maskMove535)]⟩,
     ⟨(blockIndex 38), (blockIndex 72), mark38, mark72, template175, [
       (EN.Certificate.SharedKeys.v09745, maskMove265), (EN.Certificate.SharedKeys.v10277,
       maskMove536)]⟩,
     ⟨(blockIndex 38), (blockIndex 73), mark38, mark73, template175, [
       (EN.Certificate.SharedKeys.v09748, maskMove265), (EN.Certificate.SharedKeys.v10282,
       maskMove536)]⟩,
     ⟨(blockIndex 38), (blockIndex 74), mark38, mark74, template175, [
       (EN.Certificate.SharedKeys.v09752, maskMove266), (EN.Certificate.SharedKeys.v10295,
       maskMove535)]⟩,
     ⟨(blockIndex 38), (blockIndex 75), mark38, mark75, template175, [
       (EN.Certificate.SharedKeys.v09756, maskMove264), (EN.Certificate.SharedKeys.v10302,
       maskMove535)]⟩,
     ⟨(blockIndex 38), (blockIndex 76), mark38, mark76, template176, [
       (EN.Certificate.SharedKeys.v09864, maskMove269), (EN.Certificate.SharedKeys.v10483,
       maskMove538)]⟩,
     ⟨(blockIndex 38), (blockIndex 77), mark38, mark77, template176, [
       (EN.Certificate.SharedKeys.v09857, maskMove269), (EN.Certificate.SharedKeys.v10476,
       maskMove538)]⟩,
     ⟨(blockIndex 38), (blockIndex 78), mark38, mark78, template176, [
       (EN.Certificate.SharedKeys.v09871, maskMove269), (EN.Certificate.SharedKeys.v10490,
       maskMove538)]⟩,
     ⟨(blockIndex 38), (blockIndex 79), mark38, mark79, template176, [
       (EN.Certificate.SharedKeys.v09808, maskMove269), (EN.Certificate.SharedKeys.v10420,
       maskMove538)]⟩,
     ⟨(blockIndex 38), (blockIndex 80), mark38, mark80, template176, [
       (EN.Certificate.SharedKeys.v09878, maskMove269), (EN.Certificate.SharedKeys.v10504,
       maskMove538)]⟩,
     ⟨(blockIndex 38), (blockIndex 81), mark38, mark81, template176, [
       (EN.Certificate.SharedKeys.v09885, maskMove269), (EN.Certificate.SharedKeys.v10511,
       maskMove538)]⟩,
     ⟨(blockIndex 38), (blockIndex 82), mark38, mark82, template177, [
       (EN.Certificate.SharedKeys.v10935, maskMove285), (EN.Certificate.SharedKeys.v11205,
       maskMove558)]⟩,
     ⟨(blockIndex 38), (blockIndex 83), mark38, mark83, template177, [
       (EN.Certificate.SharedKeys.v10931, maskMove285), (EN.Certificate.SharedKeys.v11198,
       maskMove558)]⟩,
     ⟨(blockIndex 38), (blockIndex 84), mark38, mark84, template177, [
       (EN.Certificate.SharedKeys.v10941, maskMove285), (EN.Certificate.SharedKeys.v11211,
       maskMove558)]⟩,
     ⟨(blockIndex 38), (blockIndex 85), mark38, mark85, template177, [
       (EN.Certificate.SharedKeys.v10948, maskMove285), (EN.Certificate.SharedKeys.v11145,
       maskMove557)]⟩,
     ⟨(blockIndex 38), (blockIndex 86), mark38, mark86, template177, [
       (EN.Certificate.SharedKeys.v10937, maskMove289), (EN.Certificate.SharedKeys.v11137,
       maskMove558)]⟩,
     ⟨(blockIndex 38), (blockIndex 87), mark38, mark87, template177, [
       (EN.Certificate.SharedKeys.v10951, maskMove285), (EN.Certificate.SharedKeys.v11178,
       maskMove558)]⟩,
     ⟨(blockIndex 38), (blockIndex 88), mark38, mark88, template178, [
       (EN.Certificate.SharedKeys.v11004, maskMove295), (EN.Certificate.SharedKeys.v11430,
       maskMove564)]⟩,
     ⟨(blockIndex 38), (blockIndex 89), mark38, mark89, template178, [
       (EN.Certificate.SharedKeys.v10997, maskMove295), (EN.Certificate.SharedKeys.v11423,
       maskMove564)]⟩,
     ⟨(blockIndex 38), (blockIndex 90), mark38, mark90, template178, [
       (EN.Certificate.SharedKeys.v11010, maskMove295), (EN.Certificate.SharedKeys.v11436,
       maskMove564)]⟩,
     ⟨(blockIndex 38), (blockIndex 91), mark38, mark91, template178, [
       (EN.Certificate.SharedKeys.v10978, maskMove295), (EN.Certificate.SharedKeys.v11283,
       maskMove564)]⟩,
     ⟨(blockIndex 38), (blockIndex 92), mark38, mark92, template178, [
       (EN.Certificate.SharedKeys.v11023, maskMove295), (EN.Certificate.SharedKeys.v11370,
       maskMove563)]⟩,
     ⟨(blockIndex 38), (blockIndex 93), mark38, mark93, template178, [
       (EN.Certificate.SharedKeys.v11017, maskMove295), (EN.Certificate.SharedKeys.v11362,
       maskMove564)]⟩,
     ⟨(blockIndex 38), (blockIndex 94), mark38, mark94, template178, [
       (EN.Certificate.SharedKeys.v11028, maskMove295), (EN.Certificate.SharedKeys.v11403,
       maskMove564)]⟩,
     ⟨(blockIndex 39), (blockIndex 39), mark39, mark39, template168, [
       (EN.Certificate.SharedKeys.v07473, maskMove152), (EN.Certificate.SharedKeys.v09127,
       maskMove425)]⟩,
     ⟨(blockIndex 39), (blockIndex 40), mark39, mark40, template168, [
       (EN.Certificate.SharedKeys.v07468, maskMove151), (EN.Certificate.SharedKeys.v09138,
       maskMove424)]⟩,
     ⟨(blockIndex 39), (blockIndex 41), mark39, mark41, template168, [
       (EN.Certificate.SharedKeys.v07467, maskMove153), (EN.Certificate.SharedKeys.v09137,
       maskMove426)]⟩,
     ⟨(blockIndex 39), (blockIndex 42), mark39, mark42, template169, [
       (EN.Certificate.SharedKeys.v08362, maskMove154), (EN.Certificate.SharedKeys.v09233,
       maskMove427)]⟩,
     ⟨(blockIndex 39), (blockIndex 43), mark39, mark43, template169, [
       (EN.Certificate.SharedKeys.v08361, maskMove155), (EN.Certificate.SharedKeys.v09232,
       maskMove428)]⟩,
     ⟨(blockIndex 39), (blockIndex 44), mark39, mark44, template169, [
       (EN.Certificate.SharedKeys.v08422, maskMove155), (EN.Certificate.SharedKeys.v09274,
       maskMove428)]⟩,
     ⟨(blockIndex 39), (blockIndex 45), mark39, mark45, template169, [
       (EN.Certificate.SharedKeys.v08402, maskMove155), (EN.Certificate.SharedKeys.v09193,
       maskMove428)]⟩] (by checked_rfl)

end Representatives1984

namespace Representatives2016


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 46), mark39, mark46, template169, [
      (EN.Certificate.SharedKeys.v08429, maskMove154), (EN.Certificate.SharedKeys.v09287,
      maskMove427)]⟩,
     ⟨(blockIndex 39), (blockIndex 47), mark39, mark47, template169, [
       (EN.Certificate.SharedKeys.v08428, maskMove155), (EN.Certificate.SharedKeys.v09286,
       maskMove428)]⟩,
     ⟨(blockIndex 39), (blockIndex 48), mark39, mark48, template170, [
       (EN.Certificate.SharedKeys.v01316, maskMove31)]⟩,
     ⟨(blockIndex 39), (blockIndex 49), mark39, mark49, template171, [
       (EN.Certificate.SharedKeys.v07019, maskMove202), (EN.Certificate.SharedKeys.v07572,
       maskMove459)]⟩,
     ⟨(blockIndex 39), (blockIndex 50), mark39, mark50, template170, [
       (EN.Certificate.SharedKeys.v01313, maskMove32)]⟩,
     ⟨(blockIndex 39), (blockIndex 51), mark39, mark51, template171, [
       (EN.Certificate.SharedKeys.v07018, maskMove203), (EN.Certificate.SharedKeys.v07571,
       maskMove460)]⟩,
     ⟨(blockIndex 39), (blockIndex 52), mark39, mark52, template170, [
       (EN.Certificate.SharedKeys.v01376, maskMove32)]⟩,
     ⟨(blockIndex 39), (blockIndex 53), mark39, mark53, template171, [
       (EN.Certificate.SharedKeys.v07012, maskMove203), (EN.Certificate.SharedKeys.v07565,
       maskMove460)]⟩,
     ⟨(blockIndex 39), (blockIndex 54), mark39, mark54, template171, [
       (EN.Certificate.SharedKeys.v07032, maskMove203), (EN.Certificate.SharedKeys.v07589,
       maskMove460)]⟩,
     ⟨(blockIndex 39), (blockIndex 55), mark39, mark55, template172, [
       (EN.Certificate.SharedKeys.v07228, maskMove206), (EN.Certificate.SharedKeys.v07757,
       maskMove467)]⟩,
     ⟨(blockIndex 39), (blockIndex 56), mark39, mark56, template172, [
       (EN.Certificate.SharedKeys.v07227, maskMove208), (EN.Certificate.SharedKeys.v07756,
       maskMove468)]⟩,
     ⟨(blockIndex 39), (blockIndex 57), mark39, mark57, template172, [
       (EN.Certificate.SharedKeys.v07216, maskMove208), (EN.Certificate.SharedKeys.v07750,
       maskMove468)]⟩,
     ⟨(blockIndex 39), (blockIndex 58), mark39, mark58, template172, [
       (EN.Certificate.SharedKeys.v07222, maskMove208), (EN.Certificate.SharedKeys.v07718,
       maskMove468)]⟩,
     ⟨(blockIndex 39), (blockIndex 59), mark39, mark59, template172, [
       (EN.Certificate.SharedKeys.v07241, maskMove208), (EN.Certificate.SharedKeys.v07776,
       maskMove468)]⟩,
     ⟨(blockIndex 39), (blockIndex 60), mark39, mark60, template173, [
       (EN.Certificate.SharedKeys.v09750, maskMove227), (EN.Certificate.SharedKeys.v10284,
       maskMove484)]⟩,
     ⟨(blockIndex 39), (blockIndex 61), mark39, mark61, template173, [
       (EN.Certificate.SharedKeys.v09767, maskMove227), (EN.Certificate.SharedKeys.v10316,
       maskMove484)]⟩,
     ⟨(blockIndex 39), (blockIndex 62), mark39, mark62, template173, [
       (EN.Certificate.SharedKeys.v09761, maskMove227), (EN.Certificate.SharedKeys.v10310,
       maskMove484)]⟩,
     ⟨(blockIndex 39), (blockIndex 63), mark39, mark63, template173, [
       (EN.Certificate.SharedKeys.v09784, maskMove227), (EN.Certificate.SharedKeys.v10343,
       maskMove484)]⟩,
     ⟨(blockIndex 39), (blockIndex 64), mark39, mark64, template173, [
       (EN.Certificate.SharedKeys.v09788, maskMove227), (EN.Certificate.SharedKeys.v10350,
       maskMove484)]⟩,
     ⟨(blockIndex 39), (blockIndex 65), mark39, mark65, template174, [
       (EN.Certificate.SharedKeys.v09872, maskMove231), (EN.Certificate.SharedKeys.v10491,
       maskMove486)]⟩,
     ⟨(blockIndex 39), (blockIndex 66), mark39, mark66, template174, [
       (EN.Certificate.SharedKeys.v09914, maskMove231), (EN.Certificate.SharedKeys.v10540,
       maskMove486)]⟩,
     ⟨(blockIndex 39), (blockIndex 67), mark39, mark67, template174, [
       (EN.Certificate.SharedKeys.v09949, maskMove231), (EN.Certificate.SharedKeys.v10582,
       maskMove486)]⟩,
     ⟨(blockIndex 39), (blockIndex 68), mark39, mark68, template174, [
       (EN.Certificate.SharedKeys.v09823, maskMove231), (EN.Certificate.SharedKeys.v10435,
       maskMove486)]⟩,
     ⟨(blockIndex 39), (blockIndex 69), mark39, mark69, template174, [
       (EN.Certificate.SharedKeys.v09956, maskMove231), (EN.Certificate.SharedKeys.v10596,
       maskMove486)]⟩,
     ⟨(blockIndex 39), (blockIndex 70), mark39, mark70, template174, [
       (EN.Certificate.SharedKeys.v09963, maskMove231), (EN.Certificate.SharedKeys.v10603,
       maskMove486)]⟩,
     ⟨(blockIndex 39), (blockIndex 71), mark39, mark71, template175, [
       (EN.Certificate.SharedKeys.v09766, maskMove265), (EN.Certificate.SharedKeys.v10315,
       maskMove536)]⟩,
     ⟨(blockIndex 39), (blockIndex 72), mark39, mark72, template175, [
       (EN.Certificate.SharedKeys.v09748, maskMove265), (EN.Certificate.SharedKeys.v10282,
       maskMove536)]⟩,
     ⟨(blockIndex 39), (blockIndex 73), mark39, mark73, template175, [
       (EN.Certificate.SharedKeys.v09759, maskMove265), (EN.Certificate.SharedKeys.v10308,
       maskMove536)]⟩,
     ⟨(blockIndex 39), (blockIndex 74), mark39, mark74, template175, [
       (EN.Certificate.SharedKeys.v09782, maskMove265), (EN.Certificate.SharedKeys.v10341,
       maskMove536)]⟩,
     ⟨(blockIndex 39), (blockIndex 75), mark39, mark75, template175, [
       (EN.Certificate.SharedKeys.v09786, maskMove265), (EN.Certificate.SharedKeys.v10348,
       maskMove536)]⟩,
     ⟨(blockIndex 39), (blockIndex 76), mark39, mark76, template176, [
       (EN.Certificate.SharedKeys.v09913, maskMove269), (EN.Certificate.SharedKeys.v10539,
       maskMove538)]⟩,
     ⟨(blockIndex 39), (blockIndex 77), mark39, mark77, template176, [
       (EN.Certificate.SharedKeys.v09871, maskMove269), (EN.Certificate.SharedKeys.v10490,
       maskMove538)]⟩] (by checked_rfl)

end Representatives2016

end EN.Certificate.ReplayFlagActions.Block312
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives2048


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 78), mark39, mark78, template176, [
      (EN.Certificate.SharedKeys.v09948, maskMove269), (EN.Certificate.SharedKeys.v10581,
      maskMove538)]⟩,
     ⟨(blockIndex 39), (blockIndex 79), mark39, mark79, template176, [
       (EN.Certificate.SharedKeys.v09822, maskMove269), (EN.Certificate.SharedKeys.v10434,
       maskMove538)]⟩,
     ⟨(blockIndex 39), (blockIndex 80), mark39, mark80, template176, [
       (EN.Certificate.SharedKeys.v09955, maskMove269), (EN.Certificate.SharedKeys.v10595,
       maskMove538)]⟩,
     ⟨(blockIndex 39), (blockIndex 81), mark39, mark81, template176, [
       (EN.Certificate.SharedKeys.v09962, maskMove269), (EN.Certificate.SharedKeys.v10602,
       maskMove538)]⟩,
     ⟨(blockIndex 39), (blockIndex 82), mark39, mark82, template177, [
       (EN.Certificate.SharedKeys.v10942, maskMove284), (EN.Certificate.SharedKeys.v11212,
       maskMove557)]⟩,
     ⟨(blockIndex 39), (blockIndex 83), mark39, mark83, template177, [
       (EN.Certificate.SharedKeys.v10941, maskMove285), (EN.Certificate.SharedKeys.v11211,
       maskMove558)]⟩,
     ⟨(blockIndex 39), (blockIndex 84), mark39, mark84, template177, [
       (EN.Certificate.SharedKeys.v10958, maskMove285), (EN.Certificate.SharedKeys.v11232,
       maskMove558)]⟩,
     ⟨(blockIndex 39), (blockIndex 85), mark39, mark85, template177, [
       (EN.Certificate.SharedKeys.v10952, maskMove286), (EN.Certificate.SharedKeys.v11152,
       maskMove557)]⟩,
     ⟨(blockIndex 39), (blockIndex 86), mark39, mark86, template177, [
       (EN.Certificate.SharedKeys.v10951, maskMove287), (EN.Certificate.SharedKeys.v11151,
       maskMove558)]⟩,
     ⟨(blockIndex 39), (blockIndex 87), mark39, mark87, template177, [
       (EN.Certificate.SharedKeys.v10964, maskMove287), (EN.Certificate.SharedKeys.v11185,
       maskMove558)]⟩,
     ⟨(blockIndex 39), (blockIndex 88), mark39, mark88, template178, [
       (EN.Certificate.SharedKeys.v11011, maskMove294), (EN.Certificate.SharedKeys.v11437,
       maskMove563)]⟩,
     ⟨(blockIndex 39), (blockIndex 89), mark39, mark89, template178, [
       (EN.Certificate.SharedKeys.v11010, maskMove295), (EN.Certificate.SharedKeys.v11436,
       maskMove564)]⟩,
     ⟨(blockIndex 39), (blockIndex 90), mark39, mark90, template178, [
       (EN.Certificate.SharedKeys.v11049, maskMove295), (EN.Certificate.SharedKeys.v11457,
       maskMove564)]⟩,
     ⟨(blockIndex 39), (blockIndex 91), mark39, mark91, template178, [
       (EN.Certificate.SharedKeys.v10985, maskMove295), (EN.Certificate.SharedKeys.v11290,
       maskMove564)]⟩,
     ⟨(blockIndex 39), (blockIndex 92), mark39, mark92, template178, [
       (EN.Certificate.SharedKeys.v11029, maskMove296), (EN.Certificate.SharedKeys.v11377,
       maskMove563)]⟩,
     ⟨(blockIndex 39), (blockIndex 93), mark39, mark93, template178, [
       (EN.Certificate.SharedKeys.v11028, maskMove297), (EN.Certificate.SharedKeys.v11376,
       maskMove564)]⟩,
     ⟨(blockIndex 39), (blockIndex 94), mark39, mark94, template178, [
       (EN.Certificate.SharedKeys.v11055, maskMove295), (EN.Certificate.SharedKeys.v11410,
       maskMove564)]⟩,
     ⟨(blockIndex 40), (blockIndex 40), mark40, mark40, template168, [
       (EN.Certificate.SharedKeys.v07450, maskMove150), (EN.Certificate.SharedKeys.v09170,
       maskMove423)]⟩,
     ⟨(blockIndex 40), (blockIndex 41), mark40, mark41, template168, [
       (EN.Certificate.SharedKeys.v07461, maskMove153), (EN.Certificate.SharedKeys.v09175,
       maskMove426)]⟩,
     ⟨(blockIndex 40), (blockIndex 42), mark40, mark42, template169, [
       (EN.Certificate.SharedKeys.v08376, maskMove154), (EN.Certificate.SharedKeys.v09261,
       maskMove427)]⟩,
     ⟨(blockIndex 40), (blockIndex 43), mark40, mark43, template169, [
       (EN.Certificate.SharedKeys.v08389, maskMove155), (EN.Certificate.SharedKeys.v09267,
       maskMove428)]⟩,
     ⟨(blockIndex 40), (blockIndex 44), mark40, mark44, template169, [
       (EN.Certificate.SharedKeys.v08436, maskMove154), (EN.Certificate.SharedKeys.v09294,
       maskMove427)]⟩,
     ⟨(blockIndex 40), (blockIndex 45), mark40, mark45, template169, [
       (EN.Certificate.SharedKeys.v08416, maskMove154), (EN.Certificate.SharedKeys.v09213,
       maskMove427)]⟩,
     ⟨(blockIndex 40), (blockIndex 46), mark40, mark46, template169, [
       (EN.Certificate.SharedKeys.v08450, maskMove154), (EN.Certificate.SharedKeys.v09334,
       maskMove427)]⟩,
     ⟨(blockIndex 40), (blockIndex 47), mark40, mark47, template169, [
       (EN.Certificate.SharedKeys.v08462, maskMove155), (EN.Certificate.SharedKeys.v09340,
       maskMove428)]⟩,
     ⟨(blockIndex 40), (blockIndex 48), mark40, mark48, template170, [
       (EN.Certificate.SharedKeys.v01337, maskMove31)]⟩,
     ⟨(blockIndex 40), (blockIndex 49), mark40, mark49, template171, [
       (EN.Certificate.SharedKeys.v07052, maskMove202), (EN.Certificate.SharedKeys.v07609,
       maskMove459)]⟩,
     ⟨(blockIndex 40), (blockIndex 50), mark40, mark50, template170, [
       (EN.Certificate.SharedKeys.v01355, maskMove32)]⟩,
     ⟨(blockIndex 40), (blockIndex 51), mark40, mark51, template171, [
       (EN.Certificate.SharedKeys.v07058, maskMove203), (EN.Certificate.SharedKeys.v07613,
       maskMove460)]⟩,
     ⟨(blockIndex 40), (blockIndex 52), mark40, mark52, template170, [
       (EN.Certificate.SharedKeys.v01395, maskMove31)]⟩,
     ⟨(blockIndex 40), (blockIndex 53), mark40, mark53, template171, [
       (EN.Certificate.SharedKeys.v07026, maskMove202), (EN.Certificate.SharedKeys.v07583,
       maskMove459)]⟩,
     ⟨(blockIndex 40), (blockIndex 54), mark40, mark54, template171, [
       (EN.Certificate.SharedKeys.v07086, maskMove202), (EN.Certificate.SharedKeys.v07618,
       maskMove461)]⟩] (by checked_rfl)

end Representatives2048

namespace Representatives2080


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 55), mark40, mark55, template172, [
      (EN.Certificate.SharedKeys.v07259, maskMove206), (EN.Certificate.SharedKeys.v07803,
      maskMove467)]⟩,
     ⟨(blockIndex 40), (blockIndex 56), mark40, mark56, template172, [
       (EN.Certificate.SharedKeys.v07264, maskMove208), (EN.Certificate.SharedKeys.v07809,
       maskMove468)]⟩,
     ⟨(blockIndex 40), (blockIndex 57), mark40, mark57, template172, [
       (EN.Certificate.SharedKeys.v07235, maskMove206), (EN.Certificate.SharedKeys.v07770,
       maskMove467)]⟩,
     ⟨(blockIndex 40), (blockIndex 58), mark40, mark58, template172, [
       (EN.Certificate.SharedKeys.v07235, maskMove207), (EN.Certificate.SharedKeys.v07738,
       maskMove467)]⟩,
     ⟨(blockIndex 40), (blockIndex 59), mark40, mark59, template172, [
       (EN.Certificate.SharedKeys.v07288, maskMove206), (EN.Certificate.SharedKeys.v07856,
       maskMove467)]⟩,
     ⟨(blockIndex 40), (blockIndex 60), mark40, mark60, template173, [
       (EN.Certificate.SharedKeys.v09753, maskMove229), (EN.Certificate.SharedKeys.v10296,
       maskMove484)]⟩,
     ⟨(blockIndex 40), (blockIndex 61), mark40, mark61, template173, [
       (EN.Certificate.SharedKeys.v09784, maskMove226), (EN.Certificate.SharedKeys.v10343,
       maskMove483)]⟩,
     ⟨(blockIndex 40), (blockIndex 62), mark40, mark62, template173, [
       (EN.Certificate.SharedKeys.v09773, maskMove227), (EN.Certificate.SharedKeys.v10329,
       maskMove484)]⟩,
     ⟨(blockIndex 40), (blockIndex 63), mark40, mark63, template173, [
       (EN.Certificate.SharedKeys.v09769, maskMove229), (EN.Certificate.SharedKeys.v10389,
       maskMove484)]⟩,
     ⟨(blockIndex 40), (blockIndex 64), mark40, mark64, template173, [
       (EN.Certificate.SharedKeys.v09780, maskMove229), (EN.Certificate.SharedKeys.v10395,
       maskMove484)]⟩,
     ⟨(blockIndex 40), (blockIndex 65), mark40, mark65, template174, [
       (EN.Certificate.SharedKeys.v09893, maskMove231), (EN.Certificate.SharedKeys.v10519,
       maskMove486)]⟩,
     ⟨(blockIndex 40), (blockIndex 66), mark40, mark66, template174, [
       (EN.Certificate.SharedKeys.v09935, maskMove231), (EN.Certificate.SharedKeys.v10568,
       maskMove486)]⟩,
     ⟨(blockIndex 40), (blockIndex 67), mark40, mark67, template174, [
       (EN.Certificate.SharedKeys.v09970, maskMove231), (EN.Certificate.SharedKeys.v10610,
       maskMove486)]⟩,
     ⟨(blockIndex 40), (blockIndex 68), mark40, mark68, template174, [
       (EN.Certificate.SharedKeys.v09844, maskMove231), (EN.Certificate.SharedKeys.v10463,
       maskMove486)]⟩,
     ⟨(blockIndex 40), (blockIndex 69), mark40, mark69, template174, [
       (EN.Certificate.SharedKeys.v09998, maskMove231), (EN.Certificate.SharedKeys.v10673,
       maskMove486)]⟩,
     ⟨(blockIndex 40), (blockIndex 70), mark40, mark70, template174, [
       (EN.Certificate.SharedKeys.v10019, maskMove231), (EN.Certificate.SharedKeys.v10694,
       maskMove486)]⟩,
     ⟨(blockIndex 40), (blockIndex 71), mark40, mark71, template175, [
       (EN.Certificate.SharedKeys.v09787, maskMove264), (EN.Certificate.SharedKeys.v10349,
       maskMove535)]⟩,
     ⟨(blockIndex 40), (blockIndex 72), mark40, mark72, template175, [
       (EN.Certificate.SharedKeys.v09755, maskMove265), (EN.Certificate.SharedKeys.v10301,
       maskMove536)]⟩,
     ⟨(blockIndex 40), (blockIndex 73), mark40, mark73, template175, [
       (EN.Certificate.SharedKeys.v09775, maskMove265), (EN.Certificate.SharedKeys.v10334,
       maskMove536)]⟩,
     ⟨(blockIndex 40), (blockIndex 74), mark40, mark74, template175, [
       (EN.Certificate.SharedKeys.v09779, maskMove266), (EN.Certificate.SharedKeys.v10394,
       maskMove535)]⟩,
     ⟨(blockIndex 40), (blockIndex 75), mark40, mark75, template175, [
       (EN.Certificate.SharedKeys.v09797, maskMove265), (EN.Certificate.SharedKeys.v10407,
       maskMove536)]⟩,
     ⟨(blockIndex 40), (blockIndex 76), mark40, mark76, template176, [
       (EN.Certificate.SharedKeys.v09941, maskMove269), (EN.Certificate.SharedKeys.v10574,
       maskMove538)]⟩,
     ⟨(blockIndex 40), (blockIndex 77), mark40, mark77, template176, [
       (EN.Certificate.SharedKeys.v09899, maskMove269), (EN.Certificate.SharedKeys.v10525,
       maskMove538)]⟩,
     ⟨(blockIndex 40), (blockIndex 78), mark40, mark78, template176, [
       (EN.Certificate.SharedKeys.v09976, maskMove269), (EN.Certificate.SharedKeys.v10616,
       maskMove538)]⟩,
     ⟨(blockIndex 40), (blockIndex 79), mark40, mark79, template176, [
       (EN.Certificate.SharedKeys.v09850, maskMove269), (EN.Certificate.SharedKeys.v10469,
       maskMove538)]⟩,
     ⟨(blockIndex 40), (blockIndex 80), mark40, mark80, template176, [
       (EN.Certificate.SharedKeys.v10004, maskMove269), (EN.Certificate.SharedKeys.v10679,
       maskMove538)]⟩,
     ⟨(blockIndex 40), (blockIndex 81), mark40, mark81, template176, [
       (EN.Certificate.SharedKeys.v10025, maskMove269), (EN.Certificate.SharedKeys.v10700,
       maskMove538)]⟩,
     ⟨(blockIndex 40), (blockIndex 82), mark40, mark82, template177, [
       (EN.Certificate.SharedKeys.v10945, maskMove288), (EN.Certificate.SharedKeys.v11219,
       maskMove557)]⟩,
     ⟨(blockIndex 40), (blockIndex 83), mark40, mark83, template177, [
       (EN.Certificate.SharedKeys.v10954, maskMove289), (EN.Certificate.SharedKeys.v11225,
       maskMove558)]⟩,
     ⟨(blockIndex 40), (blockIndex 84), mark40, mark84, template177, [
       (EN.Certificate.SharedKeys.v10970, maskMove284), (EN.Certificate.SharedKeys.v11239,
       maskMove557)]⟩,
     ⟨(blockIndex 40), (blockIndex 85), mark40, mark85, template177, [
       (EN.Certificate.SharedKeys.v10945, maskMove290), (EN.Certificate.SharedKeys.v11159,
       maskMove557)]⟩,
     ⟨(blockIndex 40), (blockIndex 86), mark40, mark86, template177, [
       (EN.Certificate.SharedKeys.v10954, maskMove291), (EN.Certificate.SharedKeys.v11165,
       maskMove558)]⟩] (by checked_rfl)

end Representatives2080

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives2112


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 87), mark40, mark87, template177, [
      (EN.Certificate.SharedKeys.v10970, maskMove286), (EN.Certificate.SharedKeys.v11192,
      maskMove557)]⟩,
     ⟨(blockIndex 40), (blockIndex 88), mark40, mark88, template178, [
       (EN.Certificate.SharedKeys.v11036, maskMove294), (EN.Certificate.SharedKeys.v11444,
       maskMove563)]⟩,
     ⟨(blockIndex 40), (blockIndex 89), mark40, mark89, template178, [
       (EN.Certificate.SharedKeys.v11042, maskMove295), (EN.Certificate.SharedKeys.v11450,
       maskMove564)]⟩,
     ⟨(blockIndex 40), (blockIndex 90), mark40, mark90, template178, [
       (EN.Certificate.SharedKeys.v11061, maskMove294), (EN.Certificate.SharedKeys.v11464,
       maskMove563)]⟩,
     ⟨(blockIndex 40), (blockIndex 91), mark40, mark91, template178, [
       (EN.Certificate.SharedKeys.v10992, maskMove294), (EN.Certificate.SharedKeys.v11297,
       maskMove563)]⟩,
     ⟨(blockIndex 40), (blockIndex 92), mark40, mark92, template178, [
       (EN.Certificate.SharedKeys.v11036, maskMove296), (EN.Certificate.SharedKeys.v11384,
       maskMove563)]⟩,
     ⟨(blockIndex 40), (blockIndex 93), mark40, mark93, template178, [
       (EN.Certificate.SharedKeys.v11042, maskMove297), (EN.Certificate.SharedKeys.v11390,
       maskMove564)]⟩,
     ⟨(blockIndex 40), (blockIndex 94), mark40, mark94, template178, [
       (EN.Certificate.SharedKeys.v11061, maskMove296), (EN.Certificate.SharedKeys.v11417,
       maskMove563)]⟩,
     ⟨(blockIndex 41), (blockIndex 41), mark41, mark41, template168, [
       (EN.Certificate.SharedKeys.v07449, maskMove152), (EN.Certificate.SharedKeys.v09169,
       maskMove425)]⟩,
     ⟨(blockIndex 41), (blockIndex 42), mark41, mark42, template169, [
       (EN.Certificate.SharedKeys.v08390, maskMove154), (EN.Certificate.SharedKeys.v09268,
       maskMove427)]⟩,
     ⟨(blockIndex 41), (blockIndex 43), mark41, mark43, template169, [
       (EN.Certificate.SharedKeys.v08375, maskMove155), (EN.Certificate.SharedKeys.v09260,
       maskMove428)]⟩,
     ⟨(blockIndex 41), (blockIndex 44), mark41, mark44, template169, [
       (EN.Certificate.SharedKeys.v08435, maskMove155), (EN.Certificate.SharedKeys.v09293,
       maskMove428)]⟩,
     ⟨(blockIndex 41), (blockIndex 45), mark41, mark45, template169, [
       (EN.Certificate.SharedKeys.v08415, maskMove155), (EN.Certificate.SharedKeys.v09212,
       maskMove428)]⟩,
     ⟨(blockIndex 41), (blockIndex 46), mark41, mark46, template169, [
       (EN.Certificate.SharedKeys.v08463, maskMove154), (EN.Certificate.SharedKeys.v09341,
       maskMove427)]⟩,
     ⟨(blockIndex 41), (blockIndex 47), mark41, mark47, template169, [
       (EN.Certificate.SharedKeys.v08449, maskMove155), (EN.Certificate.SharedKeys.v09333,
       maskMove428)]⟩,
     ⟨(blockIndex 41), (blockIndex 48), mark41, mark48, template170, [
       (EN.Certificate.SharedKeys.v01358, maskMove31)]⟩,
     ⟨(blockIndex 41), (blockIndex 49), mark41, mark49, template171, [
       (EN.Certificate.SharedKeys.v07059, maskMove202), (EN.Certificate.SharedKeys.v07613,
       maskMove462)]⟩,
     ⟨(blockIndex 41), (blockIndex 50), mark41, mark50, template170, [
       (EN.Certificate.SharedKeys.v01334, maskMove32)]⟩,
     ⟨(blockIndex 41), (blockIndex 51), mark41, mark51, template171, [
       (EN.Certificate.SharedKeys.v07051, maskMove203), (EN.Certificate.SharedKeys.v07608,
       maskMove460)]⟩,
     ⟨(blockIndex 41), (blockIndex 52), mark41, mark52, template170, [
       (EN.Certificate.SharedKeys.v01392, maskMove32)]⟩,
     ⟨(blockIndex 41), (blockIndex 53), mark41, mark53, template171, [
       (EN.Certificate.SharedKeys.v07025, maskMove203), (EN.Certificate.SharedKeys.v07582,
       maskMove460)]⟩,
     ⟨(blockIndex 41), (blockIndex 54), mark41, mark54, template171, [
       (EN.Certificate.SharedKeys.v07085, maskMove203), (EN.Certificate.SharedKeys.v07617,
       maskMove462)]⟩,
     ⟨(blockIndex 41), (blockIndex 55), mark41, mark55, template172, [
       (EN.Certificate.SharedKeys.v07265, maskMove206), (EN.Certificate.SharedKeys.v07810,
       maskMove467)]⟩,
     ⟨(blockIndex 41), (blockIndex 56), mark41, mark56, template172, [
       (EN.Certificate.SharedKeys.v07258, maskMove208), (EN.Certificate.SharedKeys.v07802,
       maskMove468)]⟩,
     ⟨(blockIndex 41), (blockIndex 57), mark41, mark57, template172, [
       (EN.Certificate.SharedKeys.v07234, maskMove208), (EN.Certificate.SharedKeys.v07769,
       maskMove468)]⟩,
     ⟨(blockIndex 41), (blockIndex 58), mark41, mark58, template172, [
       (EN.Certificate.SharedKeys.v07234, maskMove209), (EN.Certificate.SharedKeys.v07737,
       maskMove468)]⟩,
     ⟨(blockIndex 41), (blockIndex 59), mark41, mark59, template172, [
       (EN.Certificate.SharedKeys.v07287, maskMove208), (EN.Certificate.SharedKeys.v07855,
       maskMove468)]⟩,
     ⟨(blockIndex 41), (blockIndex 60), mark41, mark60, template173, [
       (EN.Certificate.SharedKeys.v09757, maskMove227), (EN.Certificate.SharedKeys.v10303,
       maskMove484)]⟩,
     ⟨(blockIndex 41), (blockIndex 61), mark41, mark61, template173, [
       (EN.Certificate.SharedKeys.v09788, maskMove226), (EN.Certificate.SharedKeys.v10350,
       maskMove483)]⟩,
     ⟨(blockIndex 41), (blockIndex 62), mark41, mark62, template173, [
       (EN.Certificate.SharedKeys.v09777, maskMove227), (EN.Certificate.SharedKeys.v10336,
       maskMove484)]⟩,
     ⟨(blockIndex 41), (blockIndex 63), mark41, mark63, template173, [
       (EN.Certificate.SharedKeys.v09780, maskMove228), (EN.Certificate.SharedKeys.v10395,
       maskMove483)]⟩,
     ⟨(blockIndex 41), (blockIndex 64), mark41, mark64, template173, [
       (EN.Certificate.SharedKeys.v09798, maskMove227), (EN.Certificate.SharedKeys.v10408,
       maskMove484)]⟩] (by checked_rfl)

end Representatives2112

namespace Representatives2144


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 65), mark41, mark65, template174, [
      (EN.Certificate.SharedKeys.v09900, maskMove231), (EN.Certificate.SharedKeys.v10526,
      maskMove486)]⟩,
     ⟨(blockIndex 41), (blockIndex 66), mark41, mark66, template174, [
       (EN.Certificate.SharedKeys.v09942, maskMove231), (EN.Certificate.SharedKeys.v10575,
       maskMove486)]⟩,
     ⟨(blockIndex 41), (blockIndex 67), mark41, mark67, template174, [
       (EN.Certificate.SharedKeys.v09977, maskMove231), (EN.Certificate.SharedKeys.v10617,
       maskMove486)]⟩,
     ⟨(blockIndex 41), (blockIndex 68), mark41, mark68, template174, [
       (EN.Certificate.SharedKeys.v09851, maskMove231), (EN.Certificate.SharedKeys.v10470,
       maskMove486)]⟩,
     ⟨(blockIndex 41), (blockIndex 69), mark41, mark69, template174, [
       (EN.Certificate.SharedKeys.v10005, maskMove231), (EN.Certificate.SharedKeys.v10680,
       maskMove486)]⟩,
     ⟨(blockIndex 41), (blockIndex 70), mark41, mark70, template174, [
       (EN.Certificate.SharedKeys.v10026, maskMove231), (EN.Certificate.SharedKeys.v10701,
       maskMove486)]⟩,
     ⟨(blockIndex 41), (blockIndex 71), mark41, mark71, template175, [
       (EN.Certificate.SharedKeys.v09783, maskMove264), (EN.Certificate.SharedKeys.v10342,
       maskMove535)]⟩,
     ⟨(blockIndex 41), (blockIndex 72), mark41, mark72, template175, [
       (EN.Certificate.SharedKeys.v09751, maskMove267), (EN.Certificate.SharedKeys.v10294,
       maskMove536)]⟩,
     ⟨(blockIndex 41), (blockIndex 73), mark41, mark73, template175, [
       (EN.Certificate.SharedKeys.v09771, maskMove265), (EN.Certificate.SharedKeys.v10327,
       maskMove536)]⟩,
     ⟨(blockIndex 41), (blockIndex 74), mark41, mark74, template175, [
       (EN.Certificate.SharedKeys.v09768, maskMove267), (EN.Certificate.SharedKeys.v10388,
       maskMove536)]⟩,
     ⟨(blockIndex 41), (blockIndex 75), mark41, mark75, template175, [
       (EN.Certificate.SharedKeys.v09778, maskMove267), (EN.Certificate.SharedKeys.v10393,
       maskMove536)]⟩,
     ⟨(blockIndex 41), (blockIndex 76), mark41, mark76, template176, [
       (EN.Certificate.SharedKeys.v09934, maskMove269), (EN.Certificate.SharedKeys.v10567,
       maskMove538)]⟩,
     ⟨(blockIndex 41), (blockIndex 77), mark41, mark77, template176, [
       (EN.Certificate.SharedKeys.v09892, maskMove269), (EN.Certificate.SharedKeys.v10518,
       maskMove538)]⟩,
     ⟨(blockIndex 41), (blockIndex 78), mark41, mark78, template176, [
       (EN.Certificate.SharedKeys.v09969, maskMove269), (EN.Certificate.SharedKeys.v10609,
       maskMove538)]⟩,
     ⟨(blockIndex 41), (blockIndex 79), mark41, mark79, template176, [
       (EN.Certificate.SharedKeys.v09843, maskMove269), (EN.Certificate.SharedKeys.v10462,
       maskMove538)]⟩,
     ⟨(blockIndex 41), (blockIndex 80), mark41, mark80, template176, [
       (EN.Certificate.SharedKeys.v09997, maskMove269), (EN.Certificate.SharedKeys.v10672,
       maskMove538)]⟩,
     ⟨(blockIndex 41), (blockIndex 81), mark41, mark81, template176, [
       (EN.Certificate.SharedKeys.v10018, maskMove269), (EN.Certificate.SharedKeys.v10693,
       maskMove538)]⟩,
     ⟨(blockIndex 41), (blockIndex 82), mark41, mark82, template177, [
       (EN.Certificate.SharedKeys.v10955, maskMove288), (EN.Certificate.SharedKeys.v11226,
       maskMove557)]⟩,
     ⟨(blockIndex 41), (blockIndex 83), mark41, mark83, template177, [
       (EN.Certificate.SharedKeys.v10944, maskMove289), (EN.Certificate.SharedKeys.v11218,
       maskMove558)]⟩,
     ⟨(blockIndex 41), (blockIndex 84), mark41, mark84, template177, [
       (EN.Certificate.SharedKeys.v10969, maskMove285), (EN.Certificate.SharedKeys.v11238,
       maskMove558)]⟩,
     ⟨(blockIndex 41), (blockIndex 85), mark41, mark85, template177, [
       (EN.Certificate.SharedKeys.v10955, maskMove290), (EN.Certificate.SharedKeys.v11166,
       maskMove557)]⟩,
     ⟨(blockIndex 41), (blockIndex 86), mark41, mark86, template177, [
       (EN.Certificate.SharedKeys.v10944, maskMove291), (EN.Certificate.SharedKeys.v11158,
       maskMove558)]⟩,
     ⟨(blockIndex 41), (blockIndex 87), mark41, mark87, template177, [
       (EN.Certificate.SharedKeys.v10969, maskMove287), (EN.Certificate.SharedKeys.v11191,
       maskMove558)]⟩,
     ⟨(blockIndex 41), (blockIndex 88), mark41, mark88, template178, [
       (EN.Certificate.SharedKeys.v11043, maskMove294), (EN.Certificate.SharedKeys.v11451,
       maskMove563)]⟩,
     ⟨(blockIndex 41), (blockIndex 89), mark41, mark89, template178, [
       (EN.Certificate.SharedKeys.v11035, maskMove295), (EN.Certificate.SharedKeys.v11443,
       maskMove564)]⟩,
     ⟨(blockIndex 41), (blockIndex 90), mark41, mark90, template178, [
       (EN.Certificate.SharedKeys.v11060, maskMove295), (EN.Certificate.SharedKeys.v11463,
       maskMove564)]⟩,
     ⟨(blockIndex 41), (blockIndex 91), mark41, mark91, template178, [
       (EN.Certificate.SharedKeys.v10991, maskMove295), (EN.Certificate.SharedKeys.v11296,
       maskMove564)]⟩,
     ⟨(blockIndex 41), (blockIndex 92), mark41, mark92, template178, [
       (EN.Certificate.SharedKeys.v11043, maskMove296), (EN.Certificate.SharedKeys.v11391,
       maskMove563)]⟩,
     ⟨(blockIndex 41), (blockIndex 93), mark41, mark93, template178, [
       (EN.Certificate.SharedKeys.v11035, maskMove297), (EN.Certificate.SharedKeys.v11383,
       maskMove564)]⟩,
     ⟨(blockIndex 41), (blockIndex 94), mark41, mark94, template178, [
       (EN.Certificate.SharedKeys.v11060, maskMove297), (EN.Certificate.SharedKeys.v11416,
       maskMove564)]⟩,
     ⟨(blockIndex 42), (blockIndex 42), mark42, mark42, template179, [
       (EN.Certificate.SharedKeys.v08482, maskMove156), (EN.Certificate.SharedKeys.v09405,
       maskMove429)]⟩,
     ⟨(blockIndex 42), (blockIndex 43), mark42, mark43, template179, [
       (EN.Certificate.SharedKeys.v08487, maskMove158), (EN.Certificate.SharedKeys.v09410,
       maskMove431)]⟩] (by checked_rfl)

end Representatives2144

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives2176


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 44), mark42, mark44, template179, [
      (EN.Certificate.SharedKeys.v08498, maskMove156), (EN.Certificate.SharedKeys.v09416,
      maskMove429)]⟩,
     ⟨(blockIndex 42), (blockIndex 45), mark42, mark45, template179, [
       (EN.Certificate.SharedKeys.v08492, maskMove161), (EN.Certificate.SharedKeys.v09372,
       maskMove430)]⟩,
     ⟨(blockIndex 42), (blockIndex 46), mark42, mark46, template179, [
       (EN.Certificate.SharedKeys.v08505, maskMove157), (EN.Certificate.SharedKeys.v09428,
       maskMove430)]⟩,
     ⟨(blockIndex 42), (blockIndex 47), mark42, mark47, template179, [
       (EN.Certificate.SharedKeys.v08512, maskMove157), (EN.Certificate.SharedKeys.v09435,
       maskMove430)]⟩,
     ⟨(blockIndex 42), (blockIndex 48), mark42, mark48, template180, [
       (EN.Certificate.SharedKeys.v01527, maskMove33)]⟩,
     ⟨(blockIndex 42), (blockIndex 49), mark42, mark49, template181, [
       (EN.Certificate.SharedKeys.v07157, maskMove204), (EN.Certificate.SharedKeys.v07680,
       maskMove463)]⟩,
     ⟨(blockIndex 42), (blockIndex 50), mark42, mark50, template180, [
       (EN.Certificate.SharedKeys.v01545, maskMove34)]⟩,
     ⟨(blockIndex 42), (blockIndex 51), mark42, mark51, template181, [
       (EN.Certificate.SharedKeys.v07163, maskMove205), (EN.Certificate.SharedKeys.v07686,
       maskMove464)]⟩,
     ⟨(blockIndex 42), (blockIndex 52), mark42, mark52, template180, [
       (EN.Certificate.SharedKeys.v01564, maskMove33)]⟩,
     ⟨(blockIndex 42), (blockIndex 53), mark42, mark53, template181, [
       (EN.Certificate.SharedKeys.v07137, maskMove204), (EN.Certificate.SharedKeys.v07656,
       maskMove463)]⟩,
     ⟨(blockIndex 42), (blockIndex 54), mark42, mark54, template181, [
       (EN.Certificate.SharedKeys.v07184, maskMove204), (EN.Certificate.SharedKeys.v07702,
       maskMove463)]⟩,
     ⟨(blockIndex 42), (blockIndex 55), mark42, mark55, template182, [
       (EN.Certificate.SharedKeys.v07358, maskMove210), (EN.Certificate.SharedKeys.v07983,
       maskMove469)]⟩,
     ⟨(blockIndex 42), (blockIndex 56), mark42, mark56, template182, [
       (EN.Certificate.SharedKeys.v07363, maskMove212), (EN.Certificate.SharedKeys.v07989,
       maskMove470)]⟩,
     ⟨(blockIndex 42), (blockIndex 57), mark42, mark57, template182, [
       (EN.Certificate.SharedKeys.v07338, maskMove210), (EN.Certificate.SharedKeys.v07957,
       maskMove469)]⟩,
     ⟨(blockIndex 42), (blockIndex 58), mark42, mark58, template182, [
       (EN.Certificate.SharedKeys.v07338, maskMove211), (EN.Certificate.SharedKeys.v07925,
       maskMove469)]⟩,
     ⟨(blockIndex 42), (blockIndex 59), mark42, mark59, template182, [
       (EN.Certificate.SharedKeys.v07381, maskMove210), (EN.Certificate.SharedKeys.v08017,
       maskMove469)]⟩,
     ⟨(blockIndex 42), (blockIndex 60), mark42, mark60, template183, [
       (EN.Certificate.SharedKeys.v09858, maskMove230), (EN.Certificate.SharedKeys.v10477,
       maskMove485)]⟩,
     ⟨(blockIndex 42), (blockIndex 61), mark42, mark61, template183, [
       (EN.Certificate.SharedKeys.v09872, maskMove230), (EN.Certificate.SharedKeys.v10491,
       maskMove485)]⟩,
     ⟨(blockIndex 42), (blockIndex 62), mark42, mark62, template183, [
       (EN.Certificate.SharedKeys.v09865, maskMove230), (EN.Certificate.SharedKeys.v10484,
       maskMove485)]⟩,
     ⟨(blockIndex 42), (blockIndex 63), mark42, mark63, template183, [
       (EN.Certificate.SharedKeys.v09893, maskMove230), (EN.Certificate.SharedKeys.v10519,
       maskMove485)]⟩,
     ⟨(blockIndex 42), (blockIndex 64), mark42, mark64, template183, [
       (EN.Certificate.SharedKeys.v09900, maskMove230), (EN.Certificate.SharedKeys.v10526,
       maskMove485)]⟩,
     ⟨(blockIndex 42), (blockIndex 65), mark42, mark65, template184, [
       (EN.Certificate.SharedKeys.v10114, maskMove233), (EN.Certificate.SharedKeys.v10796,
       maskMove488)]⟩,
     ⟨(blockIndex 42), (blockIndex 66), mark42, mark66, template184, [
       (EN.Certificate.SharedKeys.v10120, maskMove232), (EN.Certificate.SharedKeys.v10802,
       maskMove487)]⟩,
     ⟨(blockIndex 42), (blockIndex 67), mark42, mark67, template184, [
       (EN.Certificate.SharedKeys.v10120, maskMove233), (EN.Certificate.SharedKeys.v10802,
       maskMove488)]⟩,
     ⟨(blockIndex 42), (blockIndex 68), mark42, mark68, template184, [
       (EN.Certificate.SharedKeys.v10066, maskMove232), (EN.Certificate.SharedKeys.v10741,
       maskMove487)]⟩,
     ⟨(blockIndex 42), (blockIndex 69), mark42, mark69, template184, [
       (EN.Certificate.SharedKeys.v10127, maskMove232), (EN.Certificate.SharedKeys.v10814,
       maskMove487)]⟩,
     ⟨(blockIndex 42), (blockIndex 70), mark42, mark70, template184, [
       (EN.Certificate.SharedKeys.v10134, maskMove232), (EN.Certificate.SharedKeys.v10821,
       maskMove487)]⟩,
     ⟨(blockIndex 42), (blockIndex 71), mark42, mark71, template185, [
       (EN.Certificate.SharedKeys.v09947, maskMove268), (EN.Certificate.SharedKeys.v10580,
       maskMove537)]⟩,
     ⟨(blockIndex 42), (blockIndex 72), mark42, mark72, template185, [
       (EN.Certificate.SharedKeys.v09870, maskMove268), (EN.Certificate.SharedKeys.v10489,
       maskMove537)]⟩,
     ⟨(blockIndex 42), (blockIndex 73), mark42, mark73, template185, [
       (EN.Certificate.SharedKeys.v09912, maskMove268), (EN.Certificate.SharedKeys.v10538,
       maskMove537)]⟩,
     ⟨(blockIndex 42), (blockIndex 74), mark42, mark74, template185, [
       (EN.Certificate.SharedKeys.v09968, maskMove268), (EN.Certificate.SharedKeys.v10608,
       maskMove537)]⟩,
     ⟨(blockIndex 42), (blockIndex 75), mark42, mark75, template185, [
       (EN.Certificate.SharedKeys.v09975, maskMove268), (EN.Certificate.SharedKeys.v10615,
       maskMove537)]⟩] (by checked_rfl)

end Representatives2176

namespace Representatives2208


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 76), mark42, mark76, template186, [
      (EN.Certificate.SharedKeys.v10140, maskMove270), (EN.Certificate.SharedKeys.v10827,
      maskMove539)]⟩,
     ⟨(blockIndex 42), (blockIndex 77), mark42, mark77, template186, [
       (EN.Certificate.SharedKeys.v10119, maskMove270), (EN.Certificate.SharedKeys.v10801,
       maskMove539)]⟩,
     ⟨(blockIndex 42), (blockIndex 78), mark42, mark78, template186, [
       (EN.Certificate.SharedKeys.v10146, maskMove271), (EN.Certificate.SharedKeys.v10833,
       maskMove540)]⟩,
     ⟨(blockIndex 42), (blockIndex 79), mark42, mark79, template186, [
       (EN.Certificate.SharedKeys.v10072, maskMove270), (EN.Certificate.SharedKeys.v10747,
       maskMove539)]⟩,
     ⟨(blockIndex 42), (blockIndex 80), mark42, mark80, template186, [
       (EN.Certificate.SharedKeys.v10152, maskMove270), (EN.Certificate.SharedKeys.v10846,
       maskMove539)]⟩,
     ⟨(blockIndex 42), (blockIndex 81), mark42, mark81, template186, [
       (EN.Certificate.SharedKeys.v10159, maskMove270), (EN.Certificate.SharedKeys.v10853,
       maskMove539)]⟩,
     ⟨(blockIndex 42), (blockIndex 82), mark42, mark82, template187, [
       (EN.Certificate.SharedKeys.v11118, maskMove292), (EN.Certificate.SharedKeys.v11528,
       maskMove559)]⟩,
     ⟨(blockIndex 42), (blockIndex 83), mark42, mark83, template187, [
       (EN.Certificate.SharedKeys.v11124, maskMove293), (EN.Certificate.SharedKeys.v11534,
       maskMove560)]⟩,
     ⟨(blockIndex 42), (blockIndex 84), mark42, mark84, template187, [
       (EN.Certificate.SharedKeys.v11131, maskMove292), (EN.Certificate.SharedKeys.v11541,
       maskMove559)]⟩,
     ⟨(blockIndex 42), (blockIndex 85), mark42, mark85, template187, [
       (EN.Certificate.SharedKeys.v11138, maskMove292), (EN.Certificate.SharedKeys.v11548,
       maskMove559)]⟩,
     ⟨(blockIndex 42), (blockIndex 86), mark42, mark86, template187, [
       (EN.Certificate.SharedKeys.v11145, maskMove292), (EN.Certificate.SharedKeys.v11553,
       maskMove562)]⟩,
     ⟨(blockIndex 42), (blockIndex 87), mark42, mark87, template187, [
       (EN.Certificate.SharedKeys.v11152, maskMove292), (EN.Certificate.SharedKeys.v11559,
       maskMove559)]⟩,
     ⟨(blockIndex 42), (blockIndex 88), mark42, mark88, template188, [
       (EN.Certificate.SharedKeys.v11343, maskMove298), (EN.Certificate.SharedKeys.v11683,
       maskMove565)]⟩,
     ⟨(blockIndex 42), (blockIndex 89), mark42, mark89, template188, [
       (EN.Certificate.SharedKeys.v11349, maskMove299), (EN.Certificate.SharedKeys.v11689,
       maskMove566)]⟩,
     ⟨(blockIndex 42), (blockIndex 90), mark42, mark90, template188, [
       (EN.Certificate.SharedKeys.v11356, maskMove298), (EN.Certificate.SharedKeys.v11696,
       maskMove565)]⟩,
     ⟨(blockIndex 42), (blockIndex 91), mark42, mark91, template188, [
       (EN.Certificate.SharedKeys.v11271, maskMove298), (EN.Certificate.SharedKeys.v11620,
       maskMove565)]⟩,
     ⟨(blockIndex 42), (blockIndex 92), mark42, mark92, template188, [
       (EN.Certificate.SharedKeys.v11363, maskMove298), (EN.Certificate.SharedKeys.v11703,
       maskMove565)]⟩,
     ⟨(blockIndex 42), (blockIndex 93), mark42, mark93, template188, [
       (EN.Certificate.SharedKeys.v11370, maskMove298), (EN.Certificate.SharedKeys.v11708,
       maskMove568)]⟩,
     ⟨(blockIndex 42), (blockIndex 94), mark42, mark94, template188, [
       (EN.Certificate.SharedKeys.v11377, maskMove298), (EN.Certificate.SharedKeys.v11714,
       maskMove565)]⟩,
     ⟨(blockIndex 43), (blockIndex 43), mark43, mark43, template179, [
       (EN.Certificate.SharedKeys.v08481, maskMove158), (EN.Certificate.SharedKeys.v09404,
       maskMove431)]⟩,
     ⟨(blockIndex 43), (blockIndex 44), mark43, mark44, template179, [
       (EN.Certificate.SharedKeys.v08497, maskMove158), (EN.Certificate.SharedKeys.v09415,
       maskMove431)]⟩,
     ⟨(blockIndex 43), (blockIndex 45), mark43, mark45, template179, [
       (EN.Certificate.SharedKeys.v08491, maskMove163), (EN.Certificate.SharedKeys.v09371,
       maskMove432)]⟩,
     ⟨(blockIndex 43), (blockIndex 46), mark43, mark46, template179, [
       (EN.Certificate.SharedKeys.v08511, maskMove159), (EN.Certificate.SharedKeys.v09434,
       maskMove432)]⟩,
     ⟨(blockIndex 43), (blockIndex 47), mark43, mark47, template179, [
       (EN.Certificate.SharedKeys.v08504, maskMove159), (EN.Certificate.SharedKeys.v09427,
       maskMove432)]⟩,
     ⟨(blockIndex 43), (blockIndex 48), mark43, mark48, template180, [
       (EN.Certificate.SharedKeys.v01545, maskMove34)]⟩,
     ⟨(blockIndex 43), (blockIndex 49), mark43, mark49, template181, [
       (EN.Certificate.SharedKeys.v07163, maskMove205), (EN.Certificate.SharedKeys.v07686,
       maskMove464)]⟩,
     ⟨(blockIndex 43), (blockIndex 50), mark43, mark50, template180, [
       (EN.Certificate.SharedKeys.v01524, maskMove34)]⟩,
     ⟨(blockIndex 43), (blockIndex 51), mark43, mark51, template181, [
       (EN.Certificate.SharedKeys.v07156, maskMove205), (EN.Certificate.SharedKeys.v07679,
       maskMove464)]⟩,
     ⟨(blockIndex 43), (blockIndex 52), mark43, mark52, template180, [
       (EN.Certificate.SharedKeys.v01561, maskMove34)]⟩,
     ⟨(blockIndex 43), (blockIndex 53), mark43, mark53, template181, [
       (EN.Certificate.SharedKeys.v07136, maskMove205), (EN.Certificate.SharedKeys.v07655,
       maskMove464)]⟩,
     ⟨(blockIndex 43), (blockIndex 54), mark43, mark54, template181, [
       (EN.Certificate.SharedKeys.v07183, maskMove205), (EN.Certificate.SharedKeys.v07701,
       maskMove464)]⟩,
     ⟨(blockIndex 43), (blockIndex 55), mark43, mark55, template182, [
       (EN.Certificate.SharedKeys.v07363, maskMove212), (EN.Certificate.SharedKeys.v07989,
       maskMove470)]⟩] (by checked_rfl)

end Representatives2208

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives2240


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 56), mark43, mark56, template182, [
      (EN.Certificate.SharedKeys.v07357, maskMove212), (EN.Certificate.SharedKeys.v07982,
      maskMove470)]⟩,
     ⟨(blockIndex 43), (blockIndex 57), mark43, mark57, template182, [
       (EN.Certificate.SharedKeys.v07337, maskMove212), (EN.Certificate.SharedKeys.v07956,
       maskMove470)]⟩,
     ⟨(blockIndex 43), (blockIndex 58), mark43, mark58, template182, [
       (EN.Certificate.SharedKeys.v07337, maskMove213), (EN.Certificate.SharedKeys.v07924,
       maskMove470)]⟩,
     ⟨(blockIndex 43), (blockIndex 59), mark43, mark59, template182, [
       (EN.Certificate.SharedKeys.v07380, maskMove212), (EN.Certificate.SharedKeys.v08016,
       maskMove470)]⟩,
     ⟨(blockIndex 43), (blockIndex 60), mark43, mark60, template183, [
       (EN.Certificate.SharedKeys.v09872, maskMove230), (EN.Certificate.SharedKeys.v10491,
       maskMove485)]⟩,
     ⟨(blockIndex 43), (blockIndex 61), mark43, mark61, template183, [
       (EN.Certificate.SharedKeys.v09949, maskMove230), (EN.Certificate.SharedKeys.v10582,
       maskMove485)]⟩,
     ⟨(blockIndex 43), (blockIndex 62), mark43, mark62, template183, [
       (EN.Certificate.SharedKeys.v09914, maskMove230), (EN.Certificate.SharedKeys.v10540,
       maskMove485)]⟩,
     ⟨(blockIndex 43), (blockIndex 63), mark43, mark63, template183, [
       (EN.Certificate.SharedKeys.v09970, maskMove230), (EN.Certificate.SharedKeys.v10610,
       maskMove485)]⟩,
     ⟨(blockIndex 43), (blockIndex 64), mark43, mark64, template183, [
       (EN.Certificate.SharedKeys.v09977, maskMove230), (EN.Certificate.SharedKeys.v10617,
       maskMove485)]⟩,
     ⟨(blockIndex 43), (blockIndex 65), mark43, mark65, template184, [
       (EN.Certificate.SharedKeys.v10120, maskMove232), (EN.Certificate.SharedKeys.v10802,
       maskMove487)]⟩,
     ⟨(blockIndex 43), (blockIndex 66), mark43, mark66, template184, [
       (EN.Certificate.SharedKeys.v10141, maskMove232), (EN.Certificate.SharedKeys.v10828,
       maskMove487)]⟩,
     ⟨(blockIndex 43), (blockIndex 67), mark43, mark67, template184, [
       (EN.Certificate.SharedKeys.v10147, maskMove233), (EN.Certificate.SharedKeys.v10834,
       maskMove488)]⟩,
     ⟨(blockIndex 43), (blockIndex 68), mark43, mark68, template184, [
       (EN.Certificate.SharedKeys.v10073, maskMove232), (EN.Certificate.SharedKeys.v10748,
       maskMove487)]⟩,
     ⟨(blockIndex 43), (blockIndex 69), mark43, mark69, template184, [
       (EN.Certificate.SharedKeys.v10153, maskMove232), (EN.Certificate.SharedKeys.v10847,
       maskMove487)]⟩,
     ⟨(blockIndex 43), (blockIndex 70), mark43, mark70, template184, [
       (EN.Certificate.SharedKeys.v10160, maskMove232), (EN.Certificate.SharedKeys.v10854,
       maskMove487)]⟩,
     ⟨(blockIndex 43), (blockIndex 71), mark43, mark71, template185, [
       (EN.Certificate.SharedKeys.v09870, maskMove268), (EN.Certificate.SharedKeys.v10489,
       maskMove537)]⟩,
     ⟨(blockIndex 43), (blockIndex 72), mark43, mark72, template185, [
       (EN.Certificate.SharedKeys.v09856, maskMove268), (EN.Certificate.SharedKeys.v10475,
       maskMove537)]⟩,
     ⟨(blockIndex 43), (blockIndex 73), mark43, mark73, template185, [
       (EN.Certificate.SharedKeys.v09863, maskMove268), (EN.Certificate.SharedKeys.v10482,
       maskMove537)]⟩,
     ⟨(blockIndex 43), (blockIndex 74), mark43, mark74, template185, [
       (EN.Certificate.SharedKeys.v09891, maskMove268), (EN.Certificate.SharedKeys.v10517,
       maskMove537)]⟩,
     ⟨(blockIndex 43), (blockIndex 75), mark43, mark75, template185, [
       (EN.Certificate.SharedKeys.v09898, maskMove268), (EN.Certificate.SharedKeys.v10524,
       maskMove537)]⟩,
     ⟨(blockIndex 43), (blockIndex 76), mark43, mark76, template186, [
       (EN.Certificate.SharedKeys.v10119, maskMove270), (EN.Certificate.SharedKeys.v10801,
       maskMove539)]⟩,
     ⟨(blockIndex 43), (blockIndex 77), mark43, mark77, template186, [
       (EN.Certificate.SharedKeys.v10113, maskMove271), (EN.Certificate.SharedKeys.v10795,
       maskMove540)]⟩,
     ⟨(blockIndex 43), (blockIndex 78), mark43, mark78, template186, [
       (EN.Certificate.SharedKeys.v10118, maskMove271), (EN.Certificate.SharedKeys.v10800,
       maskMove540)]⟩,
     ⟨(blockIndex 43), (blockIndex 79), mark43, mark79, template186, [
       (EN.Certificate.SharedKeys.v10065, maskMove270), (EN.Certificate.SharedKeys.v10740,
       maskMove539)]⟩,
     ⟨(blockIndex 43), (blockIndex 80), mark43, mark80, template186, [
       (EN.Certificate.SharedKeys.v10126, maskMove270), (EN.Certificate.SharedKeys.v10813,
       maskMove539)]⟩,
     ⟨(blockIndex 43), (blockIndex 81), mark43, mark81, template186, [
       (EN.Certificate.SharedKeys.v10133, maskMove270), (EN.Certificate.SharedKeys.v10820,
       maskMove539)]⟩,
     ⟨(blockIndex 43), (blockIndex 82), mark43, mark82, template187, [
       (EN.Certificate.SharedKeys.v11124, maskMove293), (EN.Certificate.SharedKeys.v11534,
       maskMove560)]⟩,
     ⟨(blockIndex 43), (blockIndex 83), mark43, mark83, template187, [
       (EN.Certificate.SharedKeys.v11117, maskMove293), (EN.Certificate.SharedKeys.v11527,
       maskMove560)]⟩,
     ⟨(blockIndex 43), (blockIndex 84), mark43, mark84, template187, [
       (EN.Certificate.SharedKeys.v11130, maskMove293), (EN.Certificate.SharedKeys.v11540,
       maskMove560)]⟩,
     ⟨(blockIndex 43), (blockIndex 85), mark43, mark85, template187, [
       (EN.Certificate.SharedKeys.v11144, maskMove293), (EN.Certificate.SharedKeys.v11553,
       maskMove560)]⟩,
     ⟨(blockIndex 43), (blockIndex 86), mark43, mark86, template187, [
       (EN.Certificate.SharedKeys.v11137, maskMove293), (EN.Certificate.SharedKeys.v11547,
       maskMove560)]⟩,
     ⟨(blockIndex 43), (blockIndex 87), mark43, mark87, template187, [
       (EN.Certificate.SharedKeys.v11151, maskMove293), (EN.Certificate.SharedKeys.v11558,
       maskMove560)]⟩] (by checked_rfl)

end Representatives2240

namespace Representatives2272


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 88), mark43, mark88, template188, [
      (EN.Certificate.SharedKeys.v11349, maskMove299), (EN.Certificate.SharedKeys.v11689,
      maskMove566)]⟩,
     ⟨(blockIndex 43), (blockIndex 89), mark43, mark89, template188, [
       (EN.Certificate.SharedKeys.v11342, maskMove299), (EN.Certificate.SharedKeys.v11682,
       maskMove566)]⟩,
     ⟨(blockIndex 43), (blockIndex 90), mark43, mark90, template188, [
       (EN.Certificate.SharedKeys.v11355, maskMove299), (EN.Certificate.SharedKeys.v11695,
       maskMove566)]⟩,
     ⟨(blockIndex 43), (blockIndex 91), mark43, mark91, template188, [
       (EN.Certificate.SharedKeys.v11270, maskMove299), (EN.Certificate.SharedKeys.v11619,
       maskMove566)]⟩,
     ⟨(blockIndex 43), (blockIndex 92), mark43, mark92, template188, [
       (EN.Certificate.SharedKeys.v11369, maskMove299), (EN.Certificate.SharedKeys.v11708,
       maskMove566)]⟩,
     ⟨(blockIndex 43), (blockIndex 93), mark43, mark93, template188, [
       (EN.Certificate.SharedKeys.v11362, maskMove299), (EN.Certificate.SharedKeys.v11702,
       maskMove566)]⟩,
     ⟨(blockIndex 43), (blockIndex 94), mark43, mark94, template188, [
       (EN.Certificate.SharedKeys.v11376, maskMove299), (EN.Certificate.SharedKeys.v11713,
       maskMove566)]⟩,
     ⟨(blockIndex 44), (blockIndex 44), mark44, mark44, template179, [
       (EN.Certificate.SharedKeys.v08516, maskMove163), (EN.Certificate.SharedKeys.v09441,
       maskMove431)]⟩,
     ⟨(blockIndex 44), (blockIndex 45), mark44, mark45, template179, [
       (EN.Certificate.SharedKeys.v08496, maskMove163), (EN.Certificate.SharedKeys.v09378,
       maskMove432)]⟩,
     ⟨(blockIndex 44), (blockIndex 46), mark44, mark46, template179, [
       (EN.Certificate.SharedKeys.v08521, maskMove161), (EN.Certificate.SharedKeys.v09452,
       maskMove430)]⟩,
     ⟨(blockIndex 44), (blockIndex 47), mark44, mark47, template179, [
       (EN.Certificate.SharedKeys.v08520, maskMove163), (EN.Certificate.SharedKeys.v09451,
       maskMove432)]⟩,
     ⟨(blockIndex 44), (blockIndex 48), mark44, mark48, template180, [
       (EN.Certificate.SharedKeys.v01564, maskMove33)]⟩,
     ⟨(blockIndex 44), (blockIndex 49), mark44, mark49, template181, [
       (EN.Certificate.SharedKeys.v07137, maskMove204), (EN.Certificate.SharedKeys.v07656,
       maskMove463)]⟩,
     ⟨(blockIndex 44), (blockIndex 50), mark44, mark50, template180, [
       (EN.Certificate.SharedKeys.v01561, maskMove34)]⟩,
     ⟨(blockIndex 44), (blockIndex 51), mark44, mark51, template181, [
       (EN.Certificate.SharedKeys.v07136, maskMove205), (EN.Certificate.SharedKeys.v07655,
       maskMove464)]⟩,
     ⟨(blockIndex 44), (blockIndex 52), mark44, mark52, template180, [
       (EN.Certificate.SharedKeys.v01624, maskMove34)]⟩,
     ⟨(blockIndex 44), (blockIndex 53), mark44, mark53, template181, [
       (EN.Certificate.SharedKeys.v07130, maskMove205), (EN.Certificate.SharedKeys.v07649,
       maskMove464)]⟩,
     ⟨(blockIndex 44), (blockIndex 54), mark44, mark54, template181, [
       (EN.Certificate.SharedKeys.v07150, maskMove205), (EN.Certificate.SharedKeys.v07673,
       maskMove464)]⟩,
     ⟨(blockIndex 44), (blockIndex 55), mark44, mark55, template182, [
       (EN.Certificate.SharedKeys.v07338, maskMove210), (EN.Certificate.SharedKeys.v07957,
       maskMove469)]⟩,
     ⟨(blockIndex 44), (blockIndex 56), mark44, mark56, template182, [
       (EN.Certificate.SharedKeys.v07337, maskMove212), (EN.Certificate.SharedKeys.v07956,
       maskMove470)]⟩,
     ⟨(blockIndex 44), (blockIndex 57), mark44, mark57, template182, [
       (EN.Certificate.SharedKeys.v07326, maskMove212), (EN.Certificate.SharedKeys.v07950,
       maskMove470)]⟩,
     ⟨(blockIndex 44), (blockIndex 58), mark44, mark58, template182, [
       (EN.Certificate.SharedKeys.v07332, maskMove212), (EN.Certificate.SharedKeys.v07918,
       maskMove470)]⟩,
     ⟨(blockIndex 44), (blockIndex 59), mark44, mark59, template182, [
       (EN.Certificate.SharedKeys.v07351, maskMove212), (EN.Certificate.SharedKeys.v07976,
       maskMove470)]⟩,
     ⟨(blockIndex 44), (blockIndex 60), mark44, mark60, template183, [
       (EN.Certificate.SharedKeys.v09865, maskMove230), (EN.Certificate.SharedKeys.v10484,
       maskMove485)]⟩,
     ⟨(blockIndex 44), (blockIndex 61), mark44, mark61, template183, [
       (EN.Certificate.SharedKeys.v09914, maskMove230), (EN.Certificate.SharedKeys.v10540,
       maskMove485)]⟩,
     ⟨(blockIndex 44), (blockIndex 62), mark44, mark62, template183, [
       (EN.Certificate.SharedKeys.v09907, maskMove230), (EN.Certificate.SharedKeys.v10533,
       maskMove485)]⟩,
     ⟨(blockIndex 44), (blockIndex 63), mark44, mark63, template183, [
       (EN.Certificate.SharedKeys.v09935, maskMove230), (EN.Certificate.SharedKeys.v10568,
       maskMove485)]⟩,
     ⟨(blockIndex 44), (blockIndex 64), mark44, mark64, template183, [
       (EN.Certificate.SharedKeys.v09942, maskMove230), (EN.Certificate.SharedKeys.v10575,
       maskMove485)]⟩,
     ⟨(blockIndex 44), (blockIndex 65), mark44, mark65, template184, [
       (EN.Certificate.SharedKeys.v10120, maskMove233), (EN.Certificate.SharedKeys.v10802,
       maskMove488)]⟩,
     ⟨(blockIndex 44), (blockIndex 66), mark44, mark66, template184, [
       (EN.Certificate.SharedKeys.v10147, maskMove233), (EN.Certificate.SharedKeys.v10834,
       maskMove488)]⟩,
     ⟨(blockIndex 44), (blockIndex 67), mark44, mark67, template184, [
       (EN.Certificate.SharedKeys.v10141, maskMove233), (EN.Certificate.SharedKeys.v10828,
       maskMove488)]⟩,
     ⟨(blockIndex 44), (blockIndex 68), mark44, mark68, template184, [
       (EN.Certificate.SharedKeys.v10080, maskMove232), (EN.Certificate.SharedKeys.v10755,
       maskMove487)]⟩] (by checked_rfl)

end Representatives2272

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives2304


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 69), mark44, mark69, template184, [
      (EN.Certificate.SharedKeys.v10167, maskMove233), (EN.Certificate.SharedKeys.v10861,
      maskMove488)]⟩,
     ⟨(blockIndex 44), (blockIndex 70), mark44, mark70, template184, [
       (EN.Certificate.SharedKeys.v10174, maskMove233), (EN.Certificate.SharedKeys.v10868,
       maskMove488)]⟩,
     ⟨(blockIndex 44), (blockIndex 71), mark44, mark71, template185, [
       (EN.Certificate.SharedKeys.v09912, maskMove268), (EN.Certificate.SharedKeys.v10538,
       maskMove537)]⟩,
     ⟨(blockIndex 44), (blockIndex 72), mark44, mark72, template185, [
       (EN.Certificate.SharedKeys.v09863, maskMove268), (EN.Certificate.SharedKeys.v10482,
       maskMove537)]⟩,
     ⟨(blockIndex 44), (blockIndex 73), mark44, mark73, template185, [
       (EN.Certificate.SharedKeys.v09905, maskMove268), (EN.Certificate.SharedKeys.v10531,
       maskMove537)]⟩,
     ⟨(blockIndex 44), (blockIndex 74), mark44, mark74, template185, [
       (EN.Certificate.SharedKeys.v09933, maskMove268), (EN.Certificate.SharedKeys.v10566,
       maskMove537)]⟩,
     ⟨(blockIndex 44), (blockIndex 75), mark44, mark75, template185, [
       (EN.Certificate.SharedKeys.v09940, maskMove268), (EN.Certificate.SharedKeys.v10573,
       maskMove537)]⟩,
     ⟨(blockIndex 44), (blockIndex 76), mark44, mark76, template186, [
       (EN.Certificate.SharedKeys.v10146, maskMove271), (EN.Certificate.SharedKeys.v10833,
       maskMove540)]⟩,
     ⟨(blockIndex 44), (blockIndex 77), mark44, mark77, template186, [
       (EN.Certificate.SharedKeys.v10118, maskMove271), (EN.Certificate.SharedKeys.v10800,
       maskMove540)]⟩,
     ⟨(blockIndex 44), (blockIndex 78), mark44, mark78, template186, [
       (EN.Certificate.SharedKeys.v10139, maskMove271), (EN.Certificate.SharedKeys.v10826,
       maskMove540)]⟩,
     ⟨(blockIndex 44), (blockIndex 79), mark44, mark79, template186, [
       (EN.Certificate.SharedKeys.v10079, maskMove270), (EN.Certificate.SharedKeys.v10754,
       maskMove539)]⟩,
     ⟨(blockIndex 44), (blockIndex 80), mark44, mark80, template186, [
       (EN.Certificate.SharedKeys.v10165, maskMove271), (EN.Certificate.SharedKeys.v10859,
       maskMove540)]⟩,
     ⟨(blockIndex 44), (blockIndex 81), mark44, mark81, template186, [
       (EN.Certificate.SharedKeys.v10172, maskMove271), (EN.Certificate.SharedKeys.v10866,
       maskMove540)]⟩,
     ⟨(blockIndex 44), (blockIndex 82), mark44, mark82, template187, [
       (EN.Certificate.SharedKeys.v11131, maskMove292), (EN.Certificate.SharedKeys.v11541,
       maskMove559)]⟩,
     ⟨(blockIndex 44), (blockIndex 83), mark44, mark83, template187, [
       (EN.Certificate.SharedKeys.v11130, maskMove293), (EN.Certificate.SharedKeys.v11540,
       maskMove560)]⟩,
     ⟨(blockIndex 44), (blockIndex 84), mark44, mark84, template187, [
       (EN.Certificate.SharedKeys.v11172, maskMove293), (EN.Certificate.SharedKeys.v11579,
       maskMove560)]⟩,
     ⟨(blockIndex 44), (blockIndex 85), mark44, mark85, template187, [
       (EN.Certificate.SharedKeys.v11179, maskMove292), (EN.Certificate.SharedKeys.v11559,
       maskMove561)]⟩,
     ⟨(blockIndex 44), (blockIndex 86), mark44, mark86, template187, [
       (EN.Certificate.SharedKeys.v11178, maskMove293), (EN.Certificate.SharedKeys.v11558,
       maskMove562)]⟩,
     ⟨(blockIndex 44), (blockIndex 87), mark44, mark87, template187, [
       (EN.Certificate.SharedKeys.v11185, maskMove293), (EN.Certificate.SharedKeys.v11585,
       maskMove560)]⟩,
     ⟨(blockIndex 44), (blockIndex 88), mark44, mark88, template188, [
       (EN.Certificate.SharedKeys.v11356, maskMove298), (EN.Certificate.SharedKeys.v11696,
       maskMove565)]⟩,
     ⟨(blockIndex 44), (blockIndex 89), mark44, mark89, template188, [
       (EN.Certificate.SharedKeys.v11355, maskMove299), (EN.Certificate.SharedKeys.v11695,
       maskMove566)]⟩,
     ⟨(blockIndex 44), (blockIndex 90), mark44, mark90, template188, [
       (EN.Certificate.SharedKeys.v11397, maskMove299), (EN.Certificate.SharedKeys.v11734,
       maskMove566)]⟩,
     ⟨(blockIndex 44), (blockIndex 91), mark44, mark91, template188, [
       (EN.Certificate.SharedKeys.v11277, maskMove299), (EN.Certificate.SharedKeys.v11626,
       maskMove566)]⟩,
     ⟨(blockIndex 44), (blockIndex 92), mark44, mark92, template188, [
       (EN.Certificate.SharedKeys.v11404, maskMove298), (EN.Certificate.SharedKeys.v11714,
       maskMove567)]⟩,
     ⟨(blockIndex 44), (blockIndex 93), mark44, mark93, template188, [
       (EN.Certificate.SharedKeys.v11403, maskMove299), (EN.Certificate.SharedKeys.v11713,
       maskMove568)]⟩,
     ⟨(blockIndex 44), (blockIndex 94), mark44, mark94, template188, [
       (EN.Certificate.SharedKeys.v11410, maskMove299), (EN.Certificate.SharedKeys.v11740,
       maskMove566)]⟩,
     ⟨(blockIndex 45), (blockIndex 45), mark45, mark45, template179, [
       (EN.Certificate.SharedKeys.v08486, maskMove163), (EN.Certificate.SharedKeys.v09366,
       maskMove431)]⟩,
     ⟨(blockIndex 45), (blockIndex 46), mark45, mark46, template179, [
       (EN.Certificate.SharedKeys.v08510, maskMove160), (EN.Certificate.SharedKeys.v09398,
       maskMove429)]⟩,
     ⟨(blockIndex 45), (blockIndex 47), mark45, mark47, template179, [
       (EN.Certificate.SharedKeys.v08509, maskMove162), (EN.Certificate.SharedKeys.v09397,
       maskMove431)]⟩,
     ⟨(blockIndex 45), (blockIndex 48), mark45, mark48, template180, [
       (EN.Certificate.SharedKeys.v01469, maskMove33)]⟩,
     ⟨(blockIndex 45), (blockIndex 49), mark45, mark49, template181, [
       (EN.Certificate.SharedKeys.v07111, maskMove204), (EN.Certificate.SharedKeys.v07639,
       maskMove463)]⟩,
     ⟨(blockIndex 45), (blockIndex 50), mark45, mark50, template180, [
       (EN.Certificate.SharedKeys.v01466, maskMove34)]⟩] (by checked_rfl)

end Representatives2304

namespace Representatives2336


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 45), (blockIndex 51), mark45, mark51, template181, [
      (EN.Certificate.SharedKeys.v07110, maskMove205), (EN.Certificate.SharedKeys.v07638,
      maskMove464)]⟩,
     ⟨(blockIndex 45), (blockIndex 52), mark45, mark52, template180, [
       (EN.Certificate.SharedKeys.v01487, maskMove34)]⟩,
     ⟨(blockIndex 45), (blockIndex 53), mark45, mark53, template181, [
       (EN.Certificate.SharedKeys.v07104, maskMove205), (EN.Certificate.SharedKeys.v07632,
       maskMove464)]⟩,
     ⟨(blockIndex 45), (blockIndex 54), mark45, mark54, template181, [
       (EN.Certificate.SharedKeys.v07124, maskMove205), (EN.Certificate.SharedKeys.v07645,
       maskMove464)]⟩,
     ⟨(blockIndex 45), (blockIndex 55), mark45, mark55, template182, [
       (EN.Certificate.SharedKeys.v07310, maskMove210), (EN.Certificate.SharedKeys.v07887,
       maskMove469)]⟩,
     ⟨(blockIndex 45), (blockIndex 56), mark45, mark56, template182, [
       (EN.Certificate.SharedKeys.v07309, maskMove212), (EN.Certificate.SharedKeys.v07886,
       maskMove470)]⟩,
     ⟨(blockIndex 45), (blockIndex 57), mark45, mark57, template182, [
       (EN.Certificate.SharedKeys.v07303, maskMove212), (EN.Certificate.SharedKeys.v07880,
       maskMove470)]⟩,
     ⟨(blockIndex 45), (blockIndex 58), mark45, mark58, template182, [
       (EN.Certificate.SharedKeys.v07303, maskMove213), (EN.Certificate.SharedKeys.v07874,
       maskMove470)]⟩,
     ⟨(blockIndex 45), (blockIndex 59), mark45, mark59, template182, [
       (EN.Certificate.SharedKeys.v07321, maskMove212), (EN.Certificate.SharedKeys.v07906,
       maskMove470)]⟩,
     ⟨(blockIndex 45), (blockIndex 60), mark45, mark60, template183, [
       (EN.Certificate.SharedKeys.v09809, maskMove230), (EN.Certificate.SharedKeys.v10421,
       maskMove485)]⟩,
     ⟨(blockIndex 45), (blockIndex 61), mark45, mark61, template183, [
       (EN.Certificate.SharedKeys.v09823, maskMove230), (EN.Certificate.SharedKeys.v10435,
       maskMove485)]⟩,
     ⟨(blockIndex 45), (blockIndex 62), mark45, mark62, template183, [
       (EN.Certificate.SharedKeys.v09816, maskMove230), (EN.Certificate.SharedKeys.v10428,
       maskMove485)]⟩,
     ⟨(blockIndex 45), (blockIndex 63), mark45, mark63, template183, [
       (EN.Certificate.SharedKeys.v09844, maskMove230), (EN.Certificate.SharedKeys.v10463,
       maskMove485)]⟩,
     ⟨(blockIndex 45), (blockIndex 64), mark45, mark64, template183, [
       (EN.Certificate.SharedKeys.v09851, maskMove230), (EN.Certificate.SharedKeys.v10470,
       maskMove485)]⟩,
     ⟨(blockIndex 45), (blockIndex 65), mark45, mark65, template184, [
       (EN.Certificate.SharedKeys.v10066, maskMove233), (EN.Certificate.SharedKeys.v10741,
       maskMove488)]⟩,
     ⟨(blockIndex 45), (blockIndex 66), mark45, mark66, template184, [
       (EN.Certificate.SharedKeys.v10080, maskMove233), (EN.Certificate.SharedKeys.v10755,
       maskMove488)]⟩,
     ⟨(blockIndex 45), (blockIndex 67), mark45, mark67, template184, [
       (EN.Certificate.SharedKeys.v10073, maskMove233), (EN.Certificate.SharedKeys.v10748,
       maskMove488)]⟩,
     ⟨(blockIndex 45), (blockIndex 68), mark45, mark68, template184, [
       (EN.Certificate.SharedKeys.v10060, maskMove233), (EN.Certificate.SharedKeys.v10735,
       maskMove488)]⟩,
     ⟨(blockIndex 45), (blockIndex 69), mark45, mark69, template184, [
       (EN.Certificate.SharedKeys.v10101, maskMove233), (EN.Certificate.SharedKeys.v10783,
       maskMove488)]⟩,
     ⟨(blockIndex 45), (blockIndex 70), mark45, mark70, template184, [
       (EN.Certificate.SharedKeys.v10108, maskMove233), (EN.Certificate.SharedKeys.v10790,
       maskMove488)]⟩,
     ⟨(blockIndex 45), (blockIndex 71), mark45, mark71, template185, [
       (EN.Certificate.SharedKeys.v09821, maskMove268), (EN.Certificate.SharedKeys.v10433,
       maskMove537)]⟩,
     ⟨(blockIndex 45), (blockIndex 72), mark45, mark72, template185, [
       (EN.Certificate.SharedKeys.v09807, maskMove268), (EN.Certificate.SharedKeys.v10419,
       maskMove537)]⟩,
     ⟨(blockIndex 45), (blockIndex 73), mark45, mark73, template185, [
       (EN.Certificate.SharedKeys.v09814, maskMove268), (EN.Certificate.SharedKeys.v10426,
       maskMove537)]⟩,
     ⟨(blockIndex 45), (blockIndex 74), mark45, mark74, template185, [
       (EN.Certificate.SharedKeys.v09842, maskMove268), (EN.Certificate.SharedKeys.v10461,
       maskMove537)]⟩,
     ⟨(blockIndex 45), (blockIndex 75), mark45, mark75, template185, [
       (EN.Certificate.SharedKeys.v09849, maskMove268), (EN.Certificate.SharedKeys.v10468,
       maskMove537)]⟩,
     ⟨(blockIndex 45), (blockIndex 76), mark45, mark76, template186, [
       (EN.Certificate.SharedKeys.v10078, maskMove271), (EN.Certificate.SharedKeys.v10753,
       maskMove540)]⟩,
     ⟨(blockIndex 45), (blockIndex 77), mark45, mark77, template186, [
       (EN.Certificate.SharedKeys.v10064, maskMove271), (EN.Certificate.SharedKeys.v10739,
       maskMove540)]⟩,
     ⟨(blockIndex 45), (blockIndex 78), mark45, mark78, template186, [
       (EN.Certificate.SharedKeys.v10071, maskMove271), (EN.Certificate.SharedKeys.v10746,
       maskMove540)]⟩,
     ⟨(blockIndex 45), (blockIndex 79), mark45, mark79, template186, [
       (EN.Certificate.SharedKeys.v10059, maskMove271), (EN.Certificate.SharedKeys.v10734,
       maskMove540)]⟩,
     ⟨(blockIndex 45), (blockIndex 80), mark45, mark80, template186, [
       (EN.Certificate.SharedKeys.v10099, maskMove271), (EN.Certificate.SharedKeys.v10781,
       maskMove540)]⟩,
     ⟨(blockIndex 45), (blockIndex 81), mark45, mark81, template186, [
       (EN.Certificate.SharedKeys.v10106, maskMove271), (EN.Certificate.SharedKeys.v10788,
       maskMove540)]⟩,
     ⟨(blockIndex 45), (blockIndex 82), mark45, mark82, template187, [
       (EN.Certificate.SharedKeys.v11085, maskMove292), (EN.Certificate.SharedKeys.v11490,
       maskMove559)]⟩] (by checked_rfl)

end Representatives2336

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives2368


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 45), (blockIndex 83), mark45, mark83, template187, [
      (EN.Certificate.SharedKeys.v11084, maskMove293), (EN.Certificate.SharedKeys.v11489,
      maskMove560)]⟩,
     ⟨(blockIndex 45), (blockIndex 84), mark45, mark84, template187, [
       (EN.Certificate.SharedKeys.v11091, maskMove293), (EN.Certificate.SharedKeys.v11496,
       maskMove560)]⟩,
     ⟨(blockIndex 45), (blockIndex 85), mark45, mark85, template187, [
       (EN.Certificate.SharedKeys.v11098, maskMove292), (EN.Certificate.SharedKeys.v11508,
       maskMove559)]⟩,
     ⟨(blockIndex 45), (blockIndex 86), mark45, mark86, template187, [
       (EN.Certificate.SharedKeys.v11097, maskMove293), (EN.Certificate.SharedKeys.v11507,
       maskMove560)]⟩,
     ⟨(blockIndex 45), (blockIndex 87), mark45, mark87, template187, [
       (EN.Certificate.SharedKeys.v11104, maskMove293), (EN.Certificate.SharedKeys.v11514,
       maskMove560)]⟩,
     ⟨(blockIndex 45), (blockIndex 88), mark45, mark88, template188, [
       (EN.Certificate.SharedKeys.v11310, maskMove298), (EN.Certificate.SharedKeys.v11645,
       maskMove565)]⟩,
     ⟨(blockIndex 45), (blockIndex 89), mark45, mark89, template188, [
       (EN.Certificate.SharedKeys.v11309, maskMove299), (EN.Certificate.SharedKeys.v11644,
       maskMove566)]⟩,
     ⟨(blockIndex 45), (blockIndex 90), mark45, mark90, template188, [
       (EN.Certificate.SharedKeys.v11316, maskMove299), (EN.Certificate.SharedKeys.v11651,
       maskMove566)]⟩,
     ⟨(blockIndex 45), (blockIndex 91), mark45, mark91, template188, [
       (EN.Certificate.SharedKeys.v11264, maskMove299), (EN.Certificate.SharedKeys.v11613,
       maskMove566)]⟩,
     ⟨(blockIndex 45), (blockIndex 92), mark45, mark92, template188, [
       (EN.Certificate.SharedKeys.v11323, maskMove298), (EN.Certificate.SharedKeys.v11663,
       maskMove565)]⟩,
     ⟨(blockIndex 45), (blockIndex 93), mark45, mark93, template188, [
       (EN.Certificate.SharedKeys.v11322, maskMove299), (EN.Certificate.SharedKeys.v11662,
       maskMove566)]⟩,
     ⟨(blockIndex 45), (blockIndex 94), mark45, mark94, template188, [
       (EN.Certificate.SharedKeys.v11329, maskMove299), (EN.Certificate.SharedKeys.v11669,
       maskMove566)]⟩,
     ⟨(blockIndex 46), (blockIndex 46), mark46, mark46, template179, [
       (EN.Certificate.SharedKeys.v08532, maskMove156), (EN.Certificate.SharedKeys.v09484,
       maskMove429)]⟩,
     ⟨(blockIndex 46), (blockIndex 47), mark46, mark47, template179, [
       (EN.Certificate.SharedKeys.v08536, maskMove163), (EN.Certificate.SharedKeys.v09489,
       maskMove432)]⟩,
     ⟨(blockIndex 46), (blockIndex 48), mark46, mark48, template180, [
       (EN.Certificate.SharedKeys.v01585, maskMove33)]⟩,
     ⟨(blockIndex 46), (blockIndex 49), mark46, mark49, template181, [
       (EN.Certificate.SharedKeys.v07170, maskMove204), (EN.Certificate.SharedKeys.v07693,
       maskMove463)]⟩,
     ⟨(blockIndex 46), (blockIndex 50), mark46, mark50, template180, [
       (EN.Certificate.SharedKeys.v01603, maskMove34)]⟩,
     ⟨(blockIndex 46), (blockIndex 51), mark46, mark51, template181, [
       (EN.Certificate.SharedKeys.v07176, maskMove205), (EN.Certificate.SharedKeys.v07697,
       maskMove464)]⟩,
     ⟨(blockIndex 46), (blockIndex 52), mark46, mark52, template180, [
       (EN.Certificate.SharedKeys.v01643, maskMove33)]⟩,
     ⟨(blockIndex 46), (blockIndex 53), mark46, mark53, template181, [
       (EN.Certificate.SharedKeys.v07144, maskMove204), (EN.Certificate.SharedKeys.v07667,
       maskMove463)]⟩,
     ⟨(blockIndex 46), (blockIndex 54), mark46, mark54, template181, [
       (EN.Certificate.SharedKeys.v07204, maskMove204), (EN.Certificate.SharedKeys.v07702,
       maskMove465)]⟩,
     ⟨(blockIndex 46), (blockIndex 55), mark46, mark55, template182, [
       (EN.Certificate.SharedKeys.v07369, maskMove210), (EN.Certificate.SharedKeys.v08003,
       maskMove469)]⟩,
     ⟨(blockIndex 46), (blockIndex 56), mark46, mark56, template182, [
       (EN.Certificate.SharedKeys.v07374, maskMove212), (EN.Certificate.SharedKeys.v08009,
       maskMove470)]⟩,
     ⟨(blockIndex 46), (blockIndex 57), mark46, mark57, template182, [
       (EN.Certificate.SharedKeys.v07345, maskMove210), (EN.Certificate.SharedKeys.v07970,
       maskMove469)]⟩,
     ⟨(blockIndex 46), (blockIndex 58), mark46, mark58, template182, [
       (EN.Certificate.SharedKeys.v07345, maskMove211), (EN.Certificate.SharedKeys.v07938,
       maskMove469)]⟩,
     ⟨(blockIndex 46), (blockIndex 59), mark46, mark59, template182, [
       (EN.Certificate.SharedKeys.v07398, maskMove210), (EN.Certificate.SharedKeys.v08056,
       maskMove469)]⟩,
     ⟨(blockIndex 46), (blockIndex 60), mark46, mark60, template183, [
       (EN.Certificate.SharedKeys.v09879, maskMove230), (EN.Certificate.SharedKeys.v10505,
       maskMove485)]⟩,
     ⟨(blockIndex 46), (blockIndex 61), mark46, mark61, template183, [
       (EN.Certificate.SharedKeys.v09956, maskMove230), (EN.Certificate.SharedKeys.v10596,
       maskMove485)]⟩,
     ⟨(blockIndex 46), (blockIndex 62), mark46, mark62, template183, [
       (EN.Certificate.SharedKeys.v09921, maskMove230), (EN.Certificate.SharedKeys.v10554,
       maskMove485)]⟩,
     ⟨(blockIndex 46), (blockIndex 63), mark46, mark63, template183, [
       (EN.Certificate.SharedKeys.v09998, maskMove230), (EN.Certificate.SharedKeys.v10673,
       maskMove485)]⟩,
     ⟨(blockIndex 46), (blockIndex 64), mark46, mark64, template183, [
       (EN.Certificate.SharedKeys.v10005, maskMove230), (EN.Certificate.SharedKeys.v10680,
       maskMove485)]⟩,
     ⟨(blockIndex 46), (blockIndex 65), mark46, mark65, template184, [
       (EN.Certificate.SharedKeys.v10127, maskMove233), (EN.Certificate.SharedKeys.v10814,
       maskMove488)]⟩] (by checked_rfl)

end Representatives2368

namespace Representatives2400


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 46), (blockIndex 66), mark46, mark66, template184, [
      (EN.Certificate.SharedKeys.v10167, maskMove232), (EN.Certificate.SharedKeys.v10861,
      maskMove487)]⟩,
     ⟨(blockIndex 46), (blockIndex 67), mark46, mark67, template184, [
       (EN.Certificate.SharedKeys.v10153, maskMove233), (EN.Certificate.SharedKeys.v10847,
       maskMove488)]⟩,
     ⟨(blockIndex 46), (blockIndex 68), mark46, mark68, template184, [
       (EN.Certificate.SharedKeys.v10101, maskMove232), (EN.Certificate.SharedKeys.v10783,
       maskMove487)]⟩,
     ⟨(blockIndex 46), (blockIndex 69), mark46, mark69, template184, [
       (EN.Certificate.SharedKeys.v10194, maskMove233), (EN.Certificate.SharedKeys.v10907,
       maskMove488)]⟩,
     ⟨(blockIndex 46), (blockIndex 70), mark46, mark70, template184, [
       (EN.Certificate.SharedKeys.v10200, maskMove233), (EN.Certificate.SharedKeys.v10913,
       maskMove488)]⟩,
     ⟨(blockIndex 46), (blockIndex 71), mark46, mark71, template185, [
       (EN.Certificate.SharedKeys.v09961, maskMove268), (EN.Certificate.SharedKeys.v10601,
       maskMove537)]⟩,
     ⟨(blockIndex 46), (blockIndex 72), mark46, mark72, template185, [
       (EN.Certificate.SharedKeys.v09884, maskMove268), (EN.Certificate.SharedKeys.v10510,
       maskMove537)]⟩,
     ⟨(blockIndex 46), (blockIndex 73), mark46, mark73, template185, [
       (EN.Certificate.SharedKeys.v09926, maskMove268), (EN.Certificate.SharedKeys.v10559,
       maskMove537)]⟩,
     ⟨(blockIndex 46), (blockIndex 74), mark46, mark74, template185, [
       (EN.Certificate.SharedKeys.v10017, maskMove268), (EN.Certificate.SharedKeys.v10692,
       maskMove537)]⟩,
     ⟨(blockIndex 46), (blockIndex 75), mark46, mark75, template185, [
       (EN.Certificate.SharedKeys.v10024, maskMove268), (EN.Certificate.SharedKeys.v10699,
       maskMove537)]⟩,
     ⟨(blockIndex 46), (blockIndex 76), mark46, mark76, template186, [
       (EN.Certificate.SharedKeys.v10173, maskMove270), (EN.Certificate.SharedKeys.v10867,
       maskMove539)]⟩,
     ⟨(blockIndex 46), (blockIndex 77), mark46, mark77, template186, [
       (EN.Certificate.SharedKeys.v10132, maskMove271), (EN.Certificate.SharedKeys.v10819,
       maskMove540)]⟩,
     ⟨(blockIndex 46), (blockIndex 78), mark46, mark78, template186, [
       (EN.Certificate.SharedKeys.v10158, maskMove271), (EN.Certificate.SharedKeys.v10852,
       maskMove540)]⟩,
     ⟨(blockIndex 46), (blockIndex 79), mark46, mark79, template186, [
       (EN.Certificate.SharedKeys.v10107, maskMove270), (EN.Certificate.SharedKeys.v10789,
       maskMove539)]⟩,
     ⟨(blockIndex 46), (blockIndex 80), mark46, mark80, template186, [
       (EN.Certificate.SharedKeys.v10199, maskMove270), (EN.Certificate.SharedKeys.v10912,
       maskMove539)]⟩,
     ⟨(blockIndex 46), (blockIndex 81), mark46, mark81, template186, [
       (EN.Certificate.SharedKeys.v10212, maskMove271), (EN.Certificate.SharedKeys.v10925,
       maskMove540)]⟩,
     ⟨(blockIndex 46), (blockIndex 82), mark46, mark82, template187, [
       (EN.Certificate.SharedKeys.v11159, maskMove292), (EN.Certificate.SharedKeys.v11566,
       maskMove559)]⟩,
     ⟨(blockIndex 46), (blockIndex 83), mark46, mark83, template187, [
       (EN.Certificate.SharedKeys.v11165, maskMove293), (EN.Certificate.SharedKeys.v11572,
       maskMove560)]⟩,
     ⟨(blockIndex 46), (blockIndex 84), mark46, mark84, template187, [
       (EN.Certificate.SharedKeys.v11192, maskMove292), (EN.Certificate.SharedKeys.v11591,
       maskMove559)]⟩,
     ⟨(blockIndex 46), (blockIndex 85), mark46, mark85, template187, [
       (EN.Certificate.SharedKeys.v11219, maskMove292), (EN.Certificate.SharedKeys.v11566,
       maskMove561)]⟩,
     ⟨(blockIndex 46), (blockIndex 86), mark46, mark86, template187, [
       (EN.Certificate.SharedKeys.v11225, maskMove293), (EN.Certificate.SharedKeys.v11572,
       maskMove562)]⟩,
     ⟨(blockIndex 46), (blockIndex 87), mark46, mark87, template187, [
       (EN.Certificate.SharedKeys.v11239, maskMove292), (EN.Certificate.SharedKeys.v11591,
       maskMove561)]⟩,
     ⟨(blockIndex 46), (blockIndex 88), mark46, mark88, template188, [
       (EN.Certificate.SharedKeys.v11384, maskMove298), (EN.Certificate.SharedKeys.v11721,
       maskMove565)]⟩,
     ⟨(blockIndex 46), (blockIndex 89), mark46, mark89, template188, [
       (EN.Certificate.SharedKeys.v11390, maskMove299), (EN.Certificate.SharedKeys.v11727,
       maskMove566)]⟩,
     ⟨(blockIndex 46), (blockIndex 90), mark46, mark90, template188, [
       (EN.Certificate.SharedKeys.v11417, maskMove298), (EN.Certificate.SharedKeys.v11746,
       maskMove565)]⟩,
     ⟨(blockIndex 46), (blockIndex 91), mark46, mark91, template188, [
       (EN.Certificate.SharedKeys.v11297, maskMove298), (EN.Certificate.SharedKeys.v11633,
       maskMove565)]⟩,
     ⟨(blockIndex 46), (blockIndex 92), mark46, mark92, template188, [
       (EN.Certificate.SharedKeys.v11444, maskMove298), (EN.Certificate.SharedKeys.v11721,
       maskMove567)]⟩,
     ⟨(blockIndex 46), (blockIndex 93), mark46, mark93, template188, [
       (EN.Certificate.SharedKeys.v11450, maskMove299), (EN.Certificate.SharedKeys.v11727,
       maskMove568)]⟩,
     ⟨(blockIndex 46), (blockIndex 94), mark46, mark94, template188, [
       (EN.Certificate.SharedKeys.v11464, maskMove298), (EN.Certificate.SharedKeys.v11746,
       maskMove567)]⟩,
     ⟨(blockIndex 47), (blockIndex 47), mark47, mark47, template179, [
       (EN.Certificate.SharedKeys.v08531, maskMove158), (EN.Certificate.SharedKeys.v09483,
       maskMove431)]⟩,
     ⟨(blockIndex 47), (blockIndex 48), mark47, mark48, template180, [
       (EN.Certificate.SharedKeys.v01606, maskMove33)]⟩,
     ⟨(blockIndex 47), (blockIndex 49), mark47, mark49, template181, [
       (EN.Certificate.SharedKeys.v07177, maskMove204), (EN.Certificate.SharedKeys.v07697,
       maskMove466)]⟩] (by checked_rfl)

end Representatives2400

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives2432


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 47), (blockIndex 50), mark47, mark50, template180, [
      (EN.Certificate.SharedKeys.v01582, maskMove34)]⟩,
     ⟨(blockIndex 47), (blockIndex 51), mark47, mark51, template181, [
       (EN.Certificate.SharedKeys.v07169, maskMove205), (EN.Certificate.SharedKeys.v07692,
       maskMove464)]⟩,
     ⟨(blockIndex 47), (blockIndex 52), mark47, mark52, template180, [
       (EN.Certificate.SharedKeys.v01640, maskMove34)]⟩,
     ⟨(blockIndex 47), (blockIndex 53), mark47, mark53, template181, [
       (EN.Certificate.SharedKeys.v07143, maskMove205), (EN.Certificate.SharedKeys.v07666,
       maskMove464)]⟩,
     ⟨(blockIndex 47), (blockIndex 54), mark47, mark54, template181, [
       (EN.Certificate.SharedKeys.v07203, maskMove205), (EN.Certificate.SharedKeys.v07701,
       maskMove466)]⟩,
     ⟨(blockIndex 47), (blockIndex 55), mark47, mark55, template182, [
       (EN.Certificate.SharedKeys.v07375, maskMove210), (EN.Certificate.SharedKeys.v08010,
       maskMove469)]⟩,
     ⟨(blockIndex 47), (blockIndex 56), mark47, mark56, template182, [
       (EN.Certificate.SharedKeys.v07368, maskMove212), (EN.Certificate.SharedKeys.v08002,
       maskMove470)]⟩,
     ⟨(blockIndex 47), (blockIndex 57), mark47, mark57, template182, [
       (EN.Certificate.SharedKeys.v07344, maskMove212), (EN.Certificate.SharedKeys.v07969,
       maskMove470)]⟩,
     ⟨(blockIndex 47), (blockIndex 58), mark47, mark58, template182, [
       (EN.Certificate.SharedKeys.v07344, maskMove213), (EN.Certificate.SharedKeys.v07937,
       maskMove470)]⟩,
     ⟨(blockIndex 47), (blockIndex 59), mark47, mark59, template182, [
       (EN.Certificate.SharedKeys.v07397, maskMove212), (EN.Certificate.SharedKeys.v08055,
       maskMove470)]⟩,
     ⟨(blockIndex 47), (blockIndex 60), mark47, mark60, template183, [
       (EN.Certificate.SharedKeys.v09886, maskMove230), (EN.Certificate.SharedKeys.v10512,
       maskMove485)]⟩,
     ⟨(blockIndex 47), (blockIndex 61), mark47, mark61, template183, [
       (EN.Certificate.SharedKeys.v09963, maskMove230), (EN.Certificate.SharedKeys.v10603,
       maskMove485)]⟩,
     ⟨(blockIndex 47), (blockIndex 62), mark47, mark62, template183, [
       (EN.Certificate.SharedKeys.v09928, maskMove230), (EN.Certificate.SharedKeys.v10561,
       maskMove485)]⟩,
     ⟨(blockIndex 47), (blockIndex 63), mark47, mark63, template183, [
       (EN.Certificate.SharedKeys.v10019, maskMove230), (EN.Certificate.SharedKeys.v10694,
       maskMove485)]⟩,
     ⟨(blockIndex 47), (blockIndex 64), mark47, mark64, template183, [
       (EN.Certificate.SharedKeys.v10026, maskMove230), (EN.Certificate.SharedKeys.v10701,
       maskMove485)]⟩,
     ⟨(blockIndex 47), (blockIndex 65), mark47, mark65, template184, [
       (EN.Certificate.SharedKeys.v10134, maskMove233), (EN.Certificate.SharedKeys.v10821,
       maskMove488)]⟩,
     ⟨(blockIndex 47), (blockIndex 66), mark47, mark66, template184, [
       (EN.Certificate.SharedKeys.v10174, maskMove232), (EN.Certificate.SharedKeys.v10868,
       maskMove487)]⟩,
     ⟨(blockIndex 47), (blockIndex 67), mark47, mark67, template184, [
       (EN.Certificate.SharedKeys.v10160, maskMove233), (EN.Certificate.SharedKeys.v10854,
       maskMove488)]⟩,
     ⟨(blockIndex 47), (blockIndex 68), mark47, mark68, template184, [
       (EN.Certificate.SharedKeys.v10108, maskMove232), (EN.Certificate.SharedKeys.v10790,
       maskMove487)]⟩,
     ⟨(blockIndex 47), (blockIndex 69), mark47, mark69, template184, [
       (EN.Certificate.SharedKeys.v10200, maskMove232), (EN.Certificate.SharedKeys.v10913,
       maskMove487)]⟩,
     ⟨(blockIndex 47), (blockIndex 70), mark47, mark70, template184, [
       (EN.Certificate.SharedKeys.v10213, maskMove233), (EN.Certificate.SharedKeys.v10926,
       maskMove488)]⟩,
     ⟨(blockIndex 47), (blockIndex 71), mark47, mark71, template185, [
       (EN.Certificate.SharedKeys.v09954, maskMove268), (EN.Certificate.SharedKeys.v10594,
       maskMove537)]⟩,
     ⟨(blockIndex 47), (blockIndex 72), mark47, mark72, template185, [
       (EN.Certificate.SharedKeys.v09877, maskMove268), (EN.Certificate.SharedKeys.v10503,
       maskMove537)]⟩,
     ⟨(blockIndex 47), (blockIndex 73), mark47, mark73, template185, [
       (EN.Certificate.SharedKeys.v09919, maskMove268), (EN.Certificate.SharedKeys.v10552,
       maskMove537)]⟩,
     ⟨(blockIndex 47), (blockIndex 74), mark47, mark74, template185, [
       (EN.Certificate.SharedKeys.v09996, maskMove268), (EN.Certificate.SharedKeys.v10671,
       maskMove537)]⟩,
     ⟨(blockIndex 47), (blockIndex 75), mark47, mark75, template185, [
       (EN.Certificate.SharedKeys.v10003, maskMove268), (EN.Certificate.SharedKeys.v10678,
       maskMove537)]⟩,
     ⟨(blockIndex 47), (blockIndex 76), mark47, mark76, template186, [
       (EN.Certificate.SharedKeys.v10166, maskMove270), (EN.Certificate.SharedKeys.v10860,
       maskMove539)]⟩,
     ⟨(blockIndex 47), (blockIndex 77), mark47, mark77, template186, [
       (EN.Certificate.SharedKeys.v10125, maskMove271), (EN.Certificate.SharedKeys.v10812,
       maskMove540)]⟩,
     ⟨(blockIndex 47), (blockIndex 78), mark47, mark78, template186, [
       (EN.Certificate.SharedKeys.v10151, maskMove271), (EN.Certificate.SharedKeys.v10845,
       maskMove540)]⟩,
     ⟨(blockIndex 47), (blockIndex 79), mark47, mark79, template186, [
       (EN.Certificate.SharedKeys.v10100, maskMove270), (EN.Certificate.SharedKeys.v10782,
       maskMove539)]⟩,
     ⟨(blockIndex 47), (blockIndex 80), mark47, mark80, template186, [
       (EN.Certificate.SharedKeys.v10193, maskMove271), (EN.Certificate.SharedKeys.v10906,
       maskMove540)]⟩,
     ⟨(blockIndex 47), (blockIndex 81), mark47, mark81, template186, [
       (EN.Certificate.SharedKeys.v10198, maskMove271), (EN.Certificate.SharedKeys.v10911,
       maskMove540)]⟩] (by checked_rfl)

end Representatives2432

namespace Representatives2464


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0006

/-- The checked orbit representative for this block's root and flags. -/
abbrev Rep := VerifiedFlagAction.Representative block root flagsPresent

/-- Retrieve the two checked marked-edge entries for the named flag positions. -/
abbrev mkMark (i j : ℕ) :=
  checkedMarkRepresentative block root rootTree flagsPresent (blockIndex i) (blockIndex j)

/-- Retrieve the two stored active adjacency masks for the named flag positions. -/
abbrev mkMask (i j : ℕ) :=
  treeMaskRepresentative block root rootTree flagsPresent (blockIndex i) (blockIndex j)

/-- The checked representative for flag-pair orbit 2464. -/
noncomputable def representative2464 : Rep :=
  mkMark 47 82 mark47 mark82 template187 [(EN.Certificate.SharedKeys.v11166, maskMove292),
    (EN.Certificate.SharedKeys.v11573, maskMove559)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2465. -/
noncomputable def representative2465 : Rep :=
  mkMark 47 83 mark47 mark83 template187 [(EN.Certificate.SharedKeys.v11158, maskMove293),
    (EN.Certificate.SharedKeys.v11565, maskMove560)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2466. -/
noncomputable def representative2466 : Rep :=
  mkMark 47 84 mark47 mark84 template187 [(EN.Certificate.SharedKeys.v11191, maskMove293),
    (EN.Certificate.SharedKeys.v11590, maskMove560)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2467. -/
noncomputable def representative2467 : Rep :=
  mkMark 47 85 mark47 mark85 template187 [(EN.Certificate.SharedKeys.v11226, maskMove292),
    (EN.Certificate.SharedKeys.v11573, maskMove561)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2468. -/
noncomputable def representative2468 : Rep :=
  mkMark 47 86 mark47 mark86 template187 [(EN.Certificate.SharedKeys.v11218, maskMove293),
    (EN.Certificate.SharedKeys.v11565, maskMove562)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2469. -/
noncomputable def representative2469 : Rep :=
  mkMark 47 87 mark47 mark87 template187 [(EN.Certificate.SharedKeys.v11238, maskMove293),
    (EN.Certificate.SharedKeys.v11590, maskMove562)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2470. -/
noncomputable def representative2470 : Rep :=
  mkMark 47 88 mark47 mark88 template188 [(EN.Certificate.SharedKeys.v11391, maskMove298),
    (EN.Certificate.SharedKeys.v11728, maskMove565)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2471. -/
noncomputable def representative2471 : Rep :=
  mkMark 47 89 mark47 mark89 template188 [(EN.Certificate.SharedKeys.v11383, maskMove299),
    (EN.Certificate.SharedKeys.v11720, maskMove566)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2472. -/
noncomputable def representative2472 : Rep :=
  mkMark 47 90 mark47 mark90 template188 [(EN.Certificate.SharedKeys.v11416, maskMove299),
    (EN.Certificate.SharedKeys.v11745, maskMove566)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2473. -/
noncomputable def representative2473 : Rep :=
  mkMark 47 91 mark47 mark91 template188 [(EN.Certificate.SharedKeys.v11296, maskMove299),
    (EN.Certificate.SharedKeys.v11632, maskMove566)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2474. -/
noncomputable def representative2474 : Rep :=
  mkMark 47 92 mark47 mark92 template188 [(EN.Certificate.SharedKeys.v11451, maskMove298),
    (EN.Certificate.SharedKeys.v11728, maskMove567)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2475. -/
noncomputable def representative2475 : Rep :=
  mkMark 47 93 mark47 mark93 template188 [(EN.Certificate.SharedKeys.v11443, maskMove299),
    (EN.Certificate.SharedKeys.v11720, maskMove568)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2476. -/
noncomputable def representative2476 : Rep :=
  mkMark 47 94 mark47 mark94 template188 [(EN.Certificate.SharedKeys.v11463, maskMove299),
    (EN.Certificate.SharedKeys.v11745, maskMove568)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2477. -/
noncomputable def representative2477 : Rep :=
  mkMask 50 52 [(EN.Certificate.SharedKeys.v00145, maskMove4)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2478. -/
noncomputable def representative2478 : Rep :=
  mkMask 50 53 [(EN.Certificate.SharedKeys.v00776, maskMove36)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2479. -/
noncomputable def representative2479 : Rep :=
  mkMask 51 52 [(EN.Certificate.SharedKeys.v00776, maskMove36)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2480. -/
noncomputable def representative2480 : Rep :=
  mkMask 51 53 [(EN.Certificate.SharedKeys.v03877, maskMove300),
    (EN.Certificate.SharedKeys.v04498, maskMove569)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2481. -/
noncomputable def representative2481 : Rep :=
  mkMask 56 57 [(EN.Certificate.SharedKeys.v04139, maskMove301),
    (EN.Certificate.SharedKeys.v04653, maskMove570)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2482. -/
noncomputable def representative2482 : Rep :=
  mkMask 61 62 [(EN.Certificate.SharedKeys.v07436, maskMove302),
    (EN.Certificate.SharedKeys.v09101, maskMove571)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2483. -/
noncomputable def representative2483 : Rep :=
  mkMask 66 67 [(EN.Certificate.SharedKeys.v08497, maskMove303),
    (EN.Certificate.SharedKeys.v09415, maskMove572)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2484. -/
noncomputable def representative2484 : Rep :=
  mkMark 71 71 mark71 mark71 template189 [(EN.Certificate.SharedKeys.v07471, maskMove304),
    (EN.Certificate.SharedKeys.v09126, maskMove573)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2485. -/
noncomputable def representative2485 : Rep :=
  mkMark 71 72 mark71 mark72 template189 [(EN.Certificate.SharedKeys.v07434, maskMove304),
    (EN.Certificate.SharedKeys.v09100, maskMove573)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2486. -/
noncomputable def representative2486 : Rep :=
  mkMark 71 74 mark71 mark74 template189 [(EN.Certificate.SharedKeys.v07465, maskMove305),
    (EN.Certificate.SharedKeys.v09136, maskMove574)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2487. -/
noncomputable def representative2487 : Rep :=
  mkMark 71 76 mark71 mark76 template190 [(EN.Certificate.SharedKeys.v08419, maskMove306),
    (EN.Certificate.SharedKeys.v09273, maskMove575)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2488. -/
noncomputable def representative2488 : Rep :=
  mkMark 71 77 mark71 mark77 template190 [(EN.Certificate.SharedKeys.v08358, maskMove306),
    (EN.Certificate.SharedKeys.v09231, maskMove575)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2489. -/
noncomputable def representative2489 : Rep :=
  mkMark 71 79 mark71 mark79 template190 [(EN.Certificate.SharedKeys.v08399, maskMove306),
    (EN.Certificate.SharedKeys.v09192, maskMove575)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2490. -/
noncomputable def representative2490 : Rep :=
  mkMark 71 80 mark71 mark80 template190 [(EN.Certificate.SharedKeys.v08425, maskMove306),
    (EN.Certificate.SharedKeys.v09285, maskMove575)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2491. -/
noncomputable def representative2491 : Rep :=
  mkMark 71 82 mark71 mark82 template191 [(EN.Certificate.SharedKeys.v10957, maskMove312),
    (EN.Certificate.SharedKeys.v11231, maskMove579)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2492. -/
noncomputable def representative2492 : Rep :=
  mkMark 71 83 mark71 mark83 template191 [(EN.Certificate.SharedKeys.v10940, maskMove312),
    (EN.Certificate.SharedKeys.v11210, maskMove579)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2493. -/
noncomputable def representative2493 : Rep :=
  mkMark 71 85 mark71 mark85 template191 [(EN.Certificate.SharedKeys.v10963, maskMove312),
    (EN.Certificate.SharedKeys.v11184, maskMove579)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2494. -/
noncomputable def representative2494 : Rep :=
  mkMark 71 86 mark71 mark86 template191 [(EN.Certificate.SharedKeys.v10950, maskMove313),
    (EN.Certificate.SharedKeys.v11150, maskMove579)] (by decide +kernel)

/-- The checked representative for flag-pair orbit 2495. -/
noncomputable def representative2495 : Rep :=
  mkMark 71 88 mark71 mark88 template192 [(EN.Certificate.SharedKeys.v11048, maskMove320),
    (EN.Certificate.SharedKeys.v11456, maskMove585)] (by decide +kernel)

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  #[representative2464, representative2465, representative2466, representative2467,
    representative2468, representative2469, representative2470, representative2471,
    representative2472, representative2473, representative2474, representative2475,
    representative2476, representative2477, representative2478, representative2479,
    representative2480, representative2481, representative2482, representative2483,
    representative2484, representative2485, representative2486, representative2487,
    representative2488, representative2489, representative2490, representative2491,
    representative2492, representative2493, representative2494, representative2495]

end Representatives2464

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives2496


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 89), mark71, mark89, template192, [
      (EN.Certificate.SharedKeys.v11009, maskMove320), (EN.Certificate.SharedKeys.v11435,
      maskMove585)]⟩,
     ⟨(blockIndex 71), (blockIndex 91), mark71, mark91, template192, [
       (EN.Certificate.SharedKeys.v10984, maskMove320), (EN.Certificate.SharedKeys.v11289,
       maskMove585)]⟩,
     ⟨(blockIndex 71), (blockIndex 92), mark71, mark92, template192, [
       (EN.Certificate.SharedKeys.v11054, maskMove320), (EN.Certificate.SharedKeys.v11409,
       maskMove585)]⟩,
     ⟨(blockIndex 71), (blockIndex 93), mark71, mark93, template192, [
       (EN.Certificate.SharedKeys.v11027, maskMove322), (EN.Certificate.SharedKeys.v11375,
       maskMove585)]⟩,
     ⟨(blockIndex 72), (blockIndex 72), mark72, mark72, template189, [
       (EN.Certificate.SharedKeys.v07409, maskMove304), (EN.Certificate.SharedKeys.v09089,
       maskMove573)]⟩,
     ⟨(blockIndex 72), (blockIndex 73), mark72, mark73, template189, [
       (EN.Certificate.SharedKeys.v07422, maskMove304), (EN.Certificate.SharedKeys.v09095,
       maskMove573)]⟩,
     ⟨(blockIndex 72), (blockIndex 74), mark72, mark74, template189, [
       (EN.Certificate.SharedKeys.v07416, maskMove305), (EN.Certificate.SharedKeys.v09112,
       maskMove574)]⟩,
     ⟨(blockIndex 72), (blockIndex 75), mark72, mark75, template189, [
       (EN.Certificate.SharedKeys.v07428, maskMove305), (EN.Certificate.SharedKeys.v09119,
       maskMove574)]⟩,
     ⟨(blockIndex 72), (blockIndex 76), mark72, mark76, template190, [
       (EN.Certificate.SharedKeys.v08358, maskMove306), (EN.Certificate.SharedKeys.v09231,
       maskMove575)]⟩,
     ⟨(blockIndex 72), (blockIndex 77), mark72, mark77, template190, [
       (EN.Certificate.SharedKeys.v08338, maskMove306), (EN.Certificate.SharedKeys.v09218,
       maskMove575)]⟩,
     ⟨(blockIndex 72), (blockIndex 78), mark72, mark78, template190, [
       (EN.Certificate.SharedKeys.v08345, maskMove306), (EN.Certificate.SharedKeys.v09225,
       maskMove575)]⟩,
     ⟨(blockIndex 72), (blockIndex 79), mark72, mark79, template190, [
       (EN.Certificate.SharedKeys.v08351, maskMove306), (EN.Certificate.SharedKeys.v09185,
       maskMove575)]⟩,
     ⟨(blockIndex 72), (blockIndex 80), mark72, mark80, template190, [
       (EN.Certificate.SharedKeys.v08365, maskMove306), (EN.Certificate.SharedKeys.v09245,
       maskMove575)]⟩,
     ⟨(blockIndex 72), (blockIndex 81), mark72, mark81, template190, [
       (EN.Certificate.SharedKeys.v08379, maskMove306), (EN.Certificate.SharedKeys.v09252,
       maskMove575)]⟩,
     ⟨(blockIndex 72), (blockIndex 82), mark72, mark82, template191, [
       (EN.Certificate.SharedKeys.v10940, maskMove312), (EN.Certificate.SharedKeys.v11210,
       maskMove579)]⟩,
     ⟨(blockIndex 72), (blockIndex 83), mark72, mark83, template191, [
       (EN.Certificate.SharedKeys.v10930, maskMove312), (EN.Certificate.SharedKeys.v11197,
       maskMove579)]⟩,
     ⟨(blockIndex 72), (blockIndex 84), mark72, mark84, template191, [
       (EN.Certificate.SharedKeys.v10934, maskMove312), (EN.Certificate.SharedKeys.v11204,
       maskMove579)]⟩,
     ⟨(blockIndex 72), (blockIndex 85), mark72, mark85, template191, [
       (EN.Certificate.SharedKeys.v10950, maskMove312), (EN.Certificate.SharedKeys.v11177,
       maskMove579)]⟩,
     ⟨(blockIndex 72), (blockIndex 86), mark72, mark86, template191, [
       (EN.Certificate.SharedKeys.v10936, maskMove314), (EN.Certificate.SharedKeys.v11136,
       maskMove579)]⟩,
     ⟨(blockIndex 72), (blockIndex 87), mark72, mark87, template191, [
       (EN.Certificate.SharedKeys.v10947, maskMove312), (EN.Certificate.SharedKeys.v11143,
       maskMove580)]⟩,
     ⟨(blockIndex 72), (blockIndex 88), mark72, mark88, template192, [
       (EN.Certificate.SharedKeys.v11009, maskMove320), (EN.Certificate.SharedKeys.v11435,
       maskMove585)]⟩,
     ⟨(blockIndex 72), (blockIndex 89), mark72, mark89, template192, [
       (EN.Certificate.SharedKeys.v10996, maskMove320), (EN.Certificate.SharedKeys.v11422,
       maskMove585)]⟩,
     ⟨(blockIndex 72), (blockIndex 90), mark72, mark90, template192, [
       (EN.Certificate.SharedKeys.v11003, maskMove320), (EN.Certificate.SharedKeys.v11429,
       maskMove585)]⟩,
     ⟨(blockIndex 72), (blockIndex 91), mark72, mark91, template192, [
       (EN.Certificate.SharedKeys.v10977, maskMove320), (EN.Certificate.SharedKeys.v11282,
       maskMove585)]⟩,
     ⟨(blockIndex 72), (blockIndex 92), mark72, mark92, template192, [
       (EN.Certificate.SharedKeys.v11027, maskMove320), (EN.Certificate.SharedKeys.v11402,
       maskMove585)]⟩,
     ⟨(blockIndex 72), (blockIndex 93), mark72, mark93, template192, [
       (EN.Certificate.SharedKeys.v11016, maskMove320), (EN.Certificate.SharedKeys.v11361,
       maskMove585)]⟩,
     ⟨(blockIndex 72), (blockIndex 94), mark72, mark94, template192, [
       (EN.Certificate.SharedKeys.v11022, maskMove320), (EN.Certificate.SharedKeys.v11368,
       maskMove586)]⟩,
     ⟨(blockIndex 74), (blockIndex 74), mark74, mark74, template189, [
       (EN.Certificate.SharedKeys.v07447, maskMove304), (EN.Certificate.SharedKeys.v09168,
       maskMove573)]⟩,
     ⟨(blockIndex 74), (blockIndex 75), mark74, mark75, template189, [
       (EN.Certificate.SharedKeys.v07459, maskMove304), (EN.Certificate.SharedKeys.v09174,
       maskMove573)]⟩,
     ⟨(blockIndex 74), (blockIndex 76), mark74, mark76, template190, [
       (EN.Certificate.SharedKeys.v08432, maskMove306), (EN.Certificate.SharedKeys.v09292,
       maskMove575)]⟩,
     ⟨(blockIndex 74), (blockIndex 77), mark74, mark77, template190, [
       (EN.Certificate.SharedKeys.v08372, maskMove306), (EN.Certificate.SharedKeys.v09259,
       maskMove575)]⟩,
     ⟨(blockIndex 74), (blockIndex 78), mark74, mark78, template190, [
       (EN.Certificate.SharedKeys.v08386, maskMove307), (EN.Certificate.SharedKeys.v09266,
       maskMove576)]⟩] (by checked_rfl)

end Representatives2496

namespace Representatives2528


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 79), mark74, mark79, template190, [
      (EN.Certificate.SharedKeys.v08412, maskMove306), (EN.Certificate.SharedKeys.v09211,
      maskMove575)]⟩,
     ⟨(blockIndex 74), (blockIndex 80), mark74, mark80, template190, [
       (EN.Certificate.SharedKeys.v08446, maskMove306), (EN.Certificate.SharedKeys.v09332,
       maskMove575)]⟩,
     ⟨(blockIndex 74), (blockIndex 81), mark74, mark81, template190, [
       (EN.Certificate.SharedKeys.v08459, maskMove307), (EN.Certificate.SharedKeys.v09339,
       maskMove576)]⟩,
     ⟨(blockIndex 74), (blockIndex 82), mark74, mark82, template191, [
       (EN.Certificate.SharedKeys.v10968, maskMove312), (EN.Certificate.SharedKeys.v11237,
       maskMove579)]⟩,
     ⟨(blockIndex 74), (blockIndex 83), mark74, mark83, template191, [
       (EN.Certificate.SharedKeys.v10943, maskMove314), (EN.Certificate.SharedKeys.v11217,
       maskMove579)]⟩,
     ⟨(blockIndex 74), (blockIndex 84), mark74, mark84, template191, [
       (EN.Certificate.SharedKeys.v10953, maskMove315), (EN.Certificate.SharedKeys.v11224,
       maskMove580)]⟩,
     ⟨(blockIndex 74), (blockIndex 85), mark74, mark85, template191, [
       (EN.Certificate.SharedKeys.v10968, maskMove313), (EN.Certificate.SharedKeys.v11190,
       maskMove579)]⟩,
     ⟨(blockIndex 74), (blockIndex 86), mark74, mark86, template191, [
       (EN.Certificate.SharedKeys.v10943, maskMove316), (EN.Certificate.SharedKeys.v11157,
       maskMove579)]⟩,
     ⟨(blockIndex 74), (blockIndex 87), mark74, mark87, template191, [
       (EN.Certificate.SharedKeys.v10953, maskMove317), (EN.Certificate.SharedKeys.v11164,
       maskMove580)]⟩,
     ⟨(blockIndex 74), (blockIndex 88), mark74, mark88, template192, [
       (EN.Certificate.SharedKeys.v11059, maskMove320), (EN.Certificate.SharedKeys.v11462,
       maskMove585)]⟩,
     ⟨(blockIndex 74), (blockIndex 89), mark74, mark89, template192, [
       (EN.Certificate.SharedKeys.v11034, maskMove320), (EN.Certificate.SharedKeys.v11442,
       maskMove585)]⟩,
     ⟨(blockIndex 74), (blockIndex 90), mark74, mark90, template192, [
       (EN.Certificate.SharedKeys.v11041, maskMove321), (EN.Certificate.SharedKeys.v11449,
       maskMove586)]⟩,
     ⟨(blockIndex 74), (blockIndex 91), mark74, mark91, template192, [
       (EN.Certificate.SharedKeys.v10990, maskMove320), (EN.Certificate.SharedKeys.v11295,
       maskMove585)]⟩,
     ⟨(blockIndex 74), (blockIndex 92), mark74, mark92, template192, [
       (EN.Certificate.SharedKeys.v11059, maskMove322), (EN.Certificate.SharedKeys.v11415,
       maskMove585)]⟩,
     ⟨(blockIndex 74), (blockIndex 93), mark74, mark93, template192, [
       (EN.Certificate.SharedKeys.v11034, maskMove322), (EN.Certificate.SharedKeys.v11382,
       maskMove585)]⟩,
     ⟨(blockIndex 74), (blockIndex 94), mark74, mark94, template192, [
       (EN.Certificate.SharedKeys.v11041, maskMove323), (EN.Certificate.SharedKeys.v11389,
       maskMove586)]⟩,
     ⟨(blockIndex 76), (blockIndex 76), mark76, mark76, template193, [
       (EN.Certificate.SharedKeys.v08515, maskMove308), (EN.Certificate.SharedKeys.v09440,
       maskMove577)]⟩,
     ⟨(blockIndex 76), (blockIndex 77), mark76, mark77, template193, [
       (EN.Certificate.SharedKeys.v08495, maskMove308), (EN.Certificate.SharedKeys.v09414,
       maskMove577)]⟩,
     ⟨(blockIndex 76), (blockIndex 79), mark76, mark79, template193, [
       (EN.Certificate.SharedKeys.v08495, maskMove311), (EN.Certificate.SharedKeys.v09377,
       maskMove578)]⟩,
     ⟨(blockIndex 76), (blockIndex 80), mark76, mark80, template193, [
       (EN.Certificate.SharedKeys.v08519, maskMove309), (EN.Certificate.SharedKeys.v09450,
       maskMove578)]⟩,
     ⟨(blockIndex 76), (blockIndex 82), mark76, mark82, template194, [
       (EN.Certificate.SharedKeys.v11171, maskMove318), (EN.Certificate.SharedKeys.v11578,
       maskMove581)]⟩,
     ⟨(blockIndex 76), (blockIndex 83), mark76, mark83, template194, [
       (EN.Certificate.SharedKeys.v11129, maskMove318), (EN.Certificate.SharedKeys.v11539,
       maskMove581)]⟩,
     ⟨(blockIndex 76), (blockIndex 85), mark76, mark85, template194, [
       (EN.Certificate.SharedKeys.v11184, maskMove318), (EN.Certificate.SharedKeys.v11584,
       maskMove581)]⟩,
     ⟨(blockIndex 76), (blockIndex 86), mark76, mark86, template194, [
       (EN.Certificate.SharedKeys.v11177, maskMove318), (EN.Certificate.SharedKeys.v11557,
       maskMove583)]⟩,
     ⟨(blockIndex 76), (blockIndex 88), mark76, mark88, template195, [
       (EN.Certificate.SharedKeys.v11396, maskMove324), (EN.Certificate.SharedKeys.v11733,
       maskMove587)]⟩,
     ⟨(blockIndex 76), (blockIndex 89), mark76, mark89, template195, [
       (EN.Certificate.SharedKeys.v11354, maskMove324), (EN.Certificate.SharedKeys.v11694,
       maskMove587)]⟩,
     ⟨(blockIndex 76), (blockIndex 91), mark76, mark91, template195, [
       (EN.Certificate.SharedKeys.v11276, maskMove324), (EN.Certificate.SharedKeys.v11625,
       maskMove587)]⟩,
     ⟨(blockIndex 76), (blockIndex 92), mark76, mark92, template195, [
       (EN.Certificate.SharedKeys.v11409, maskMove324), (EN.Certificate.SharedKeys.v11739,
       maskMove587)]⟩,
     ⟨(blockIndex 76), (blockIndex 93), mark76, mark93, template195, [
       (EN.Certificate.SharedKeys.v11402, maskMove324), (EN.Certificate.SharedKeys.v11712,
       maskMove589)]⟩,
     ⟨(blockIndex 77), (blockIndex 77), mark77, mark77, template193, [
       (EN.Certificate.SharedKeys.v08479, maskMove308), (EN.Certificate.SharedKeys.v09403,
       maskMove577)]⟩,
     ⟨(blockIndex 77), (blockIndex 78), mark77, mark78, template193, [
       (EN.Certificate.SharedKeys.v08485, maskMove308), (EN.Certificate.SharedKeys.v09409,
       maskMove577)]⟩,
     ⟨(blockIndex 77), (blockIndex 79), mark77, mark79, template193, [
       (EN.Certificate.SharedKeys.v08490, maskMove309), (EN.Certificate.SharedKeys.v09370,
       maskMove578)]⟩] (by checked_rfl)

end Representatives2528

end EN.Certificate.ReplayFlagActions.Block312
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives2560


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 80), mark77, mark80, template193, [
      (EN.Certificate.SharedKeys.v08501, maskMove309), (EN.Certificate.SharedKeys.v09426,
      maskMove578)]⟩,
     ⟨(blockIndex 77), (blockIndex 81), mark77, mark81, template193, [
       (EN.Certificate.SharedKeys.v08508, maskMove309), (EN.Certificate.SharedKeys.v09433,
       maskMove578)]⟩,
     ⟨(blockIndex 77), (blockIndex 82), mark77, mark82, template194, [
       (EN.Certificate.SharedKeys.v11129, maskMove318), (EN.Certificate.SharedKeys.v11539,
       maskMove581)]⟩,
     ⟨(blockIndex 77), (blockIndex 83), mark77, mark83, template194, [
       (EN.Certificate.SharedKeys.v11116, maskMove318), (EN.Certificate.SharedKeys.v11526,
       maskMove581)]⟩,
     ⟨(blockIndex 77), (blockIndex 84), mark77, mark84, template194, [
       (EN.Certificate.SharedKeys.v11123, maskMove318), (EN.Certificate.SharedKeys.v11533,
       maskMove581)]⟩,
     ⟨(blockIndex 77), (blockIndex 85), mark77, mark85, template194, [
       (EN.Certificate.SharedKeys.v11150, maskMove318), (EN.Certificate.SharedKeys.v11557,
       maskMove581)]⟩,
     ⟨(blockIndex 77), (blockIndex 86), mark77, mark86, template194, [
       (EN.Certificate.SharedKeys.v11136, maskMove318), (EN.Certificate.SharedKeys.v11546,
       maskMove581)]⟩,
     ⟨(blockIndex 77), (blockIndex 87), mark77, mark87, template194, [
       (EN.Certificate.SharedKeys.v11143, maskMove318), (EN.Certificate.SharedKeys.v11552,
       maskMove581)]⟩,
     ⟨(blockIndex 77), (blockIndex 88), mark77, mark88, template195, [
       (EN.Certificate.SharedKeys.v11354, maskMove324), (EN.Certificate.SharedKeys.v11694,
       maskMove587)]⟩,
     ⟨(blockIndex 77), (blockIndex 89), mark77, mark89, template195, [
       (EN.Certificate.SharedKeys.v11341, maskMove324), (EN.Certificate.SharedKeys.v11681,
       maskMove587)]⟩,
     ⟨(blockIndex 77), (blockIndex 90), mark77, mark90, template195, [
       (EN.Certificate.SharedKeys.v11348, maskMove324), (EN.Certificate.SharedKeys.v11688,
       maskMove587)]⟩,
     ⟨(blockIndex 77), (blockIndex 91), mark77, mark91, template195, [
       (EN.Certificate.SharedKeys.v11269, maskMove324), (EN.Certificate.SharedKeys.v11618,
       maskMove587)]⟩,
     ⟨(blockIndex 77), (blockIndex 92), mark77, mark92, template195, [
       (EN.Certificate.SharedKeys.v11375, maskMove324), (EN.Certificate.SharedKeys.v11712,
       maskMove587)]⟩,
     ⟨(blockIndex 77), (blockIndex 93), mark77, mark93, template195, [
       (EN.Certificate.SharedKeys.v11361, maskMove324), (EN.Certificate.SharedKeys.v11701,
       maskMove587)]⟩,
     ⟨(blockIndex 77), (blockIndex 94), mark77, mark94, template195, [
       (EN.Certificate.SharedKeys.v11368, maskMove324), (EN.Certificate.SharedKeys.v11707,
       maskMove587)]⟩,
     ⟨(blockIndex 79), (blockIndex 79), mark79, mark79, template193, [
       (EN.Certificate.SharedKeys.v08485, maskMove310), (EN.Certificate.SharedKeys.v09365,
       maskMove577)]⟩,
     ⟨(blockIndex 79), (blockIndex 80), mark79, mark80, template193, [
       (EN.Certificate.SharedKeys.v08508, maskMove310), (EN.Certificate.SharedKeys.v09396,
       maskMove577)]⟩,
     ⟨(blockIndex 79), (blockIndex 82), mark79, mark82, template194, [
       (EN.Certificate.SharedKeys.v11090, maskMove318), (EN.Certificate.SharedKeys.v11495,
       maskMove581)]⟩,
     ⟨(blockIndex 79), (blockIndex 83), mark79, mark83, template194, [
       (EN.Certificate.SharedKeys.v11083, maskMove318), (EN.Certificate.SharedKeys.v11488,
       maskMove581)]⟩,
     ⟨(blockIndex 79), (blockIndex 85), mark79, mark85, template194, [
       (EN.Certificate.SharedKeys.v11103, maskMove318), (EN.Certificate.SharedKeys.v11513,
       maskMove581)]⟩,
     ⟨(blockIndex 79), (blockIndex 86), mark79, mark86, template194, [
       (EN.Certificate.SharedKeys.v11096, maskMove318), (EN.Certificate.SharedKeys.v11506,
       maskMove581)]⟩,
     ⟨(blockIndex 79), (blockIndex 88), mark79, mark88, template195, [
       (EN.Certificate.SharedKeys.v11315, maskMove324), (EN.Certificate.SharedKeys.v11650,
       maskMove587)]⟩,
     ⟨(blockIndex 79), (blockIndex 89), mark79, mark89, template195, [
       (EN.Certificate.SharedKeys.v11308, maskMove324), (EN.Certificate.SharedKeys.v11643,
       maskMove587)]⟩,
     ⟨(blockIndex 79), (blockIndex 91), mark79, mark91, template195, [
       (EN.Certificate.SharedKeys.v11263, maskMove324), (EN.Certificate.SharedKeys.v11612,
       maskMove587)]⟩,
     ⟨(blockIndex 79), (blockIndex 92), mark79, mark92, template195, [
       (EN.Certificate.SharedKeys.v11328, maskMove324), (EN.Certificate.SharedKeys.v11668,
       maskMove587)]⟩,
     ⟨(blockIndex 79), (blockIndex 93), mark79, mark93, template195, [
       (EN.Certificate.SharedKeys.v11321, maskMove324), (EN.Certificate.SharedKeys.v11661,
       maskMove587)]⟩,
     ⟨(blockIndex 80), (blockIndex 80), mark80, mark80, template193, [
       (EN.Certificate.SharedKeys.v08529, maskMove308), (EN.Certificate.SharedKeys.v09482,
       maskMove577)]⟩,
     ⟨(blockIndex 80), (blockIndex 81), mark80, mark81, template193, [
       (EN.Certificate.SharedKeys.v08535, maskMove308), (EN.Certificate.SharedKeys.v09488,
       maskMove577)]⟩,
     ⟨(blockIndex 80), (blockIndex 82), mark80, mark82, template194, [
       (EN.Certificate.SharedKeys.v11190, maskMove318), (EN.Certificate.SharedKeys.v11589,
       maskMove581)]⟩,
     ⟨(blockIndex 80), (blockIndex 83), mark80, mark83, template194, [
       (EN.Certificate.SharedKeys.v11157, maskMove318), (EN.Certificate.SharedKeys.v11564,
       maskMove581)]⟩,
     ⟨(blockIndex 80), (blockIndex 84), mark80, mark84, template194, [
       (EN.Certificate.SharedKeys.v11164, maskMove319), (EN.Certificate.SharedKeys.v11571,
       maskMove582)]⟩,
     ⟨(blockIndex 80), (blockIndex 85), mark80, mark85, template194, [
       (EN.Certificate.SharedKeys.v11237, maskMove318), (EN.Certificate.SharedKeys.v11589,
       maskMove583)]⟩] (by checked_rfl)

end Representatives2560

namespace Representatives2592


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 80), (blockIndex 86), mark80, mark86, template194, [
      (EN.Certificate.SharedKeys.v11217, maskMove318), (EN.Certificate.SharedKeys.v11564,
      maskMove583)]⟩,
     ⟨(blockIndex 80), (blockIndex 87), mark80, mark87, template194, [
       (EN.Certificate.SharedKeys.v11224, maskMove319), (EN.Certificate.SharedKeys.v11571,
       maskMove584)]⟩,
     ⟨(blockIndex 80), (blockIndex 88), mark80, mark88, template195, [
       (EN.Certificate.SharedKeys.v11415, maskMove324), (EN.Certificate.SharedKeys.v11744,
       maskMove587)]⟩,
     ⟨(blockIndex 80), (blockIndex 89), mark80, mark89, template195, [
       (EN.Certificate.SharedKeys.v11382, maskMove324), (EN.Certificate.SharedKeys.v11719,
       maskMove587)]⟩,
     ⟨(blockIndex 80), (blockIndex 90), mark80, mark90, template195, [
       (EN.Certificate.SharedKeys.v11389, maskMove325), (EN.Certificate.SharedKeys.v11726,
       maskMove588)]⟩,
     ⟨(blockIndex 80), (blockIndex 91), mark80, mark91, template195, [
       (EN.Certificate.SharedKeys.v11295, maskMove324), (EN.Certificate.SharedKeys.v11631,
       maskMove587)]⟩,
     ⟨(blockIndex 80), (blockIndex 92), mark80, mark92, template195, [
       (EN.Certificate.SharedKeys.v11462, maskMove324), (EN.Certificate.SharedKeys.v11744,
       maskMove589)]⟩,
     ⟨(blockIndex 80), (blockIndex 93), mark80, mark93, template195, [
       (EN.Certificate.SharedKeys.v11442, maskMove324), (EN.Certificate.SharedKeys.v11719,
       maskMove589)]⟩,
     ⟨(blockIndex 80), (blockIndex 94), mark80, mark94, template195, [
       (EN.Certificate.SharedKeys.v11449, maskMove325), (EN.Certificate.SharedKeys.v11726,
       maskMove590)]⟩,
     ⟨(blockIndex 82), (blockIndex 82), mark82, mark82, template196, [
       (EN.Certificate.SharedKeys.v11763, maskMove326), (EN.Certificate.SharedKeys.v11824,
       maskMove591)]⟩,
     ⟨(blockIndex 82), (blockIndex 83), mark82, mark83, template196, [
       (EN.Certificate.SharedKeys.v11766, maskMove327), (EN.Certificate.SharedKeys.v11829,
       maskMove593)]⟩,
     ⟨(blockIndex 82), (blockIndex 85), mark82, mark85, template196, [
       (EN.Certificate.SharedKeys.v11768, maskMove333), (EN.Certificate.SharedKeys.v11811,
       maskMove592)]⟩,
     ⟨(blockIndex 82), (blockIndex 86), mark82, mark86, template196, [
       (EN.Certificate.SharedKeys.v11771, maskMove330), (EN.Certificate.SharedKeys.v11817,
       maskMove594)]⟩,
     ⟨(blockIndex 82), (blockIndex 88), mark82, mark88, template197, [
       (EN.Certificate.SharedKeys.v11789, maskMove337), (EN.Certificate.SharedKeys.v11884,
       maskMove599)]⟩,
     ⟨(blockIndex 82), (blockIndex 89), mark82, mark89, template197, [
       (EN.Certificate.SharedKeys.v11795, maskMove338), (EN.Certificate.SharedKeys.v11890,
       maskMove600)]⟩,
     ⟨(blockIndex 82), (blockIndex 91), mark82, mark91, template197, [
       (EN.Certificate.SharedKeys.v11778, maskMove337), (EN.Certificate.SharedKeys.v11849,
       maskMove599)]⟩,
     ⟨(blockIndex 82), (blockIndex 92), mark82, mark92, template197, [
       (EN.Certificate.SharedKeys.v11801, maskMove337), (EN.Certificate.SharedKeys.v11871,
       maskMove599)]⟩,
     ⟨(blockIndex 82), (blockIndex 93), mark82, mark93, template197, [
       (EN.Certificate.SharedKeys.v11806, maskMove342), (EN.Certificate.SharedKeys.v11877,
       maskMove600)]⟩,
     ⟨(blockIndex 83), (blockIndex 83), mark83, mark83, template196, [
       (EN.Certificate.SharedKeys.v11762, maskMove329), (EN.Certificate.SharedKeys.v11823,
       maskMove595)]⟩,
     ⟨(blockIndex 83), (blockIndex 84), mark83, mark84, template196, [
       (EN.Certificate.SharedKeys.v11765, maskMove329), (EN.Certificate.SharedKeys.v11828,
       maskMove597)]⟩,
     ⟨(blockIndex 83), (blockIndex 85), mark83, mark85, template196, [
       (EN.Certificate.SharedKeys.v11771, maskMove328), (EN.Certificate.SharedKeys.v11818,
       maskMove592)]⟩,
     ⟨(blockIndex 83), (blockIndex 86), mark83, mark86, template196, [
       (EN.Certificate.SharedKeys.v11767, maskMove334), (EN.Certificate.SharedKeys.v11810,
       maskMove596)]⟩,
     ⟨(blockIndex 83), (blockIndex 87), mark83, mark87, template196, [
       (EN.Certificate.SharedKeys.v11770, maskMove329), (EN.Certificate.SharedKeys.v11816,
       maskMove598)]⟩,
     ⟨(blockIndex 83), (blockIndex 88), mark83, mark88, template197, [
       (EN.Certificate.SharedKeys.v11795, maskMove338), (EN.Certificate.SharedKeys.v11890,
       maskMove600)]⟩,
     ⟨(blockIndex 83), (blockIndex 89), mark83, mark89, template197, [
       (EN.Certificate.SharedKeys.v11788, maskMove339), (EN.Certificate.SharedKeys.v11883,
       maskMove601)]⟩,
     ⟨(blockIndex 83), (blockIndex 90), mark83, mark90, template197, [
       (EN.Certificate.SharedKeys.v11794, maskMove340), (EN.Certificate.SharedKeys.v11889,
       maskMove602)]⟩,
     ⟨(blockIndex 83), (blockIndex 91), mark83, mark91, template197, [
       (EN.Certificate.SharedKeys.v11777, maskMove339), (EN.Certificate.SharedKeys.v11848,
       maskMove601)]⟩,
     ⟨(blockIndex 83), (blockIndex 92), mark83, mark92, template197, [
       (EN.Certificate.SharedKeys.v11806, maskMove338), (EN.Certificate.SharedKeys.v11878,
       maskMove599)]⟩,
     ⟨(blockIndex 83), (blockIndex 93), mark83, mark93, template197, [
       (EN.Certificate.SharedKeys.v11800, maskMove339), (EN.Certificate.SharedKeys.v11870,
       maskMove601)]⟩,
     ⟨(blockIndex 83), (blockIndex 94), mark83, mark94, template197, [
       (EN.Certificate.SharedKeys.v11805, maskMove339), (EN.Certificate.SharedKeys.v11876,
       maskMove602)]⟩,
     ⟨(blockIndex 85), (blockIndex 85), mark85, mark85, template196, [
       (EN.Certificate.SharedKeys.v11768, maskMove335), (EN.Certificate.SharedKeys.v11801,
       maskMove591)]⟩,
     ⟨(blockIndex 85), (blockIndex 86), mark85, mark86, template196, [
       (EN.Certificate.SharedKeys.v11771, maskMove331), (EN.Certificate.SharedKeys.v11806,
       maskMove594)]⟩] (by checked_rfl)

end Representatives2592

end EN.Certificate.ReplayFlagActions.Block312
end

section
namespace EN.Certificate.ReplayFlagActions.Block312

namespace Representatives2624


open EN.Certificate.ReplayGluingRows.Block312

open EN.Certificate.ReplayFlagActions.Block312.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block312.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block312.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 88), mark85, mark88, template197, [
      (EN.Certificate.SharedKeys.v11811, maskMove337), (EN.Certificate.SharedKeys.v11896,
      maskMove599)]⟩,
     ⟨(blockIndex 85), (blockIndex 89), mark85, mark89, template197, [
       (EN.Certificate.SharedKeys.v11817, maskMove338), (EN.Certificate.SharedKeys.v11901,
       maskMove600)]⟩,
     ⟨(blockIndex 85), (blockIndex 91), mark85, mark91, template197, [
       (EN.Certificate.SharedKeys.v11784, maskMove337), (EN.Certificate.SharedKeys.v11855,
       maskMove599)]⟩,
     ⟨(blockIndex 85), (blockIndex 92), mark85, mark92, template197, [
       (EN.Certificate.SharedKeys.v11811, maskMove341), (EN.Certificate.SharedKeys.v11871,
       maskMove603)]⟩,
     ⟨(blockIndex 85), (blockIndex 93), mark85, mark93, template197, [
       (EN.Certificate.SharedKeys.v11817, maskMove342), (EN.Certificate.SharedKeys.v11877,
       maskMove604)]⟩,
     ⟨(blockIndex 86), (blockIndex 86), mark86, mark86, template196, [
       (EN.Certificate.SharedKeys.v11767, maskMove336), (EN.Certificate.SharedKeys.v11800,
       maskMove595)]⟩,
     ⟨(blockIndex 86), (blockIndex 87), mark86, mark87, template196, [
       (EN.Certificate.SharedKeys.v11770, maskMove332), (EN.Certificate.SharedKeys.v11805,
       maskMove595)]⟩,
     ⟨(blockIndex 86), (blockIndex 88), mark86, mark88, template197, [
       (EN.Certificate.SharedKeys.v11818, maskMove337), (EN.Certificate.SharedKeys.v11901,
       maskMove604)]⟩,
     ⟨(blockIndex 86), (blockIndex 89), mark86, mark89, template197, [
       (EN.Certificate.SharedKeys.v11810, maskMove339), (EN.Certificate.SharedKeys.v11895,
       maskMove601)]⟩,
     ⟨(blockIndex 86), (blockIndex 90), mark86, mark90, template197, [
       (EN.Certificate.SharedKeys.v11816, maskMove340), (EN.Certificate.SharedKeys.v11900,
       maskMove602)]⟩,
     ⟨(blockIndex 86), (blockIndex 91), mark86, mark91, template197, [
       (EN.Certificate.SharedKeys.v11783, maskMove339), (EN.Certificate.SharedKeys.v11854,
       maskMove601)]⟩,
     ⟨(blockIndex 86), (blockIndex 92), mark86, mark92, template197, [
       (EN.Certificate.SharedKeys.v11818, maskMove341), (EN.Certificate.SharedKeys.v11878,
       maskMove603)]⟩,
     ⟨(blockIndex 86), (blockIndex 93), mark86, mark93, template197, [
       (EN.Certificate.SharedKeys.v11810, maskMove343), (EN.Certificate.SharedKeys.v11870,
       maskMove605)]⟩,
     ⟨(blockIndex 86), (blockIndex 94), mark86, mark94, template197, [
       (EN.Certificate.SharedKeys.v11816, maskMove344), (EN.Certificate.SharedKeys.v11876,
       maskMove606)]⟩,
     ⟨(blockIndex 88), (blockIndex 88), mark88, mark88, template198, [
       (EN.Certificate.SharedKeys.v11861, maskMove345), (EN.Certificate.SharedKeys.v11925,
       maskMove607)]⟩,
     ⟨(blockIndex 88), (blockIndex 89), mark88, mark89, template198, [
       (EN.Certificate.SharedKeys.v11866, maskMove347), (EN.Certificate.SharedKeys.v11930,
       maskMove609)]⟩,
     ⟨(blockIndex 88), (blockIndex 91), mark88, mark91, template198, [
       (EN.Certificate.SharedKeys.v11843, maskMove346), (EN.Certificate.SharedKeys.v11914,
       maskMove608)]⟩,
     ⟨(blockIndex 88), (blockIndex 92), mark88, mark92, template198, [
       (EN.Certificate.SharedKeys.v11871, maskMove346), (EN.Certificate.SharedKeys.v11935,
       maskMove608)]⟩,
     ⟨(blockIndex 88), (blockIndex 93), mark88, mark93, template198, [
       (EN.Certificate.SharedKeys.v11878, maskMove346), (EN.Certificate.SharedKeys.v11940,
       maskMove614)]⟩,
     ⟨(blockIndex 89), (blockIndex 89), mark89, mark89, template198, [
       (EN.Certificate.SharedKeys.v11860, maskMove349), (EN.Certificate.SharedKeys.v11924,
       maskMove611)]⟩,
     ⟨(blockIndex 89), (blockIndex 90), mark89, mark90, template198, [
       (EN.Certificate.SharedKeys.v11865, maskMove351), (EN.Certificate.SharedKeys.v11929,
       maskMove613)]⟩,
     ⟨(blockIndex 89), (blockIndex 91), mark89, mark91, template198, [
       (EN.Certificate.SharedKeys.v11842, maskMove350), (EN.Certificate.SharedKeys.v11913,
       maskMove612)]⟩,
     ⟨(blockIndex 89), (blockIndex 92), mark89, mark92, template198, [
       (EN.Certificate.SharedKeys.v11877, maskMove348), (EN.Certificate.SharedKeys.v11940,
       maskMove610)]⟩,
     ⟨(blockIndex 89), (blockIndex 93), mark89, mark93, template198, [
       (EN.Certificate.SharedKeys.v11870, maskMove350), (EN.Certificate.SharedKeys.v11934,
       maskMove612)]⟩,
     ⟨(blockIndex 89), (blockIndex 94), mark89, mark94, template198, [
       (EN.Certificate.SharedKeys.v11876, maskMove350), (EN.Certificate.SharedKeys.v11939,
       maskMove612)]⟩,
     ⟨(blockIndex 91), (blockIndex 91), mark91, mark91, template198, [
       (EN.Certificate.SharedKeys.v11838, maskMove351), (EN.Certificate.SharedKeys.v11909,
       maskMove613)]⟩,
     ⟨(blockIndex 91), (blockIndex 92), mark91, mark92, template198, [
       (EN.Certificate.SharedKeys.v11855, maskMove345), (EN.Certificate.SharedKeys.v11920,
       maskMove607)]⟩,
     ⟨(blockIndex 91), (blockIndex 93), mark91, mark93, template198, [
       (EN.Certificate.SharedKeys.v11854, maskMove349), (EN.Certificate.SharedKeys.v11919,
       maskMove611)]⟩,
     ⟨(blockIndex 92), (blockIndex 92), mark92, mark92, template198, [
       (EN.Certificate.SharedKeys.v11896, maskMove345), (EN.Certificate.SharedKeys.v11935,
       maskMove615)]⟩,
     ⟨(blockIndex 92), (blockIndex 93), mark92, mark93, template198, [
       (EN.Certificate.SharedKeys.v11901, maskMove348), (EN.Certificate.SharedKeys.v11940,
       maskMove616)]⟩,
     ⟨(blockIndex 93), (blockIndex 93), mark93, mark93, template198, [
       (EN.Certificate.SharedKeys.v11895, maskMove349), (EN.Certificate.SharedKeys.v11934,
       maskMove617)]⟩,
     ⟨(blockIndex 93), (blockIndex 94), mark93, mark94, template198, [
       (EN.Certificate.SharedKeys.v11900, maskMove349), (EN.Certificate.SharedKeys.v11939,
       maskMove618)]⟩] (by checked_rfl)

end Representatives2624

end EN.Certificate.ReplayFlagActions.Block312
end
end
end
end
