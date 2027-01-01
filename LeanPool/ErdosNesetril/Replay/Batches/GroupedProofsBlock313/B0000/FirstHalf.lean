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
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0040698
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042234
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048565
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048694
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Replay.Keys.P055

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GroupedProofsBlock313.B0000 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives0000


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 0), mark0, mark0, template0, [
      (EN.Certificate.SharedKeys.v00749, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 1), mark0, mark1, template0, [
       (EN.Certificate.SharedKeys.v00765, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 3), mark0, mark3, template0, [
       (EN.Certificate.SharedKeys.v00786, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 4), mark0, mark4, template1, [
       (EN.Certificate.SharedKeys.v00760, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 5), mark0, mark5, template2, [
       (EN.Certificate.SharedKeys.v03795, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 6), mark0, mark6, template1, [
       (EN.Certificate.SharedKeys.v00780, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 7), mark0, mark7, template2, [
       (EN.Certificate.SharedKeys.v03800, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 10), mark0, mark10, template2, [
       (EN.Certificate.SharedKeys.v03800, maskMove5)]⟩,
     ⟨(blockIndex 0), (blockIndex 11), mark0, mark11, template1, [
       (EN.Certificate.SharedKeys.v00797, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 12), mark0, mark12, template2, [
       (EN.Certificate.SharedKeys.v03806, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 13), mark0, mark13, template3, [
       (EN.Certificate.SharedKeys.v00756, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 14), mark0, mark14, template4, [
       (EN.Certificate.SharedKeys.v03873, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 15), mark0, mark15, template3, [
       (EN.Certificate.SharedKeys.v00775, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 16), mark0, mark16, template4, [
       (EN.Certificate.SharedKeys.v03876, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 19), mark0, mark19, template3, [
       (EN.Certificate.SharedKeys.v00793, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 20), mark0, mark20, template4, [
       (EN.Certificate.SharedKeys.v03876, maskMove12)]⟩,
     ⟨(blockIndex 0), (blockIndex 21), mark0, mark21, template4, [
       (EN.Certificate.SharedKeys.v03876, maskMove15)]⟩,
     ⟨(blockIndex 0), (blockIndex 22), mark0, mark22, template5, [
       (EN.Certificate.SharedKeys.v03967, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 23), mark0, mark23, template5, [
       (EN.Certificate.SharedKeys.v03979, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 25), mark0, mark25, template5, [
       (EN.Certificate.SharedKeys.v03973, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 26), mark0, mark26, template5, [
       (EN.Certificate.SharedKeys.v03992, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 27), mark0, mark27, template5, [
       (EN.Certificate.SharedKeys.v03986, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 28), mark0, mark28, template6, [
       (EN.Certificate.SharedKeys.v00753, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 29), mark0, mark29, template7, [
       (EN.Certificate.SharedKeys.v03897, maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 30), mark0, mark30, template6, [
       (EN.Certificate.SharedKeys.v00771, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 31), mark0, mark31, template7, [
       (EN.Certificate.SharedKeys.v03903, maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 34), mark0, mark34, template6, [
       (EN.Certificate.SharedKeys.v00790, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 35), mark0, mark35, template7, [
       (EN.Certificate.SharedKeys.v03910, maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 36), mark0, mark36, template7, [
       (EN.Certificate.SharedKeys.v03916, maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 37), mark0, mark37, template8, [
       (EN.Certificate.SharedKeys.v04068, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 38), mark0, mark38, template8, [
       (EN.Certificate.SharedKeys.v04079, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 40), mark0, mark40, template8, [
       (EN.Certificate.SharedKeys.v04074, maskMove20)]⟩] (by checked_rfl)

/-- The checked representative for flag-pair orbit 0. -/
noncomputable def representative0 : VerifiedFlagAction.Representative block root flagsPresent :=
  representativesPart[0]' (by decide +kernel)

end Representatives0000

namespace Representatives0032


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 41), mark0, mark41, template8, [
      (EN.Certificate.SharedKeys.v04086, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 42), mark0, mark42, template8, [
       (EN.Certificate.SharedKeys.v04092, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 43), mark0, mark43, template9, [
       (EN.Certificate.SharedKeys.v04492, maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 44), mark0, mark44, template9, [
       (EN.Certificate.SharedKeys.v04497, maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 46), mark0, mark46, template9, [
       (EN.Certificate.SharedKeys.v04503, maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 47), mark0, mark47, template9, [
       (EN.Certificate.SharedKeys.v04503, maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 48), mark0, mark48, template9, [
       (EN.Certificate.SharedKeys.v04509, maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 49), mark0, mark49, template10, [
       (EN.Certificate.SharedKeys.v04560, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 50), mark0, mark50, template10, [
       (EN.Certificate.SharedKeys.v04571, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 52), mark0, mark52, template10, [
       (EN.Certificate.SharedKeys.v04566, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 53), mark0, mark53, template10, [
       (EN.Certificate.SharedKeys.v04584, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 54), mark0, mark54, template10, [
       (EN.Certificate.SharedKeys.v04578, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 55), mark0, mark55, template10, [
       (EN.Certificate.SharedKeys.v04590, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 56), mark0, mark56, template11, [
       (EN.Certificate.SharedKeys.v00750, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 57), mark0, mark57, template12, [
       (EN.Certificate.SharedKeys.v04694, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 58), mark0, mark58, template11, [
       (EN.Certificate.SharedKeys.v00768, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 59), mark0, mark59, template12, [
       (EN.Certificate.SharedKeys.v04701, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 60), mark0, mark60, template11, [
       (EN.Certificate.SharedKeys.v00766, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 61), mark0, mark61, template12, [
       (EN.Certificate.SharedKeys.v04706, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 62), mark0, mark62, template11, [
       (EN.Certificate.SharedKeys.v00787, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 63), mark0, mark63, template12, [
       (EN.Certificate.SharedKeys.v04713, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 64), mark0, mark64, template12, [
       (EN.Certificate.SharedKeys.v04720, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 65), mark0, mark65, template13, [
       (EN.Certificate.SharedKeys.v04751, maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 66), mark0, mark66, template13, [
       (EN.Certificate.SharedKeys.v04757, maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 67), mark0, mark67, template13, [
       (EN.Certificate.SharedKeys.v04764, maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 68), mark0, mark68, template13, [
       (EN.Certificate.SharedKeys.v04757, maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 69), mark0, mark69, template13, [
       (EN.Certificate.SharedKeys.v04770, maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 70), mark0, mark70, template13, [
       (EN.Certificate.SharedKeys.v04776, maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 71), mark0, mark71, template14, [
       (EN.Certificate.SharedKeys.v04990, maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 72), mark0, mark72, template14, [
       (EN.Certificate.SharedKeys.v04994, maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 73), mark0, mark73, template14, [
       (EN.Certificate.SharedKeys.v05001, maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 74), mark0, mark74, template14, [
       (EN.Certificate.SharedKeys.v05001, maskMove37)]⟩] (by checked_rfl)

end Representatives0032

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives0064


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 75), mark0, mark75, template14, [
      (EN.Certificate.SharedKeys.v04994, maskMove37)]⟩,
     ⟨(blockIndex 0), (blockIndex 76), mark0, mark76, template14, [
       (EN.Certificate.SharedKeys.v05008, maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 77), mark0, mark77, template15, [
       (EN.Certificate.SharedKeys.v05213, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 78), mark0, mark78, template15, [
       (EN.Certificate.SharedKeys.v05227, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 79), mark0, mark79, template15, [
       (EN.Certificate.SharedKeys.v05234, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 80), mark0, mark80, template15, [
       (EN.Certificate.SharedKeys.v05220, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 81), mark0, mark81, template15, [
       (EN.Certificate.SharedKeys.v05248, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 82), mark0, mark82, template15, [
       (EN.Certificate.SharedKeys.v05241, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 83), mark0, mark83, template15, [
       (EN.Certificate.SharedKeys.v05255, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 84), mark0, mark84, template16, [
       (EN.Certificate.SharedKeys.v05409, maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 85), mark0, mark85, template16, [
       (EN.Certificate.SharedKeys.v05416, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 86), mark0, mark86, template16, [
       (EN.Certificate.SharedKeys.v05421, maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 87), mark0, mark87, template16, [
       (EN.Certificate.SharedKeys.v05442, maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 88), mark0, mark88, template16, [
       (EN.Certificate.SharedKeys.v05428, maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 89), mark0, mark89, template16, [
       (EN.Certificate.SharedKeys.v05435, maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 90), mark0, mark90, template17, [
       (EN.Certificate.SharedKeys.v05539, maskMove41)]⟩,
     ⟨(blockIndex 0), (blockIndex 91), mark0, mark91, template17, [
       (EN.Certificate.SharedKeys.v05546, maskMove41)]⟩,
     ⟨(blockIndex 0), (blockIndex 92), mark0, mark92, template17, [
       (EN.Certificate.SharedKeys.v05553, maskMove41)]⟩,
     ⟨(blockIndex 0), (blockIndex 93), mark0, mark93, template17, [
       (EN.Certificate.SharedKeys.v05497, maskMove41)]⟩,
     ⟨(blockIndex 0), (blockIndex 94), mark0, mark94, template17, [
       (EN.Certificate.SharedKeys.v05574, maskMove41)]⟩,
     ⟨(blockIndex 0), (blockIndex 95), mark0, mark95, template17, [
       (EN.Certificate.SharedKeys.v05560, maskMove41)]⟩,
     ⟨(blockIndex 0), (blockIndex 96), mark0, mark96, template17, [
       (EN.Certificate.SharedKeys.v05567, maskMove41)]⟩,
     ⟨(blockIndex 0), (blockIndex 97), mark0, mark97, template18, [
       (EN.Certificate.SharedKeys.v06207, maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 98), mark0, mark98, template18, [
       (EN.Certificate.SharedKeys.v06214, maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 99), mark0, mark99, template18, [
       (EN.Certificate.SharedKeys.v06221, maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 100), mark0, mark100, template18, [
       (EN.Certificate.SharedKeys.v06249, maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 101), mark0, mark101, template18, [
       (EN.Certificate.SharedKeys.v06228, maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 102), mark0, mark102, template18, [
       (EN.Certificate.SharedKeys.v06235, maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 103), mark0, mark103, template18, [
       (EN.Certificate.SharedKeys.v06242, maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 104), mark0, mark104, template19, [
       (EN.Certificate.SharedKeys.v06459, maskMove43)]⟩,
     ⟨(blockIndex 0), (blockIndex 105), mark0, mark105, template19, [
       (EN.Certificate.SharedKeys.v06466, maskMove43)]⟩,
     ⟨(blockIndex 0), (blockIndex 106), mark0, mark106, template19, [
       (EN.Certificate.SharedKeys.v06473, maskMove43)]⟩] (by checked_rfl)

end Representatives0064

namespace Representatives0096


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 107), mark0, mark107, template19, [
      (EN.Certificate.SharedKeys.v06410, maskMove43)]⟩,
     ⟨(blockIndex 0), (blockIndex 108), mark0, mark108, template19, [
       (EN.Certificate.SharedKeys.v06501, maskMove43)]⟩,
     ⟨(blockIndex 0), (blockIndex 109), mark0, mark109, template19, [
       (EN.Certificate.SharedKeys.v06480, maskMove43)]⟩,
     ⟨(blockIndex 0), (blockIndex 110), mark0, mark110, template19, [
       (EN.Certificate.SharedKeys.v06487, maskMove43)]⟩,
     ⟨(blockIndex 0), (blockIndex 111), mark0, mark111, template19, [
       (EN.Certificate.SharedKeys.v06494, maskMove43)]⟩,
     ⟨(blockIndex 0), (blockIndex 168), mark0, mark168, template20, [
       (EN.Certificate.SharedKeys.v07011, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 169), mark0, mark169, template20, [
       (EN.Certificate.SharedKeys.v07017, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 171), mark0, mark171, template20, [
       (EN.Certificate.SharedKeys.v07031, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 172), mark0, mark172, template20, [
       (EN.Certificate.SharedKeys.v07024, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 174), mark0, mark174, template21, [
       (EN.Certificate.SharedKeys.v07129, maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 175), mark0, mark175, template21, [
       (EN.Certificate.SharedKeys.v07135, maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 177), mark0, mark177, template21, [
       (EN.Certificate.SharedKeys.v07103, maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 178), mark0, mark178, template21, [
       (EN.Certificate.SharedKeys.v07149, maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 179), mark0, mark179, template21, [
       (EN.Certificate.SharedKeys.v07142, maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 181), mark0, mark181, template22, [
       (EN.Certificate.SharedKeys.v07407, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 182), mark0, mark182, template22, [
       (EN.Certificate.SharedKeys.v07413, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 184), mark0, mark184, template22, [
       (EN.Certificate.SharedKeys.v07432, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 185), mark0, mark185, template22, [
       (EN.Certificate.SharedKeys.v07420, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 186), mark0, mark186, template22, [
       (EN.Certificate.SharedKeys.v07425, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 188), mark0, mark188, template23, [
       (EN.Certificate.SharedKeys.v07497, maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 189), mark0, mark189, template23, [
       (EN.Certificate.SharedKeys.v07503, maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 191), mark0, mark191, template23, [
       (EN.Certificate.SharedKeys.v07479, maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 192), mark0, mark192, template23, [
       (EN.Certificate.SharedKeys.v07522, maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 193), mark0, mark193, template23, [
       (EN.Certificate.SharedKeys.v07510, maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 194), mark0, mark194, template23, [
       (EN.Certificate.SharedKeys.v07515, maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 196), mark0, mark196, template24, [
       (EN.Certificate.SharedKeys.v07564, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 197), mark0, mark197, template24, [
       (EN.Certificate.SharedKeys.v07570, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 199), mark0, mark199, template24, [
       (EN.Certificate.SharedKeys.v07588, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 200), mark0, mark200, template24, [
       (EN.Certificate.SharedKeys.v07577, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 201), mark0, mark201, template24, [
       (EN.Certificate.SharedKeys.v07581, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 203), mark0, mark203, template25, [
       (EN.Certificate.SharedKeys.v07648, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 204), mark0, mark204, template25, [
       (EN.Certificate.SharedKeys.v07654, maskMove72)]⟩] (by checked_rfl)

end Representatives0096

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives0128


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 206), mark0, mark206, template25, [
      (EN.Certificate.SharedKeys.v07631, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 207), mark0, mark207, template25, [
       (EN.Certificate.SharedKeys.v07672, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 208), mark0, mark208, template25, [
       (EN.Certificate.SharedKeys.v07661, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 209), mark0, mark209, template25, [
       (EN.Certificate.SharedKeys.v07665, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 211), mark0, mark211, template26, [
       (EN.Certificate.SharedKeys.v07822, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 212), mark0, mark212, template26, [
       (EN.Certificate.SharedKeys.v07828, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 214), mark0, mark214, template26, [
       (EN.Certificate.SharedKeys.v07835, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 215), mark0, mark215, template26, [
       (EN.Certificate.SharedKeys.v07730, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 216), mark0, mark216, template26, [
       (EN.Certificate.SharedKeys.v07762, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 217), mark0, mark217, template26, [
       (EN.Certificate.SharedKeys.v07794, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 219), mark0, mark219, template27, [
       (EN.Certificate.SharedKeys.v08022, maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 220), mark0, mark220, template27, [
       (EN.Certificate.SharedKeys.v08028, maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 222), mark0, mark222, template27, [
       (EN.Certificate.SharedKeys.v07892, maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 223), mark0, mark223, template27, [
       (EN.Certificate.SharedKeys.v08035, maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 224), mark0, mark224, template27, [
       (EN.Certificate.SharedKeys.v07930, maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 225), mark0, mark225, template27, [
       (EN.Certificate.SharedKeys.v07962, maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 226), mark0, mark226, template27, [
       (EN.Certificate.SharedKeys.v07994, maskMove78)]⟩,
     ⟨(blockIndex 1), (blockIndex 1), mark1, mark1, template0, [
       (EN.Certificate.SharedKeys.v00802, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 2), mark1, mark2, template0, [
       (EN.Certificate.SharedKeys.v00823, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 3), mark1, mark3, template0, [
       (EN.Certificate.SharedKeys.v00839, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 4), mark1, mark4, template1, [
       (EN.Certificate.SharedKeys.v00780, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 5), mark1, mark5, template2, [
       (EN.Certificate.SharedKeys.v03800, maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 6), mark1, mark6, template1, [
       (EN.Certificate.SharedKeys.v00817, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 7), mark1, mark7, template2, [
       (EN.Certificate.SharedKeys.v03811, maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 8), mark1, mark8, template1, [
       (EN.Certificate.SharedKeys.v00834, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 9), mark1, mark9, template2, [
       (EN.Certificate.SharedKeys.v03817, maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 10), mark1, mark10, template2, [
       (EN.Certificate.SharedKeys.v03817, maskMove3)]⟩,
     ⟨(blockIndex 1), (blockIndex 11), mark1, mark11, template1, [
       (EN.Certificate.SharedKeys.v00854, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 12), mark1, mark12, template2, [
       (EN.Certificate.SharedKeys.v03823, maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 13), mark1, mark13, template3, [
       (EN.Certificate.SharedKeys.v00775, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 14), mark1, mark14, template4, [
       (EN.Certificate.SharedKeys.v03876, maskMove8)]⟩,
     ⟨(blockIndex 1), (blockIndex 15), mark1, mark15, template3, [
       (EN.Certificate.SharedKeys.v00812, maskMove0)]⟩] (by checked_rfl)

end Representatives0128

namespace Representatives0160


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 16), mark1, mark16, template4, [
      (EN.Certificate.SharedKeys.v03882, maskMove8)]⟩,
     ⟨(blockIndex 1), (blockIndex 17), mark1, mark17, template3, [
       (EN.Certificate.SharedKeys.v00830, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 18), mark1, mark18, template4, [
       (EN.Certificate.SharedKeys.v03888, maskMove8)]⟩,
     ⟨(blockIndex 1), (blockIndex 19), mark1, mark19, template3, [
       (EN.Certificate.SharedKeys.v00849, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 20), mark1, mark20, template4, [
       (EN.Certificate.SharedKeys.v03893, maskMove8)]⟩,
     ⟨(blockIndex 1), (blockIndex 21), mark1, mark21, template4, [
       (EN.Certificate.SharedKeys.v03893, maskMove10)]⟩,
     ⟨(blockIndex 1), (blockIndex 22), mark1, mark22, template5, [
       (EN.Certificate.SharedKeys.v03979, maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 23), mark1, mark23, template5, [
       (EN.Certificate.SharedKeys.v04023, maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 24), mark1, mark24, template5, [
       (EN.Certificate.SharedKeys.v04030, maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 25), mark1, mark25, template5, [
       (EN.Certificate.SharedKeys.v04004, maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 26), mark1, mark26, template5, [
       (EN.Certificate.SharedKeys.v04043, maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 27), mark1, mark27, template5, [
       (EN.Certificate.SharedKeys.v04036, maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 28), mark1, mark28, template6, [
       (EN.Certificate.SharedKeys.v00771, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 29), mark1, mark29, template7, [
       (EN.Certificate.SharedKeys.v03903, maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 30), mark1, mark30, template6, [
       (EN.Certificate.SharedKeys.v00808, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 31), mark1, mark31, template7, [
       (EN.Certificate.SharedKeys.v03922, maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 32), mark1, mark32, template6, [
       (EN.Certificate.SharedKeys.v00827, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 33), mark1, mark33, template7, [
       (EN.Certificate.SharedKeys.v03929, maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 34), mark1, mark34, template6, [
       (EN.Certificate.SharedKeys.v00845, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 35), mark1, mark35, template7, [
       (EN.Certificate.SharedKeys.v03935, maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 36), mark1, mark36, template7, [
       (EN.Certificate.SharedKeys.v03942, maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 37), mark1, mark37, template8, [
       (EN.Certificate.SharedKeys.v04079, maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 38), mark1, mark38, template8, [
       (EN.Certificate.SharedKeys.v04098, maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 39), mark1, mark39, template8, [
       (EN.Certificate.SharedKeys.v04104, maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 40), mark1, mark40, template8, [
       (EN.Certificate.SharedKeys.v04079, maskMove22)]⟩,
     ⟨(blockIndex 1), (blockIndex 41), mark1, mark41, template8, [
       (EN.Certificate.SharedKeys.v04109, maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 42), mark1, mark42, template8, [
       (EN.Certificate.SharedKeys.v04109, maskMove22)]⟩,
     ⟨(blockIndex 1), (blockIndex 43), mark1, mark43, template9, [
       (EN.Certificate.SharedKeys.v04497, maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 44), mark1, mark44, template9, [
       (EN.Certificate.SharedKeys.v04514, maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 45), mark1, mark45, template9, [
       (EN.Certificate.SharedKeys.v04520, maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 46), mark1, mark46, template9, [
       (EN.Certificate.SharedKeys.v04525, maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 47), mark1, mark47, template9, [
       (EN.Certificate.SharedKeys.v04525, maskMove26)]⟩] (by checked_rfl)

end Representatives0160

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives0192


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 48), mark1, mark48, template9, [
      (EN.Certificate.SharedKeys.v04532, maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 49), mark1, mark49, template10, [
       (EN.Certificate.SharedKeys.v04571, maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 50), mark1, mark50, template10, [
       (EN.Certificate.SharedKeys.v04596, maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 51), mark1, mark51, template10, [
       (EN.Certificate.SharedKeys.v04602, maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 52), mark1, mark52, template10, [
       (EN.Certificate.SharedKeys.v04571, maskMove30)]⟩,
     ⟨(blockIndex 1), (blockIndex 53), mark1, mark53, template10, [
       (EN.Certificate.SharedKeys.v04613, maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 54), mark1, mark54, template10, [
       (EN.Certificate.SharedKeys.v04607, maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 55), mark1, mark55, template10, [
       (EN.Certificate.SharedKeys.v04613, maskMove30)]⟩,
     ⟨(blockIndex 1), (blockIndex 56), mark1, mark56, template11, [
       (EN.Certificate.SharedKeys.v00768, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 57), mark1, mark57, template12, [
       (EN.Certificate.SharedKeys.v04701, maskMove32)]⟩,
     ⟨(blockIndex 1), (blockIndex 58), mark1, mark58, template11, [
       (EN.Certificate.SharedKeys.v00805, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 59), mark1, mark59, template12, [
       (EN.Certificate.SharedKeys.v04694, maskMove33)]⟩,
     ⟨(blockIndex 1), (blockIndex 60), mark1, mark60, template11, [
       (EN.Certificate.SharedKeys.v00824, maskMove1)]⟩,
     ⟨(blockIndex 1), (blockIndex 61), mark1, mark61, template12, [
       (EN.Certificate.SharedKeys.v04706, maskMove33)]⟩,
     ⟨(blockIndex 1), (blockIndex 62), mark1, mark62, template11, [
       (EN.Certificate.SharedKeys.v00842, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 63), mark1, mark63, template12, [
       (EN.Certificate.SharedKeys.v04720, maskMove33)]⟩,
     ⟨(blockIndex 1), (blockIndex 64), mark1, mark64, template12, [
       (EN.Certificate.SharedKeys.v04713, maskMove33)]⟩,
     ⟨(blockIndex 1), (blockIndex 65), mark1, mark65, template13, [
       (EN.Certificate.SharedKeys.v04757, maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 66), mark1, mark66, template13, [
       (EN.Certificate.SharedKeys.v04782, maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 67), mark1, mark67, template13, [
       (EN.Certificate.SharedKeys.v04795, maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 68), mark1, mark68, template13, [
       (EN.Certificate.SharedKeys.v04789, maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 69), mark1, mark69, template13, [
       (EN.Certificate.SharedKeys.v04802, maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 70), mark1, mark70, template13, [
       (EN.Certificate.SharedKeys.v04809, maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 71), mark1, mark71, template14, [
       (EN.Certificate.SharedKeys.v04994, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 72), mark1, mark72, template14, [
       (EN.Certificate.SharedKeys.v05012, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 73), mark1, mark73, template14, [
       (EN.Certificate.SharedKeys.v05019, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 74), mark1, mark74, template14, [
       (EN.Certificate.SharedKeys.v05030, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 75), mark1, mark75, template14, [
       (EN.Certificate.SharedKeys.v05026, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 76), mark1, mark76, template14, [
       (EN.Certificate.SharedKeys.v05037, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 77), mark1, mark77, template15, [
       (EN.Certificate.SharedKeys.v05227, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 78), mark1, mark78, template15, [
       (EN.Certificate.SharedKeys.v05304, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 79), mark1, mark79, template15, [
       (EN.Certificate.SharedKeys.v05311, maskMove38)]⟩] (by checked_rfl)

end Representatives0192

namespace Representatives0224


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 80), mark1, mark80, template15, [
      (EN.Certificate.SharedKeys.v05269, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 81), mark1, mark81, template15, [
       (EN.Certificate.SharedKeys.v05325, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 82), mark1, mark82, template15, [
       (EN.Certificate.SharedKeys.v05318, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 83), mark1, mark83, template15, [
       (EN.Certificate.SharedKeys.v05332, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 84), mark1, mark84, template16, [
       (EN.Certificate.SharedKeys.v05416, maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 85), mark1, mark85, template16, [
       (EN.Certificate.SharedKeys.v05409, maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 86), mark1, mark86, template16, [
       (EN.Certificate.SharedKeys.v05421, maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 87), mark1, mark87, template16, [
       (EN.Certificate.SharedKeys.v05435, maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 88), mark1, mark88, template16, [
       (EN.Certificate.SharedKeys.v05428, maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 89), mark1, mark89, template16, [
       (EN.Certificate.SharedKeys.v05442, maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 90), mark1, mark90, template17, [
       (EN.Certificate.SharedKeys.v05546, maskMove41)]⟩,
     ⟨(blockIndex 1), (blockIndex 91), mark1, mark91, template17, [
       (EN.Certificate.SharedKeys.v05581, maskMove41)]⟩,
     ⟨(blockIndex 1), (blockIndex 92), mark1, mark92, template17, [
       (EN.Certificate.SharedKeys.v05588, maskMove41)]⟩,
     ⟨(blockIndex 1), (blockIndex 93), mark1, mark93, template17, [
       (EN.Certificate.SharedKeys.v05504, maskMove41)]⟩,
     ⟨(blockIndex 1), (blockIndex 94), mark1, mark94, template17, [
       (EN.Certificate.SharedKeys.v05609, maskMove41)]⟩,
     ⟨(blockIndex 1), (blockIndex 95), mark1, mark95, template17, [
       (EN.Certificate.SharedKeys.v05595, maskMove41)]⟩,
     ⟨(blockIndex 1), (blockIndex 96), mark1, mark96, template17, [
       (EN.Certificate.SharedKeys.v05602, maskMove41)]⟩,
     ⟨(blockIndex 1), (blockIndex 97), mark1, mark97, template18, [
       (EN.Certificate.SharedKeys.v06214, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 98), mark1, mark98, template18, [
       (EN.Certificate.SharedKeys.v06256, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 99), mark1, mark99, template18, [
       (EN.Certificate.SharedKeys.v06263, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 100), mark1, mark100, template18, [
       (EN.Certificate.SharedKeys.v06291, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 101), mark1, mark101, template18, [
       (EN.Certificate.SharedKeys.v06270, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 102), mark1, mark102, template18, [
       (EN.Certificate.SharedKeys.v06277, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 103), mark1, mark103, template18, [
       (EN.Certificate.SharedKeys.v06284, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 104), mark1, mark104, template19, [
       (EN.Certificate.SharedKeys.v06466, maskMove43)]⟩,
     ⟨(blockIndex 1), (blockIndex 105), mark1, mark105, template19, [
       (EN.Certificate.SharedKeys.v06508, maskMove43)]⟩,
     ⟨(blockIndex 1), (blockIndex 106), mark1, mark106, template19, [
       (EN.Certificate.SharedKeys.v06515, maskMove43)]⟩,
     ⟨(blockIndex 1), (blockIndex 107), mark1, mark107, template19, [
       (EN.Certificate.SharedKeys.v06417, maskMove43)]⟩,
     ⟨(blockIndex 1), (blockIndex 108), mark1, mark108, template19, [
       (EN.Certificate.SharedKeys.v06543, maskMove43)]⟩,
     ⟨(blockIndex 1), (blockIndex 109), mark1, mark109, template19, [
       (EN.Certificate.SharedKeys.v06522, maskMove43)]⟩,
     ⟨(blockIndex 1), (blockIndex 110), mark1, mark110, template19, [
       (EN.Certificate.SharedKeys.v06529, maskMove43)]⟩,
     ⟨(blockIndex 1), (blockIndex 111), mark1, mark111, template19, [
       (EN.Certificate.SharedKeys.v06536, maskMove43)]⟩] (by checked_rfl)

end Representatives0224

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives0256


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 112), mark1, mark112, template28, [
      (EN.Certificate.SharedKeys.v00766, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 113), mark1, mark113, template29, [
       (EN.Certificate.SharedKeys.v04706, maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 114), mark1, mark114, template28, [
       (EN.Certificate.SharedKeys.v00803, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 115), mark1, mark115, template29, [
       (EN.Certificate.SharedKeys.v04727, maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 116), mark1, mark116, template28, [
       (EN.Certificate.SharedKeys.v00824, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 117), mark1, mark117, template29, [
       (EN.Certificate.SharedKeys.v04706, maskMove45)]⟩,
     ⟨(blockIndex 1), (blockIndex 118), mark1, mark118, template28, [
       (EN.Certificate.SharedKeys.v00840, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 119), mark1, mark119, template29, [
       (EN.Certificate.SharedKeys.v04732, maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 120), mark1, mark120, template29, [
       (EN.Certificate.SharedKeys.v04732, maskMove45)]⟩,
     ⟨(blockIndex 1), (blockIndex 121), mark1, mark121, template30, [
       (EN.Certificate.SharedKeys.v04764, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 122), mark1, mark122, template30, [
       (EN.Certificate.SharedKeys.v04816, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 123), mark1, mark123, template30, [
       (EN.Certificate.SharedKeys.v04795, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 124), mark1, mark124, template30, [
       (EN.Certificate.SharedKeys.v04795, maskMove47)]⟩,
     ⟨(blockIndex 1), (blockIndex 125), mark1, mark125, template30, [
       (EN.Certificate.SharedKeys.v04822, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 126), mark1, mark126, template30, [
       (EN.Certificate.SharedKeys.v04828, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 127), mark1, mark127, template31, [
       (EN.Certificate.SharedKeys.v05001, maskMove48)]⟩,
     ⟨(blockIndex 1), (blockIndex 128), mark1, mark128, template31, [
       (EN.Certificate.SharedKeys.v05044, maskMove48)]⟩,
     ⟨(blockIndex 1), (blockIndex 129), mark1, mark129, template31, [
       (EN.Certificate.SharedKeys.v05019, maskMove48)]⟩,
     ⟨(blockIndex 1), (blockIndex 130), mark1, mark130, template31, [
       (EN.Certificate.SharedKeys.v05051, maskMove48)]⟩,
     ⟨(blockIndex 1), (blockIndex 131), mark1, mark131, template31, [
       (EN.Certificate.SharedKeys.v05030, maskMove49)]⟩,
     ⟨(blockIndex 1), (blockIndex 132), mark1, mark132, template31, [
       (EN.Certificate.SharedKeys.v05055, maskMove48)]⟩,
     ⟨(blockIndex 1), (blockIndex 133), mark1, mark133, template32, [
       (EN.Certificate.SharedKeys.v05234, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 134), mark1, mark134, template32, [
       (EN.Certificate.SharedKeys.v05339, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 135), mark1, mark135, template32, [
       (EN.Certificate.SharedKeys.v05311, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 136), mark1, mark136, template32, [
       (EN.Certificate.SharedKeys.v05276, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 137), mark1, mark137, template32, [
       (EN.Certificate.SharedKeys.v05353, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 138), mark1, mark138, template32, [
       (EN.Certificate.SharedKeys.v05346, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 139), mark1, mark139, template32, [
       (EN.Certificate.SharedKeys.v05360, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 140), mark1, mark140, template33, [
       (EN.Certificate.SharedKeys.v05421, maskMove51)]⟩,
     ⟨(blockIndex 1), (blockIndex 141), mark1, mark141, template33, [
       (EN.Certificate.SharedKeys.v05449, maskMove52)]⟩,
     ⟨(blockIndex 1), (blockIndex 142), mark1, mark142, template33, [
       (EN.Certificate.SharedKeys.v05421, maskMove52)]⟩,
     ⟨(blockIndex 1), (blockIndex 143), mark1, mark143, template33, [
       (EN.Certificate.SharedKeys.v05459, maskMove52)]⟩] (by checked_rfl)

end Representatives0256

namespace Representatives0288


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 144), mark1, mark144, template33, [
      (EN.Certificate.SharedKeys.v05454, maskMove52)]⟩,
     ⟨(blockIndex 1), (blockIndex 145), mark1, mark145, template33, [
       (EN.Certificate.SharedKeys.v05459, maskMove51)]⟩,
     ⟨(blockIndex 1), (blockIndex 146), mark1, mark146, template34, [
       (EN.Certificate.SharedKeys.v05553, maskMove53)]⟩,
     ⟨(blockIndex 1), (blockIndex 147), mark1, mark147, template34, [
       (EN.Certificate.SharedKeys.v05616, maskMove53)]⟩,
     ⟨(blockIndex 1), (blockIndex 148), mark1, mark148, template34, [
       (EN.Certificate.SharedKeys.v05588, maskMove53)]⟩,
     ⟨(blockIndex 1), (blockIndex 149), mark1, mark149, template34, [
       (EN.Certificate.SharedKeys.v05511, maskMove53)]⟩,
     ⟨(blockIndex 1), (blockIndex 150), mark1, mark150, template34, [
       (EN.Certificate.SharedKeys.v05637, maskMove53)]⟩,
     ⟨(blockIndex 1), (blockIndex 151), mark1, mark151, template34, [
       (EN.Certificate.SharedKeys.v05623, maskMove53)]⟩,
     ⟨(blockIndex 1), (blockIndex 152), mark1, mark152, template34, [
       (EN.Certificate.SharedKeys.v05630, maskMove53)]⟩,
     ⟨(blockIndex 1), (blockIndex 153), mark1, mark153, template35, [
       (EN.Certificate.SharedKeys.v06221, maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 154), mark1, mark154, template35, [
       (EN.Certificate.SharedKeys.v06298, maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 155), mark1, mark155, template35, [
       (EN.Certificate.SharedKeys.v06263, maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 156), mark1, mark156, template35, [
       (EN.Certificate.SharedKeys.v06326, maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 157), mark1, mark157, template35, [
       (EN.Certificate.SharedKeys.v06305, maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 158), mark1, mark158, template35, [
       (EN.Certificate.SharedKeys.v06312, maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 159), mark1, mark159, template35, [
       (EN.Certificate.SharedKeys.v06319, maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 160), mark1, mark160, template36, [
       (EN.Certificate.SharedKeys.v06473, maskMove55)]⟩,
     ⟨(blockIndex 1), (blockIndex 161), mark1, mark161, template36, [
       (EN.Certificate.SharedKeys.v06550, maskMove55)]⟩,
     ⟨(blockIndex 1), (blockIndex 162), mark1, mark162, template36, [
       (EN.Certificate.SharedKeys.v06515, maskMove55)]⟩,
     ⟨(blockIndex 1), (blockIndex 163), mark1, mark163, template36, [
       (EN.Certificate.SharedKeys.v06424, maskMove55)]⟩,
     ⟨(blockIndex 1), (blockIndex 164), mark1, mark164, template36, [
       (EN.Certificate.SharedKeys.v06578, maskMove55)]⟩,
     ⟨(blockIndex 1), (blockIndex 165), mark1, mark165, template36, [
       (EN.Certificate.SharedKeys.v06557, maskMove55)]⟩,
     ⟨(blockIndex 1), (blockIndex 166), mark1, mark166, template36, [
       (EN.Certificate.SharedKeys.v06564, maskMove55)]⟩,
     ⟨(blockIndex 1), (blockIndex 167), mark1, mark167, template36, [
       (EN.Certificate.SharedKeys.v06571, maskMove55)]⟩,
     ⟨(blockIndex 1), (blockIndex 168), mark1, mark168, template20, [
       (EN.Certificate.SharedKeys.v07017, maskMove56)]⟩,
     ⟨(blockIndex 1), (blockIndex 169), mark1, mark169, template20, [
       (EN.Certificate.SharedKeys.v07037, maskMove56)]⟩,
     ⟨(blockIndex 1), (blockIndex 170), mark1, mark170, template20, [
       (EN.Certificate.SharedKeys.v07044, maskMove56)]⟩,
     ⟨(blockIndex 1), (blockIndex 171), mark1, mark171, template20, [
       (EN.Certificate.SharedKeys.v07064, maskMove56)]⟩,
     ⟨(blockIndex 1), (blockIndex 172), mark1, mark172, template20, [
       (EN.Certificate.SharedKeys.v07050, maskMove56)]⟩,
     ⟨(blockIndex 1), (blockIndex 173), mark1, mark173, template20, [
       (EN.Certificate.SharedKeys.v07057, maskMove56)]⟩,
     ⟨(blockIndex 1), (blockIndex 174), mark1, mark174, template21, [
       (EN.Certificate.SharedKeys.v07135, maskMove58)]⟩,
     ⟨(blockIndex 1), (blockIndex 175), mark1, mark175, template21, [
       (EN.Certificate.SharedKeys.v07155, maskMove58)]⟩] (by checked_rfl)

end Representatives0288

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives0320


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 176), mark1, mark176, template21, [
      (EN.Certificate.SharedKeys.v07162, maskMove58)]⟩,
     ⟨(blockIndex 1), (blockIndex 177), mark1, mark177, template21, [
       (EN.Certificate.SharedKeys.v07109, maskMove58)]⟩,
     ⟨(blockIndex 1), (blockIndex 178), mark1, mark178, template21, [
       (EN.Certificate.SharedKeys.v07182, maskMove58)]⟩,
     ⟨(blockIndex 1), (blockIndex 179), mark1, mark179, template21, [
       (EN.Certificate.SharedKeys.v07168, maskMove58)]⟩,
     ⟨(blockIndex 1), (blockIndex 180), mark1, mark180, template21, [
       (EN.Certificate.SharedKeys.v07175, maskMove58)]⟩,
     ⟨(blockIndex 1), (blockIndex 181), mark1, mark181, template22, [
       (EN.Certificate.SharedKeys.v07413, maskMove60)]⟩,
     ⟨(blockIndex 1), (blockIndex 182), mark1, mark182, template22, [
       (EN.Certificate.SharedKeys.v07438, maskMove60)]⟩,
     ⟨(blockIndex 1), (blockIndex 183), mark1, mark183, template22, [
       (EN.Certificate.SharedKeys.v07445, maskMove60)]⟩,
     ⟨(blockIndex 1), (blockIndex 184), mark1, mark184, template22, [
       (EN.Certificate.SharedKeys.v07462, maskMove60)]⟩,
     ⟨(blockIndex 1), (blockIndex 185), mark1, mark185, template22, [
       (EN.Certificate.SharedKeys.v07425, maskMove62)]⟩,
     ⟨(blockIndex 1), (blockIndex 186), mark1, mark186, template22, [
       (EN.Certificate.SharedKeys.v07451, maskMove60)]⟩,
     ⟨(blockIndex 1), (blockIndex 187), mark1, mark187, template22, [
       (EN.Certificate.SharedKeys.v07457, maskMove60)]⟩,
     ⟨(blockIndex 1), (blockIndex 188), mark1, mark188, template23, [
       (EN.Certificate.SharedKeys.v07503, maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 189), mark1, mark189, template23, [
       (EN.Certificate.SharedKeys.v07528, maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 190), mark1, mark190, template23, [
       (EN.Certificate.SharedKeys.v07535, maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 191), mark1, mark191, template23, [
       (EN.Certificate.SharedKeys.v07485, maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 192), mark1, mark192, template23, [
       (EN.Certificate.SharedKeys.v07552, maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 193), mark1, mark193, template23, [
       (EN.Certificate.SharedKeys.v07515, maskMove66)]⟩,
     ⟨(blockIndex 1), (blockIndex 194), mark1, mark194, template23, [
       (EN.Certificate.SharedKeys.v07541, maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 195), mark1, mark195, template23, [
       (EN.Certificate.SharedKeys.v07547, maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 196), mark1, mark196, template24, [
       (EN.Certificate.SharedKeys.v07570, maskMove68)]⟩,
     ⟨(blockIndex 1), (blockIndex 197), mark1, mark197, template24, [
       (EN.Certificate.SharedKeys.v07594, maskMove68)]⟩,
     ⟨(blockIndex 1), (blockIndex 198), mark1, mark198, template24, [
       (EN.Certificate.SharedKeys.v07601, maskMove68)]⟩,
     ⟨(blockIndex 1), (blockIndex 199), mark1, mark199, template24, [
       (EN.Certificate.SharedKeys.v07616, maskMove68)]⟩,
     ⟨(blockIndex 1), (blockIndex 200), mark1, mark200, template24, [
       (EN.Certificate.SharedKeys.v07581, maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 201), mark1, mark201, template24, [
       (EN.Certificate.SharedKeys.v07607, maskMove68)]⟩,
     ⟨(blockIndex 1), (blockIndex 202), mark1, mark202, template24, [
       (EN.Certificate.SharedKeys.v07612, maskMove68)]⟩,
     ⟨(blockIndex 1), (blockIndex 203), mark1, mark203, template25, [
       (EN.Certificate.SharedKeys.v07654, maskMove72)]⟩,
     ⟨(blockIndex 1), (blockIndex 204), mark1, mark204, template25, [
       (EN.Certificate.SharedKeys.v07678, maskMove72)]⟩,
     ⟨(blockIndex 1), (blockIndex 205), mark1, mark205, template25, [
       (EN.Certificate.SharedKeys.v07685, maskMove72)]⟩,
     ⟨(blockIndex 1), (blockIndex 206), mark1, mark206, template25, [
       (EN.Certificate.SharedKeys.v07637, maskMove72)]⟩,
     ⟨(blockIndex 1), (blockIndex 207), mark1, mark207, template25, [
       (EN.Certificate.SharedKeys.v07700, maskMove72)]⟩] (by checked_rfl)

end Representatives0320

namespace Representatives0352


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 208), mark1, mark208, template25, [
      (EN.Certificate.SharedKeys.v07665, maskMove74)]⟩,
     ⟨(blockIndex 1), (blockIndex 209), mark1, mark209, template25, [
       (EN.Certificate.SharedKeys.v07691, maskMove72)]⟩,
     ⟨(blockIndex 1), (blockIndex 210), mark1, mark210, template25, [
       (EN.Certificate.SharedKeys.v07696, maskMove72)]⟩,
     ⟨(blockIndex 1), (blockIndex 211), mark1, mark211, template26, [
       (EN.Certificate.SharedKeys.v07828, maskMove76)]⟩,
     ⟨(blockIndex 1), (blockIndex 212), mark1, mark212, template26, [
       (EN.Certificate.SharedKeys.v07841, maskMove76)]⟩,
     ⟨(blockIndex 1), (blockIndex 213), mark1, mark213, template26, [
       (EN.Certificate.SharedKeys.v07848, maskMove76)]⟩,
     ⟨(blockIndex 1), (blockIndex 214), mark1, mark214, template26, [
       (EN.Certificate.SharedKeys.v07854, maskMove76)]⟩,
     ⟨(blockIndex 1), (blockIndex 215), mark1, mark215, template26, [
       (EN.Certificate.SharedKeys.v07736, maskMove76)]⟩,
     ⟨(blockIndex 1), (blockIndex 216), mark1, mark216, template26, [
       (EN.Certificate.SharedKeys.v07768, maskMove76)]⟩,
     ⟨(blockIndex 1), (blockIndex 217), mark1, mark217, template26, [
       (EN.Certificate.SharedKeys.v07801, maskMove76)]⟩,
     ⟨(blockIndex 1), (blockIndex 218), mark1, mark218, template26, [
       (EN.Certificate.SharedKeys.v07808, maskMove77)]⟩,
     ⟨(blockIndex 1), (blockIndex 219), mark1, mark219, template27, [
       (EN.Certificate.SharedKeys.v08028, maskMove78)]⟩,
     ⟨(blockIndex 1), (blockIndex 220), mark1, mark220, template27, [
       (EN.Certificate.SharedKeys.v08041, maskMove78)]⟩,
     ⟨(blockIndex 1), (blockIndex 221), mark1, mark221, template27, [
       (EN.Certificate.SharedKeys.v08048, maskMove78)]⟩,
     ⟨(blockIndex 1), (blockIndex 222), mark1, mark222, template27, [
       (EN.Certificate.SharedKeys.v07898, maskMove78)]⟩,
     ⟨(blockIndex 1), (blockIndex 223), mark1, mark223, template27, [
       (EN.Certificate.SharedKeys.v08054, maskMove78)]⟩,
     ⟨(blockIndex 1), (blockIndex 224), mark1, mark224, template27, [
       (EN.Certificate.SharedKeys.v07936, maskMove78)]⟩,
     ⟨(blockIndex 1), (blockIndex 225), mark1, mark225, template27, [
       (EN.Certificate.SharedKeys.v07968, maskMove78)]⟩,
     ⟨(blockIndex 1), (blockIndex 226), mark1, mark226, template27, [
       (EN.Certificate.SharedKeys.v08001, maskMove78)]⟩,
     ⟨(blockIndex 1), (blockIndex 227), mark1, mark227, template27, [
       (EN.Certificate.SharedKeys.v08008, maskMove79)]⟩,
     ⟨(blockIndex 3), (blockIndex 3), mark3, mark3, template0, [
       (EN.Certificate.SharedKeys.v00860, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 4), mark3, mark4, template1, [
       (EN.Certificate.SharedKeys.v00797, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 5), mark3, mark5, template2, [
       (EN.Certificate.SharedKeys.v03806, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 6), mark3, mark6, template1, [
       (EN.Certificate.SharedKeys.v00854, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 7), mark3, mark7, template2, [
       (EN.Certificate.SharedKeys.v03823, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 10), mark3, mark10, template2, [
       (EN.Certificate.SharedKeys.v03823, maskMove5)]⟩,
     ⟨(blockIndex 3), (blockIndex 11), mark3, mark11, template1, [
       (EN.Certificate.SharedKeys.v00871, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 12), mark3, mark12, template2, [
       (EN.Certificate.SharedKeys.v03829, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 13), mark3, mark13, template3, [
       (EN.Certificate.SharedKeys.v00793, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 14), mark3, mark14, template4, [
       (EN.Certificate.SharedKeys.v03876, maskMove12)]⟩,
     ⟨(blockIndex 3), (blockIndex 15), mark3, mark15, template3, [
       (EN.Certificate.SharedKeys.v00849, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 16), mark3, mark16, template4, [
       (EN.Certificate.SharedKeys.v03893, maskMove8)]⟩] (by checked_rfl)

end Representatives0352

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives0384


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 19), mark3, mark19, template3, [
      (EN.Certificate.SharedKeys.v00867, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 20), mark3, mark20, template4, [
       (EN.Certificate.SharedKeys.v03882, maskMove12)]⟩,
     ⟨(blockIndex 3), (blockIndex 21), mark3, mark21, template4, [
       (EN.Certificate.SharedKeys.v03888, maskMove12)]⟩,
     ⟨(blockIndex 3), (blockIndex 22), mark3, mark22, template5, [
       (EN.Certificate.SharedKeys.v03992, maskMove16)]⟩,
     ⟨(blockIndex 3), (blockIndex 23), mark3, mark23, template5, [
       (EN.Certificate.SharedKeys.v04043, maskMove16)]⟩,
     ⟨(blockIndex 3), (blockIndex 25), mark3, mark25, template5, [
       (EN.Certificate.SharedKeys.v04017, maskMove16)]⟩,
     ⟨(blockIndex 3), (blockIndex 26), mark3, mark26, template5, [
       (EN.Certificate.SharedKeys.v04062, maskMove16)]⟩,
     ⟨(blockIndex 3), (blockIndex 27), mark3, mark27, template5, [
       (EN.Certificate.SharedKeys.v04056, maskMove16)]⟩,
     ⟨(blockIndex 3), (blockIndex 28), mark3, mark28, template6, [
       (EN.Certificate.SharedKeys.v00790, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 29), mark3, mark29, template7, [
       (EN.Certificate.SharedKeys.v03910, maskMove18)]⟩,
     ⟨(blockIndex 3), (blockIndex 30), mark3, mark30, template6, [
       (EN.Certificate.SharedKeys.v00845, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 31), mark3, mark31, template7, [
       (EN.Certificate.SharedKeys.v03935, maskMove18)]⟩,
     ⟨(blockIndex 3), (blockIndex 34), mark3, mark34, template6, [
       (EN.Certificate.SharedKeys.v00864, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 35), mark3, mark35, template7, [
       (EN.Certificate.SharedKeys.v03949, maskMove18)]⟩,
     ⟨(blockIndex 3), (blockIndex 36), mark3, mark36, template7, [
       (EN.Certificate.SharedKeys.v03955, maskMove18)]⟩,
     ⟨(blockIndex 3), (blockIndex 37), mark3, mark37, template8, [
       (EN.Certificate.SharedKeys.v04086, maskMove20)]⟩,
     ⟨(blockIndex 3), (blockIndex 38), mark3, mark38, template8, [
       (EN.Certificate.SharedKeys.v04109, maskMove20)]⟩,
     ⟨(blockIndex 3), (blockIndex 40), mark3, mark40, template8, [
       (EN.Certificate.SharedKeys.v04092, maskMove22)]⟩,
     ⟨(blockIndex 3), (blockIndex 41), mark3, mark41, template8, [
       (EN.Certificate.SharedKeys.v04116, maskMove20)]⟩,
     ⟨(blockIndex 3), (blockIndex 42), mark3, mark42, template8, [
       (EN.Certificate.SharedKeys.v04122, maskMove20)]⟩,
     ⟨(blockIndex 3), (blockIndex 43), mark3, mark43, template9, [
       (EN.Certificate.SharedKeys.v04503, maskMove24)]⟩,
     ⟨(blockIndex 3), (blockIndex 44), mark3, mark44, template9, [
       (EN.Certificate.SharedKeys.v04525, maskMove24)]⟩,
     ⟨(blockIndex 3), (blockIndex 46), mark3, mark46, template9, [
       (EN.Certificate.SharedKeys.v04538, maskMove24)]⟩,
     ⟨(blockIndex 3), (blockIndex 47), mark3, mark47, template9, [
       (EN.Certificate.SharedKeys.v04544, maskMove24)]⟩,
     ⟨(blockIndex 3), (blockIndex 48), mark3, mark48, template9, [
       (EN.Certificate.SharedKeys.v04549, maskMove24)]⟩,
     ⟨(blockIndex 3), (blockIndex 49), mark3, mark49, template10, [
       (EN.Certificate.SharedKeys.v04584, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 50), mark3, mark50, template10, [
       (EN.Certificate.SharedKeys.v04613, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 52), mark3, mark52, template10, [
       (EN.Certificate.SharedKeys.v04590, maskMove30)]⟩,
     ⟨(blockIndex 3), (blockIndex 53), mark3, mark53, template10, [
       (EN.Certificate.SharedKeys.v04631, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 54), mark3, mark54, template10, [
       (EN.Certificate.SharedKeys.v04625, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 55), mark3, mark55, template10, [
       (EN.Certificate.SharedKeys.v04637, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 56), mark3, mark56, template11, [
       (EN.Certificate.SharedKeys.v00787, maskMove1)]⟩] (by checked_rfl)

end Representatives0384

namespace Representatives0416


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 57), mark3, mark57, template12, [
      (EN.Certificate.SharedKeys.v04713, maskMove32)]⟩,
     ⟨(blockIndex 3), (blockIndex 58), mark3, mark58, template11, [
       (EN.Certificate.SharedKeys.v00842, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 59), mark3, mark59, template12, [
       (EN.Certificate.SharedKeys.v04720, maskMove33)]⟩,
     ⟨(blockIndex 3), (blockIndex 60), mark3, mark60, template11, [
       (EN.Certificate.SharedKeys.v00840, maskMove1)]⟩,
     ⟨(blockIndex 3), (blockIndex 61), mark3, mark61, template12, [
       (EN.Certificate.SharedKeys.v04732, maskMove32)]⟩,
     ⟨(blockIndex 3), (blockIndex 62), mark3, mark62, template11, [
       (EN.Certificate.SharedKeys.v00861, maskMove1)]⟩,
     ⟨(blockIndex 3), (blockIndex 63), mark3, mark63, template12, [
       (EN.Certificate.SharedKeys.v04739, maskMove32)]⟩,
     ⟨(blockIndex 3), (blockIndex 64), mark3, mark64, template12, [
       (EN.Certificate.SharedKeys.v04746, maskMove32)]⟩,
     ⟨(blockIndex 3), (blockIndex 65), mark3, mark65, template13, [
       (EN.Certificate.SharedKeys.v04770, maskMove34)]⟩,
     ⟨(blockIndex 3), (blockIndex 66), mark3, mark66, template13, [
       (EN.Certificate.SharedKeys.v04802, maskMove34)]⟩,
     ⟨(blockIndex 3), (blockIndex 67), mark3, mark67, template13, [
       (EN.Certificate.SharedKeys.v04822, maskMove34)]⟩,
     ⟨(blockIndex 3), (blockIndex 68), mark3, mark68, template13, [
       (EN.Certificate.SharedKeys.v04802, maskMove35)]⟩,
     ⟨(blockIndex 3), (blockIndex 69), mark3, mark69, template13, [
       (EN.Certificate.SharedKeys.v04834, maskMove34)]⟩,
     ⟨(blockIndex 3), (blockIndex 70), mark3, mark70, template13, [
       (EN.Certificate.SharedKeys.v04840, maskMove34)]⟩,
     ⟨(blockIndex 3), (blockIndex 71), mark3, mark71, template14, [
       (EN.Certificate.SharedKeys.v05001, maskMove37)]⟩,
     ⟨(blockIndex 3), (blockIndex 72), mark3, mark72, template14, [
       (EN.Certificate.SharedKeys.v05030, maskMove36)]⟩,
     ⟨(blockIndex 3), (blockIndex 73), mark3, mark73, template14, [
       (EN.Certificate.SharedKeys.v05051, maskMove36)]⟩,
     ⟨(blockIndex 3), (blockIndex 74), mark3, mark74, template14, [
       (EN.Certificate.SharedKeys.v05044, maskMove37)]⟩,
     ⟨(blockIndex 3), (blockIndex 75), mark3, mark75, template14, [
       (EN.Certificate.SharedKeys.v05019, maskMove37)]⟩,
     ⟨(blockIndex 3), (blockIndex 76), mark3, mark76, template14, [
       (EN.Certificate.SharedKeys.v05055, maskMove37)]⟩,
     ⟨(blockIndex 3), (blockIndex 77), mark3, mark77, template15, [
       (EN.Certificate.SharedKeys.v05248, maskMove38)]⟩,
     ⟨(blockIndex 3), (blockIndex 78), mark3, mark78, template15, [
       (EN.Certificate.SharedKeys.v05325, maskMove38)]⟩,
     ⟨(blockIndex 3), (blockIndex 79), mark3, mark79, template15, [
       (EN.Certificate.SharedKeys.v05353, maskMove38)]⟩,
     ⟨(blockIndex 3), (blockIndex 80), mark3, mark80, template15, [
       (EN.Certificate.SharedKeys.v05290, maskMove38)]⟩,
     ⟨(blockIndex 3), (blockIndex 81), mark3, mark81, template15, [
       (EN.Certificate.SharedKeys.v05388, maskMove38)]⟩,
     ⟨(blockIndex 3), (blockIndex 82), mark3, mark82, template15, [
       (EN.Certificate.SharedKeys.v05374, maskMove38)]⟩,
     ⟨(blockIndex 3), (blockIndex 83), mark3, mark83, template15, [
       (EN.Certificate.SharedKeys.v05395, maskMove38)]⟩,
     ⟨(blockIndex 3), (blockIndex 84), mark3, mark84, template16, [
       (EN.Certificate.SharedKeys.v05442, maskMove39)]⟩,
     ⟨(blockIndex 3), (blockIndex 85), mark3, mark85, template16, [
       (EN.Certificate.SharedKeys.v05435, maskMove40)]⟩,
     ⟨(blockIndex 3), (blockIndex 86), mark3, mark86, template16, [
       (EN.Certificate.SharedKeys.v05459, maskMove40)]⟩,
     ⟨(blockIndex 3), (blockIndex 87), mark3, mark87, template16, [
       (EN.Certificate.SharedKeys.v05478, maskMove40)]⟩,
     ⟨(blockIndex 3), (blockIndex 88), mark3, mark88, template16, [
       (EN.Certificate.SharedKeys.v05471, maskMove40)]⟩] (by checked_rfl)

end Representatives0416

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives0448


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 89), mark3, mark89, template16, [
      (EN.Certificate.SharedKeys.v05485, maskMove40)]⟩,
     ⟨(blockIndex 3), (blockIndex 90), mark3, mark90, template17, [
       (EN.Certificate.SharedKeys.v05574, maskMove41)]⟩,
     ⟨(blockIndex 3), (blockIndex 91), mark3, mark91, template17, [
       (EN.Certificate.SharedKeys.v05609, maskMove41)]⟩,
     ⟨(blockIndex 3), (blockIndex 92), mark3, mark92, template17, [
       (EN.Certificate.SharedKeys.v05637, maskMove41)]⟩,
     ⟨(blockIndex 3), (blockIndex 93), mark3, mark93, template17, [
       (EN.Certificate.SharedKeys.v05532, maskMove41)]⟩,
     ⟨(blockIndex 3), (blockIndex 94), mark3, mark94, template17, [
       (EN.Certificate.SharedKeys.v05679, maskMove41)]⟩,
     ⟨(blockIndex 3), (blockIndex 95), mark3, mark95, template17, [
       (EN.Certificate.SharedKeys.v05658, maskMove41)]⟩,
     ⟨(blockIndex 3), (blockIndex 96), mark3, mark96, template17, [
       (EN.Certificate.SharedKeys.v05672, maskMove41)]⟩,
     ⟨(blockIndex 3), (blockIndex 97), mark3, mark97, template18, [
       (EN.Certificate.SharedKeys.v06249, maskMove42)]⟩,
     ⟨(blockIndex 3), (blockIndex 98), mark3, mark98, template18, [
       (EN.Certificate.SharedKeys.v06291, maskMove42)]⟩,
     ⟨(blockIndex 3), (blockIndex 99), mark3, mark99, template18, [
       (EN.Certificate.SharedKeys.v06326, maskMove42)]⟩,
     ⟨(blockIndex 3), (blockIndex 100), mark3, mark100, template18, [
       (EN.Certificate.SharedKeys.v06396, maskMove42)]⟩,
     ⟨(blockIndex 3), (blockIndex 101), mark3, mark101, template18, [
       (EN.Certificate.SharedKeys.v06354, maskMove42)]⟩,
     ⟨(blockIndex 3), (blockIndex 102), mark3, mark102, template18, [
       (EN.Certificate.SharedKeys.v06375, maskMove42)]⟩,
     ⟨(blockIndex 3), (blockIndex 103), mark3, mark103, template18, [
       (EN.Certificate.SharedKeys.v06389, maskMove42)]⟩,
     ⟨(blockIndex 3), (blockIndex 104), mark3, mark104, template19, [
       (EN.Certificate.SharedKeys.v06501, maskMove43)]⟩,
     ⟨(blockIndex 3), (blockIndex 105), mark3, mark105, template19, [
       (EN.Certificate.SharedKeys.v06543, maskMove43)]⟩,
     ⟨(blockIndex 3), (blockIndex 106), mark3, mark106, template19, [
       (EN.Certificate.SharedKeys.v06578, maskMove43)]⟩,
     ⟨(blockIndex 3), (blockIndex 107), mark3, mark107, template19, [
       (EN.Certificate.SharedKeys.v06452, maskMove43)]⟩,
     ⟨(blockIndex 3), (blockIndex 108), mark3, mark108, template19, [
       (EN.Certificate.SharedKeys.v06648, maskMove43)]⟩,
     ⟨(blockIndex 3), (blockIndex 109), mark3, mark109, template19, [
       (EN.Certificate.SharedKeys.v06606, maskMove43)]⟩,
     ⟨(blockIndex 3), (blockIndex 110), mark3, mark110, template19, [
       (EN.Certificate.SharedKeys.v06627, maskMove43)]⟩,
     ⟨(blockIndex 3), (blockIndex 111), mark3, mark111, template19, [
       (EN.Certificate.SharedKeys.v06641, maskMove43)]⟩,
     ⟨(blockIndex 3), (blockIndex 168), mark3, mark168, template20, [
       (EN.Certificate.SharedKeys.v07031, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 169), mark3, mark169, template20, [
       (EN.Certificate.SharedKeys.v07064, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 171), mark3, mark171, template20, [
       (EN.Certificate.SharedKeys.v07091, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 172), mark3, mark172, template20, [
       (EN.Certificate.SharedKeys.v07084, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 174), mark3, mark174, template21, [
       (EN.Certificate.SharedKeys.v07149, maskMove58)]⟩,
     ⟨(blockIndex 3), (blockIndex 175), mark3, mark175, template21, [
       (EN.Certificate.SharedKeys.v07182, maskMove58)]⟩,
     ⟨(blockIndex 3), (blockIndex 177), mark3, mark177, template21, [
       (EN.Certificate.SharedKeys.v07123, maskMove58)]⟩,
     ⟨(blockIndex 3), (blockIndex 178), mark3, mark178, template21, [
       (EN.Certificate.SharedKeys.v07209, maskMove58)]⟩,
     ⟨(blockIndex 3), (blockIndex 179), mark3, mark179, template21, [
       (EN.Certificate.SharedKeys.v07202, maskMove58)]⟩] (by checked_rfl)

end Representatives0448

namespace Representatives0480


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 181), mark3, mark181, template22, [
      (EN.Certificate.SharedKeys.v07432, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 182), mark3, mark182, template22, [
       (EN.Certificate.SharedKeys.v07462, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 184), mark3, mark184, template22, [
       (EN.Certificate.SharedKeys.v07469, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 185), mark3, mark185, template22, [
       (EN.Certificate.SharedKeys.v07432, maskMove62)]⟩,
     ⟨(blockIndex 3), (blockIndex 186), mark3, mark186, template22, [
       (EN.Certificate.SharedKeys.v07462, maskMove62)]⟩,
     ⟨(blockIndex 3), (blockIndex 188), mark3, mark188, template23, [
       (EN.Certificate.SharedKeys.v07522, maskMove64)]⟩,
     ⟨(blockIndex 3), (blockIndex 189), mark3, mark189, template23, [
       (EN.Certificate.SharedKeys.v07552, maskMove64)]⟩,
     ⟨(blockIndex 3), (blockIndex 191), mark3, mark191, template23, [
       (EN.Certificate.SharedKeys.v07492, maskMove64)]⟩,
     ⟨(blockIndex 3), (blockIndex 192), mark3, mark192, template23, [
       (EN.Certificate.SharedKeys.v07559, maskMove64)]⟩,
     ⟨(blockIndex 3), (blockIndex 193), mark3, mark193, template23, [
       (EN.Certificate.SharedKeys.v07522, maskMove66)]⟩,
     ⟨(blockIndex 3), (blockIndex 194), mark3, mark194, template23, [
       (EN.Certificate.SharedKeys.v07552, maskMove66)]⟩,
     ⟨(blockIndex 3), (blockIndex 196), mark3, mark196, template24, [
       (EN.Certificate.SharedKeys.v07588, maskMove68)]⟩,
     ⟨(blockIndex 3), (blockIndex 197), mark3, mark197, template24, [
       (EN.Certificate.SharedKeys.v07616, maskMove68)]⟩,
     ⟨(blockIndex 3), (blockIndex 199), mark3, mark199, template24, [
       (EN.Certificate.SharedKeys.v07623, maskMove68)]⟩,
     ⟨(blockIndex 3), (blockIndex 200), mark3, mark200, template24, [
       (EN.Certificate.SharedKeys.v07588, maskMove70)]⟩,
     ⟨(blockIndex 3), (blockIndex 201), mark3, mark201, template24, [
       (EN.Certificate.SharedKeys.v07616, maskMove70)]⟩,
     ⟨(blockIndex 3), (blockIndex 203), mark3, mark203, template25, [
       (EN.Certificate.SharedKeys.v07672, maskMove72)]⟩,
     ⟨(blockIndex 3), (blockIndex 204), mark3, mark204, template25, [
       (EN.Certificate.SharedKeys.v07700, maskMove72)]⟩,
     ⟨(blockIndex 3), (blockIndex 206), mark3, mark206, template25, [
       (EN.Certificate.SharedKeys.v07644, maskMove72)]⟩,
     ⟨(blockIndex 3), (blockIndex 207), mark3, mark207, template25, [
       (EN.Certificate.SharedKeys.v07707, maskMove72)]⟩,
     ⟨(blockIndex 3), (blockIndex 208), mark3, mark208, template25, [
       (EN.Certificate.SharedKeys.v07672, maskMove74)]⟩,
     ⟨(blockIndex 3), (blockIndex 209), mark3, mark209, template25, [
       (EN.Certificate.SharedKeys.v07700, maskMove74)]⟩,
     ⟨(blockIndex 3), (blockIndex 211), mark3, mark211, template26, [
       (EN.Certificate.SharedKeys.v07835, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 212), mark3, mark212, template26, [
       (EN.Certificate.SharedKeys.v07854, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 214), mark3, mark214, template26, [
       (EN.Certificate.SharedKeys.v07861, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 215), mark3, mark215, template26, [
       (EN.Certificate.SharedKeys.v07743, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 216), mark3, mark216, template26, [
       (EN.Certificate.SharedKeys.v07775, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 217), mark3, mark217, template26, [
       (EN.Certificate.SharedKeys.v07815, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 219), mark3, mark219, template27, [
       (EN.Certificate.SharedKeys.v08035, maskMove78)]⟩,
     ⟨(blockIndex 3), (blockIndex 220), mark3, mark220, template27, [
       (EN.Certificate.SharedKeys.v08054, maskMove78)]⟩,
     ⟨(blockIndex 3), (blockIndex 222), mark3, mark222, template27, [
       (EN.Certificate.SharedKeys.v07905, maskMove78)]⟩,
     ⟨(blockIndex 3), (blockIndex 223), mark3, mark223, template27, [
       (EN.Certificate.SharedKeys.v08061, maskMove78)]⟩] (by checked_rfl)

end Representatives0480

end EN.Certificate.ReplayFlagActions.Block313
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives0512


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 224), mark3, mark224, template27, [
      (EN.Certificate.SharedKeys.v07943, maskMove78)]⟩,
     ⟨(blockIndex 3), (blockIndex 225), mark3, mark225, template27, [
       (EN.Certificate.SharedKeys.v07975, maskMove78)]⟩,
     ⟨(blockIndex 3), (blockIndex 226), mark3, mark226, template27, [
       (EN.Certificate.SharedKeys.v08015, maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 4), mark4, mark4, template37, [
       (EN.Certificate.SharedKeys.v00764, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 5), mark4, mark5, template38, [
       (EN.Certificate.SharedKeys.v03799, maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 6), mark4, mark6, template37, [
       (EN.Certificate.SharedKeys.v00785, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 7), mark4, mark7, template38, [
       (EN.Certificate.SharedKeys.v03805, maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 10), mark4, mark10, template38, [
       (EN.Certificate.SharedKeys.v03805, maskMove5)]⟩,
     ⟨(blockIndex 4), (blockIndex 11), mark4, mark11, template37, [
       (EN.Certificate.SharedKeys.v00801, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 12), mark4, mark12, template38, [
       (EN.Certificate.SharedKeys.v03810, maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 13), mark4, mark13, template39, [
       (EN.Certificate.SharedKeys.v00763, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 14), mark4, mark14, template40, [
       (EN.Certificate.SharedKeys.v03875, maskMove12)]⟩,
     ⟨(blockIndex 4), (blockIndex 15), mark4, mark15, template39, [
       (EN.Certificate.SharedKeys.v00784, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 16), mark4, mark16, template40, [
       (EN.Certificate.SharedKeys.v03881, maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 19), mark4, mark19, template39, [
       (EN.Certificate.SharedKeys.v00800, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 20), mark4, mark20, template40, [
       (EN.Certificate.SharedKeys.v03880, maskMove12)]⟩,
     ⟨(blockIndex 4), (blockIndex 21), mark4, mark21, template40, [
       (EN.Certificate.SharedKeys.v03880, maskMove15)]⟩,
     ⟨(blockIndex 4), (blockIndex 22), mark4, mark22, template41, [
       (EN.Certificate.SharedKeys.v03972, maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 23), mark4, mark23, template41, [
       (EN.Certificate.SharedKeys.v03985, maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 25), mark4, mark25, template41, [
       (EN.Certificate.SharedKeys.v03978, maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 26), mark4, mark26, template41, [
       (EN.Certificate.SharedKeys.v03997, maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 27), mark4, mark27, template41, [
       (EN.Certificate.SharedKeys.v03991, maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 28), mark4, mark28, template42, [
       (EN.Certificate.SharedKeys.v00762, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 29), mark4, mark29, template43, [
       (EN.Certificate.SharedKeys.v03902, maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 30), mark4, mark30, template42, [
       (EN.Certificate.SharedKeys.v00783, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 31), mark4, mark31, template43, [
       (EN.Certificate.SharedKeys.v03909, maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 34), mark4, mark34, template42, [
       (EN.Certificate.SharedKeys.v00799, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 35), mark4, mark35, template43, [
       (EN.Certificate.SharedKeys.v03915, maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 36), mark4, mark36, template43, [
       (EN.Certificate.SharedKeys.v03921, maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 37), mark4, mark37, template44, [
       (EN.Certificate.SharedKeys.v04073, maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 38), mark4, mark38, template44, [
       (EN.Certificate.SharedKeys.v04085, maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 40), mark4, mark40, template44, [
       (EN.Certificate.SharedKeys.v04078, maskMove20)]⟩] (by checked_rfl)

end Representatives0512

namespace Representatives0544


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 41), mark4, mark41, template44, [
      (EN.Certificate.SharedKeys.v04091, maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 42), mark4, mark42, template44, [
       (EN.Certificate.SharedKeys.v04097, maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 43), mark4, mark43, template45, [
       (EN.Certificate.SharedKeys.v04496, maskMove24)]⟩,
     ⟨(blockIndex 4), (blockIndex 44), mark4, mark44, template45, [
       (EN.Certificate.SharedKeys.v04502, maskMove24)]⟩,
     ⟨(blockIndex 4), (blockIndex 46), mark4, mark46, template45, [
       (EN.Certificate.SharedKeys.v04508, maskMove24)]⟩,
     ⟨(blockIndex 4), (blockIndex 47), mark4, mark47, template45, [
       (EN.Certificate.SharedKeys.v04508, maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 48), mark4, mark48, template45, [
       (EN.Certificate.SharedKeys.v04513, maskMove24)]⟩,
     ⟨(blockIndex 4), (blockIndex 49), mark4, mark49, template46, [
       (EN.Certificate.SharedKeys.v04565, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 50), mark4, mark50, template46, [
       (EN.Certificate.SharedKeys.v04577, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 52), mark4, mark52, template46, [
       (EN.Certificate.SharedKeys.v04570, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 53), mark4, mark53, template46, [
       (EN.Certificate.SharedKeys.v04589, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 54), mark4, mark54, template46, [
       (EN.Certificate.SharedKeys.v04583, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 55), mark4, mark55, template46, [
       (EN.Certificate.SharedKeys.v04595, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 56), mark4, mark56, template47, [
       (EN.Certificate.SharedKeys.v00761, maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 57), mark4, mark57, template48, [
       (EN.Certificate.SharedKeys.v04700, maskMove32)]⟩,
     ⟨(blockIndex 4), (blockIndex 58), mark4, mark58, template47, [
       (EN.Certificate.SharedKeys.v00782, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 59), mark4, mark59, template48, [
       (EN.Certificate.SharedKeys.v04705, maskMove32)]⟩,
     ⟨(blockIndex 4), (blockIndex 60), mark4, mark60, template47, [
       (EN.Certificate.SharedKeys.v00781, maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 61), mark4, mark61, template48, [
       (EN.Certificate.SharedKeys.v04712, maskMove32)]⟩,
     ⟨(blockIndex 4), (blockIndex 62), mark4, mark62, template47, [
       (EN.Certificate.SharedKeys.v00798, maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 63), mark4, mark63, template48, [
       (EN.Certificate.SharedKeys.v04719, maskMove32)]⟩,
     ⟨(blockIndex 4), (blockIndex 64), mark4, mark64, template48, [
       (EN.Certificate.SharedKeys.v04726, maskMove32)]⟩,
     ⟨(blockIndex 4), (blockIndex 65), mark4, mark65, template49, [
       (EN.Certificate.SharedKeys.v04756, maskMove34)]⟩,
     ⟨(blockIndex 4), (blockIndex 66), mark4, mark66, template49, [
       (EN.Certificate.SharedKeys.v04763, maskMove34)]⟩,
     ⟨(blockIndex 4), (blockIndex 67), mark4, mark67, template49, [
       (EN.Certificate.SharedKeys.v04769, maskMove34)]⟩,
     ⟨(blockIndex 4), (blockIndex 68), mark4, mark68, template49, [
       (EN.Certificate.SharedKeys.v04763, maskMove35)]⟩,
     ⟨(blockIndex 4), (blockIndex 69), mark4, mark69, template49, [
       (EN.Certificate.SharedKeys.v04775, maskMove34)]⟩,
     ⟨(blockIndex 4), (blockIndex 70), mark4, mark70, template49, [
       (EN.Certificate.SharedKeys.v04781, maskMove34)]⟩,
     ⟨(blockIndex 4), (blockIndex 71), mark4, mark71, template50, [
       (EN.Certificate.SharedKeys.v04993, maskMove37)]⟩,
     ⟨(blockIndex 4), (blockIndex 72), mark4, mark72, template50, [
       (EN.Certificate.SharedKeys.v05000, maskMove36)]⟩,
     ⟨(blockIndex 4), (blockIndex 73), mark4, mark73, template50, [
       (EN.Certificate.SharedKeys.v05007, maskMove36)]⟩,
     ⟨(blockIndex 4), (blockIndex 74), mark4, mark74, template50, [
       (EN.Certificate.SharedKeys.v05006, maskMove37)]⟩] (by checked_rfl)

end Representatives0544

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives0576


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 75), mark4, mark75, template50, [
      (EN.Certificate.SharedKeys.v04999, maskMove37)]⟩,
     ⟨(blockIndex 4), (blockIndex 76), mark4, mark76, template50, [
       (EN.Certificate.SharedKeys.v05011, maskMove37)]⟩,
     ⟨(blockIndex 4), (blockIndex 77), mark4, mark77, template51, [
       (EN.Certificate.SharedKeys.v05219, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 78), mark4, mark78, template51, [
       (EN.Certificate.SharedKeys.v05233, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 79), mark4, mark79, template51, [
       (EN.Certificate.SharedKeys.v05240, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 80), mark4, mark80, template51, [
       (EN.Certificate.SharedKeys.v05226, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 81), mark4, mark81, template51, [
       (EN.Certificate.SharedKeys.v05254, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 82), mark4, mark82, template51, [
       (EN.Certificate.SharedKeys.v05247, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 83), mark4, mark83, template51, [
       (EN.Certificate.SharedKeys.v05261, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 84), mark4, mark84, template52, [
       (EN.Certificate.SharedKeys.v05415, maskMove39)]⟩,
     ⟨(blockIndex 4), (blockIndex 85), mark4, mark85, template52, [
       (EN.Certificate.SharedKeys.v05420, maskMove40)]⟩,
     ⟨(blockIndex 4), (blockIndex 86), mark4, mark86, template52, [
       (EN.Certificate.SharedKeys.v05427, maskMove39)]⟩,
     ⟨(blockIndex 4), (blockIndex 87), mark4, mark87, template52, [
       (EN.Certificate.SharedKeys.v05448, maskMove39)]⟩,
     ⟨(blockIndex 4), (blockIndex 88), mark4, mark88, template52, [
       (EN.Certificate.SharedKeys.v05434, maskMove39)]⟩,
     ⟨(blockIndex 4), (blockIndex 89), mark4, mark89, template52, [
       (EN.Certificate.SharedKeys.v05441, maskMove39)]⟩,
     ⟨(blockIndex 4), (blockIndex 90), mark4, mark90, template53, [
       (EN.Certificate.SharedKeys.v05545, maskMove41)]⟩,
     ⟨(blockIndex 4), (blockIndex 91), mark4, mark91, template53, [
       (EN.Certificate.SharedKeys.v05552, maskMove41)]⟩,
     ⟨(blockIndex 4), (blockIndex 92), mark4, mark92, template53, [
       (EN.Certificate.SharedKeys.v05559, maskMove41)]⟩,
     ⟨(blockIndex 4), (blockIndex 93), mark4, mark93, template53, [
       (EN.Certificate.SharedKeys.v05503, maskMove41)]⟩,
     ⟨(blockIndex 4), (blockIndex 94), mark4, mark94, template53, [
       (EN.Certificate.SharedKeys.v05580, maskMove41)]⟩,
     ⟨(blockIndex 4), (blockIndex 95), mark4, mark95, template53, [
       (EN.Certificate.SharedKeys.v05566, maskMove41)]⟩,
     ⟨(blockIndex 4), (blockIndex 96), mark4, mark96, template53, [
       (EN.Certificate.SharedKeys.v05573, maskMove41)]⟩,
     ⟨(blockIndex 4), (blockIndex 97), mark4, mark97, template54, [
       (EN.Certificate.SharedKeys.v06213, maskMove42)]⟩,
     ⟨(blockIndex 4), (blockIndex 98), mark4, mark98, template54, [
       (EN.Certificate.SharedKeys.v06220, maskMove42)]⟩,
     ⟨(blockIndex 4), (blockIndex 99), mark4, mark99, template54, [
       (EN.Certificate.SharedKeys.v06227, maskMove42)]⟩,
     ⟨(blockIndex 4), (blockIndex 100), mark4, mark100, template54, [
       (EN.Certificate.SharedKeys.v06255, maskMove42)]⟩,
     ⟨(blockIndex 4), (blockIndex 101), mark4, mark101, template54, [
       (EN.Certificate.SharedKeys.v06234, maskMove42)]⟩,
     ⟨(blockIndex 4), (blockIndex 102), mark4, mark102, template54, [
       (EN.Certificate.SharedKeys.v06241, maskMove42)]⟩,
     ⟨(blockIndex 4), (blockIndex 103), mark4, mark103, template54, [
       (EN.Certificate.SharedKeys.v06248, maskMove42)]⟩,
     ⟨(blockIndex 4), (blockIndex 104), mark4, mark104, template55, [
       (EN.Certificate.SharedKeys.v06465, maskMove43)]⟩,
     ⟨(blockIndex 4), (blockIndex 105), mark4, mark105, template55, [
       (EN.Certificate.SharedKeys.v06472, maskMove43)]⟩,
     ⟨(blockIndex 4), (blockIndex 106), mark4, mark106, template55, [
       (EN.Certificate.SharedKeys.v06479, maskMove43)]⟩] (by checked_rfl)

end Representatives0576

namespace Representatives0608


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 107), mark4, mark107, template55, [
      (EN.Certificate.SharedKeys.v06416, maskMove43)]⟩,
     ⟨(blockIndex 4), (blockIndex 108), mark4, mark108, template55, [
       (EN.Certificate.SharedKeys.v06507, maskMove43)]⟩,
     ⟨(blockIndex 4), (blockIndex 109), mark4, mark109, template55, [
       (EN.Certificate.SharedKeys.v06486, maskMove43)]⟩,
     ⟨(blockIndex 4), (blockIndex 110), mark4, mark110, template55, [
       (EN.Certificate.SharedKeys.v06493, maskMove43)]⟩,
     ⟨(blockIndex 4), (blockIndex 111), mark4, mark111, template55, [
       (EN.Certificate.SharedKeys.v06500, maskMove43)]⟩,
     ⟨(blockIndex 4), (blockIndex 168), mark4, mark168, template56, [
       (EN.Certificate.SharedKeys.v07016, maskMove56)]⟩,
     ⟨(blockIndex 4), (blockIndex 169), mark4, mark169, template56, [
       (EN.Certificate.SharedKeys.v07023, maskMove56)]⟩,
     ⟨(blockIndex 4), (blockIndex 171), mark4, mark171, template56, [
       (EN.Certificate.SharedKeys.v07036, maskMove56)]⟩,
     ⟨(blockIndex 4), (blockIndex 172), mark4, mark172, template56, [
       (EN.Certificate.SharedKeys.v07030, maskMove56)]⟩,
     ⟨(blockIndex 4), (blockIndex 174), mark4, mark174, template57, [
       (EN.Certificate.SharedKeys.v07134, maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 175), mark4, mark175, template57, [
       (EN.Certificate.SharedKeys.v07141, maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 177), mark4, mark177, template57, [
       (EN.Certificate.SharedKeys.v07108, maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 178), mark4, mark178, template57, [
       (EN.Certificate.SharedKeys.v07154, maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 179), mark4, mark179, template57, [
       (EN.Certificate.SharedKeys.v07148, maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 181), mark4, mark181, template58, [
       (EN.Certificate.SharedKeys.v07412, maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 182), mark4, mark182, template58, [
       (EN.Certificate.SharedKeys.v07419, maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 184), mark4, mark184, template58, [
       (EN.Certificate.SharedKeys.v07437, maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 185), mark4, mark185, template58, [
       (EN.Certificate.SharedKeys.v07424, maskMove62)]⟩,
     ⟨(blockIndex 4), (blockIndex 186), mark4, mark186, template58, [
       (EN.Certificate.SharedKeys.v07431, maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 188), mark4, mark188, template59, [
       (EN.Certificate.SharedKeys.v07502, maskMove64)]⟩,
     ⟨(blockIndex 4), (blockIndex 189), mark4, mark189, template59, [
       (EN.Certificate.SharedKeys.v07509, maskMove64)]⟩,
     ⟨(blockIndex 4), (blockIndex 191), mark4, mark191, template59, [
       (EN.Certificate.SharedKeys.v07484, maskMove64)]⟩,
     ⟨(blockIndex 4), (blockIndex 192), mark4, mark192, template59, [
       (EN.Certificate.SharedKeys.v07527, maskMove64)]⟩,
     ⟨(blockIndex 4), (blockIndex 193), mark4, mark193, template59, [
       (EN.Certificate.SharedKeys.v07514, maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 194), mark4, mark194, template59, [
       (EN.Certificate.SharedKeys.v07521, maskMove64)]⟩,
     ⟨(blockIndex 4), (blockIndex 196), mark4, mark196, template60, [
       (EN.Certificate.SharedKeys.v07569, maskMove68)]⟩,
     ⟨(blockIndex 4), (blockIndex 197), mark4, mark197, template60, [
       (EN.Certificate.SharedKeys.v07576, maskMove68)]⟩,
     ⟨(blockIndex 4), (blockIndex 199), mark4, mark199, template60, [
       (EN.Certificate.SharedKeys.v07593, maskMove68)]⟩,
     ⟨(blockIndex 4), (blockIndex 200), mark4, mark200, template60, [
       (EN.Certificate.SharedKeys.v07580, maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 201), mark4, mark201, template60, [
       (EN.Certificate.SharedKeys.v07587, maskMove68)]⟩,
     ⟨(blockIndex 4), (blockIndex 203), mark4, mark203, template61, [
       (EN.Certificate.SharedKeys.v07653, maskMove72)]⟩,
     ⟨(blockIndex 4), (blockIndex 204), mark4, mark204, template61, [
       (EN.Certificate.SharedKeys.v07660, maskMove72)]⟩] (by checked_rfl)

end Representatives0608

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives0640


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 206), mark4, mark206, template61, [
      (EN.Certificate.SharedKeys.v07636, maskMove72)]⟩,
     ⟨(blockIndex 4), (blockIndex 207), mark4, mark207, template61, [
       (EN.Certificate.SharedKeys.v07677, maskMove72)]⟩,
     ⟨(blockIndex 4), (blockIndex 208), mark4, mark208, template61, [
       (EN.Certificate.SharedKeys.v07664, maskMove74)]⟩,
     ⟨(blockIndex 4), (blockIndex 209), mark4, mark209, template61, [
       (EN.Certificate.SharedKeys.v07671, maskMove72)]⟩,
     ⟨(blockIndex 4), (blockIndex 211), mark4, mark211, template62, [
       (EN.Certificate.SharedKeys.v07826, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 212), mark4, mark212, template62, [
       (EN.Certificate.SharedKeys.v07833, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 214), mark4, mark214, template62, [
       (EN.Certificate.SharedKeys.v07839, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 215), mark4, mark215, template62, [
       (EN.Certificate.SharedKeys.v07734, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 216), mark4, mark216, template62, [
       (EN.Certificate.SharedKeys.v07766, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 217), mark4, mark217, template62, [
       (EN.Certificate.SharedKeys.v07799, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 219), mark4, mark219, template63, [
       (EN.Certificate.SharedKeys.v08026, maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 220), mark4, mark220, template63, [
       (EN.Certificate.SharedKeys.v08033, maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 222), mark4, mark222, template63, [
       (EN.Certificate.SharedKeys.v07896, maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 223), mark4, mark223, template63, [
       (EN.Certificate.SharedKeys.v08039, maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 224), mark4, mark224, template63, [
       (EN.Certificate.SharedKeys.v07934, maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 225), mark4, mark225, template63, [
       (EN.Certificate.SharedKeys.v07966, maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 226), mark4, mark226, template63, [
       (EN.Certificate.SharedKeys.v07999, maskMove78)]⟩,
     ⟨(blockIndex 5), (blockIndex 5), mark5, mark5, template64, [
       (EN.Certificate.SharedKeys.v15941, maskMove80), (EN.Certificate.SharedKeys.v16186,
       maskMove758)]⟩,
     ⟨(blockIndex 5), (blockIndex 6), mark5, mark6, template65, [
       (EN.Certificate.SharedKeys.v03805, maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 7), mark5, mark7, template64, [
       (EN.Certificate.SharedKeys.v15942, maskMove80), (EN.Certificate.SharedKeys.v16188,
       maskMove758)]⟩,
     ⟨(blockIndex 5), (blockIndex 10), mark5, mark10, template64, [
       (EN.Certificate.SharedKeys.v15942, maskMove83), (EN.Certificate.SharedKeys.v16187,
       maskMove759)]⟩,
     ⟨(blockIndex 5), (blockIndex 11), mark5, mark11, template65, [
       (EN.Certificate.SharedKeys.v03810, maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 12), mark5, mark12, template64, [
       (EN.Certificate.SharedKeys.v15943, maskMove80), (EN.Certificate.SharedKeys.v16189,
       maskMove758)]⟩,
     ⟨(blockIndex 5), (blockIndex 13), mark5, mark13, template66, [
       (EN.Certificate.SharedKeys.v03798, maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 14), mark5, mark14, template67, [
       (EN.Certificate.SharedKeys.v15956, maskMove85), (EN.Certificate.SharedKeys.v16260,
       maskMove760)]⟩,
     ⟨(blockIndex 5), (blockIndex 15), mark5, mark15, template66, [
       (EN.Certificate.SharedKeys.v03804, maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 16), mark5, mark16, template67, [
       (EN.Certificate.SharedKeys.v15957, maskMove85), (EN.Certificate.SharedKeys.v16262,
       maskMove760)]⟩,
     ⟨(blockIndex 5), (blockIndex 19), mark5, mark19, template66, [
       (EN.Certificate.SharedKeys.v03809, maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 20), mark5, mark20, template67, [
       (EN.Certificate.SharedKeys.v15958, maskMove85), (EN.Certificate.SharedKeys.v16264,
       maskMove760)]⟩,
     ⟨(blockIndex 5), (blockIndex 21), mark5, mark21, template67, [
       (EN.Certificate.SharedKeys.v15958, maskMove88), (EN.Certificate.SharedKeys.v16263,
       maskMove760)]⟩,
     ⟨(blockIndex 5), (blockIndex 22), mark5, mark22, template68, [
       (EN.Certificate.SharedKeys.v15975, maskMove90), (EN.Certificate.SharedKeys.v16304,
       maskMove761)]⟩,
     ⟨(blockIndex 5), (blockIndex 23), mark5, mark23, template68, [
       (EN.Certificate.SharedKeys.v15977, maskMove90), (EN.Certificate.SharedKeys.v16307,
       maskMove761)]⟩] (by checked_rfl)

end Representatives0640

namespace Representatives0672


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 25), mark5, mark25, template68, [
      (EN.Certificate.SharedKeys.v15976, maskMove90), (EN.Certificate.SharedKeys.v16305,
      maskMove761)]⟩,
     ⟨(blockIndex 5), (blockIndex 26), mark5, mark26, template68, [
       (EN.Certificate.SharedKeys.v15979, maskMove90), (EN.Certificate.SharedKeys.v16309,
       maskMove761)]⟩,
     ⟨(blockIndex 5), (blockIndex 27), mark5, mark27, template68, [
       (EN.Certificate.SharedKeys.v15978, maskMove90), (EN.Certificate.SharedKeys.v16308,
       maskMove761)]⟩,
     ⟨(blockIndex 5), (blockIndex 28), mark5, mark28, template69, [
       (EN.Certificate.SharedKeys.v03797, maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 29), mark5, mark29, template70, [
       (EN.Certificate.SharedKeys.v15964, maskMove103), (EN.Certificate.SharedKeys.v16333,
       maskMove767)]⟩,
     ⟨(blockIndex 5), (blockIndex 30), mark5, mark30, template69, [
       (EN.Certificate.SharedKeys.v03803, maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 31), mark5, mark31, template70, [
       (EN.Certificate.SharedKeys.v15965, maskMove103), (EN.Certificate.SharedKeys.v16335,
       maskMove767)]⟩,
     ⟨(blockIndex 5), (blockIndex 34), mark5, mark34, template69, [
       (EN.Certificate.SharedKeys.v03808, maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 35), mark5, mark35, template70, [
       (EN.Certificate.SharedKeys.v15966, maskMove103), (EN.Certificate.SharedKeys.v16338,
       maskMove767)]⟩,
     ⟨(blockIndex 5), (blockIndex 36), mark5, mark36, template70, [
       (EN.Certificate.SharedKeys.v15967, maskMove103), (EN.Certificate.SharedKeys.v16336,
       maskMove767)]⟩,
     ⟨(blockIndex 5), (blockIndex 37), mark5, mark37, template71, [
       (EN.Certificate.SharedKeys.v15991, maskMove106), (EN.Certificate.SharedKeys.v16354,
       maskMove769)]⟩,
     ⟨(blockIndex 5), (blockIndex 38), mark5, mark38, template71, [
       (EN.Certificate.SharedKeys.v15993, maskMove106), (EN.Certificate.SharedKeys.v16356,
       maskMove769)]⟩,
     ⟨(blockIndex 5), (blockIndex 40), mark5, mark40, template71, [
       (EN.Certificate.SharedKeys.v15992, maskMove106), (EN.Certificate.SharedKeys.v16348,
       maskMove769)]⟩,
     ⟨(blockIndex 5), (blockIndex 41), mark5, mark41, template71, [
       (EN.Certificate.SharedKeys.v15994, maskMove106), (EN.Certificate.SharedKeys.v16359,
       maskMove769)]⟩,
     ⟨(blockIndex 5), (blockIndex 42), mark5, mark42, template71, [
       (EN.Certificate.SharedKeys.v15995, maskMove106), (EN.Certificate.SharedKeys.v16357,
       maskMove769)]⟩,
     ⟨(blockIndex 5), (blockIndex 43), mark5, mark43, template72, [
       (EN.Certificate.SharedKeys.v16140, maskMove115), (EN.Certificate.SharedKeys.v16550,
       maskMove780)]⟩,
     ⟨(blockIndex 5), (blockIndex 44), mark5, mark44, template72, [
       (EN.Certificate.SharedKeys.v16141, maskMove115), (EN.Certificate.SharedKeys.v16552,
       maskMove780)]⟩,
     ⟨(blockIndex 5), (blockIndex 46), mark5, mark46, template72, [
       (EN.Certificate.SharedKeys.v16142, maskMove115), (EN.Certificate.SharedKeys.v16556,
       maskMove780)]⟩,
     ⟨(blockIndex 5), (blockIndex 47), mark5, mark47, template72, [
       (EN.Certificate.SharedKeys.v16142, maskMove118), (EN.Certificate.SharedKeys.v16553,
       maskMove780)]⟩,
     ⟨(blockIndex 5), (blockIndex 48), mark5, mark48, template72, [
       (EN.Certificate.SharedKeys.v16143, maskMove115), (EN.Certificate.SharedKeys.v16554,
       maskMove780)]⟩,
     ⟨(blockIndex 5), (blockIndex 49), mark5, mark49, template73, [
       (EN.Certificate.SharedKeys.v16152, maskMove120), (EN.Certificate.SharedKeys.v16587,
       maskMove781)]⟩,
     ⟨(blockIndex 5), (blockIndex 50), mark5, mark50, template73, [
       (EN.Certificate.SharedKeys.v16154, maskMove120), (EN.Certificate.SharedKeys.v16589,
       maskMove781)]⟩,
     ⟨(blockIndex 5), (blockIndex 52), mark5, mark52, template73, [
       (EN.Certificate.SharedKeys.v16153, maskMove120), (EN.Certificate.SharedKeys.v16580,
       maskMove781)]⟩,
     ⟨(blockIndex 5), (blockIndex 53), mark5, mark53, template73, [
       (EN.Certificate.SharedKeys.v16156, maskMove120), (EN.Certificate.SharedKeys.v16593,
       maskMove781)]⟩,
     ⟨(blockIndex 5), (blockIndex 54), mark5, mark54, template73, [
       (EN.Certificate.SharedKeys.v16155, maskMove120), (EN.Certificate.SharedKeys.v16590,
       maskMove781)]⟩,
     ⟨(blockIndex 5), (blockIndex 55), mark5, mark55, template73, [
       (EN.Certificate.SharedKeys.v16157, maskMove120), (EN.Certificate.SharedKeys.v16591,
       maskMove781)]⟩,
     ⟨(blockIndex 5), (blockIndex 56), mark5, mark56, template74, [
       (EN.Certificate.SharedKeys.v03796, maskMove7)]⟩,
     ⟨(blockIndex 5), (blockIndex 57), mark5, mark57, template75, [
       (EN.Certificate.SharedKeys.v16176, maskMove154), (EN.Certificate.SharedKeys.v16773,
       maskMove820)]⟩,
     ⟨(blockIndex 5), (blockIndex 58), mark5, mark58, template74, [
       (EN.Certificate.SharedKeys.v03802, maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 59), mark5, mark59, template75, [
       (EN.Certificate.SharedKeys.v16177, maskMove154), (EN.Certificate.SharedKeys.v16774,
       maskMove820)]⟩,
     ⟨(blockIndex 5), (blockIndex 60), mark5, mark60, template74, [
       (EN.Certificate.SharedKeys.v03801, maskMove6)]⟩,
     ⟨(blockIndex 5), (blockIndex 61), mark5, mark61, template75, [
       (EN.Certificate.SharedKeys.v16178, maskMove154), (EN.Certificate.SharedKeys.v16775,
       maskMove820)]⟩] (by checked_rfl)

end Representatives0672

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives0704


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 62), mark5, mark62, template74, [
      (EN.Certificate.SharedKeys.v03807, maskMove7)]⟩,
     ⟨(blockIndex 5), (blockIndex 63), mark5, mark63, template75, [
       (EN.Certificate.SharedKeys.v16179, maskMove154), (EN.Certificate.SharedKeys.v16777,
       maskMove820)]⟩,
     ⟨(blockIndex 5), (blockIndex 64), mark5, mark64, template75, [
       (EN.Certificate.SharedKeys.v16180, maskMove154), (EN.Certificate.SharedKeys.v16776,
       maskMove820)]⟩,
     ⟨(blockIndex 5), (blockIndex 65), mark5, mark65, template76, [
       (EN.Certificate.SharedKeys.v16186, maskMove158), (EN.Certificate.SharedKeys.v16797,
       maskMove822)]⟩,
     ⟨(blockIndex 5), (blockIndex 66), mark5, mark66, template76, [
       (EN.Certificate.SharedKeys.v16187, maskMove158), (EN.Certificate.SharedKeys.v16798,
       maskMove822)]⟩,
     ⟨(blockIndex 5), (blockIndex 67), mark5, mark67, template76, [
       (EN.Certificate.SharedKeys.v16188, maskMove158), (EN.Certificate.SharedKeys.v16799,
       maskMove822)]⟩,
     ⟨(blockIndex 5), (blockIndex 68), mark5, mark68, template76, [
       (EN.Certificate.SharedKeys.v16187, maskMove160), (EN.Certificate.SharedKeys.v16792,
       maskMove822)]⟩,
     ⟨(blockIndex 5), (blockIndex 69), mark5, mark69, template76, [
       (EN.Certificate.SharedKeys.v16189, maskMove158), (EN.Certificate.SharedKeys.v16801,
       maskMove822)]⟩,
     ⟨(blockIndex 5), (blockIndex 70), mark5, mark70, template76, [
       (EN.Certificate.SharedKeys.v16190, maskMove158), (EN.Certificate.SharedKeys.v16800,
       maskMove822)]⟩,
     ⟨(blockIndex 5), (blockIndex 71), mark5, mark71, template77, [
       (EN.Certificate.SharedKeys.v16260, maskMove171), (EN.Certificate.SharedKeys.v17056,
       maskMove829)]⟩,
     ⟨(blockIndex 5), (blockIndex 72), mark5, mark72, template77, [
       (EN.Certificate.SharedKeys.v16261, maskMove171), (EN.Certificate.SharedKeys.v17057,
       maskMove829)]⟩,
     ⟨(blockIndex 5), (blockIndex 73), mark5, mark73, template77, [
       (EN.Certificate.SharedKeys.v16262, maskMove171), (EN.Certificate.SharedKeys.v17058,
       maskMove829)]⟩,
     ⟨(blockIndex 5), (blockIndex 74), mark5, mark74, template77, [
       (EN.Certificate.SharedKeys.v16264, maskMove171), (EN.Certificate.SharedKeys.v17061,
       maskMove829)]⟩,
     ⟨(blockIndex 5), (blockIndex 75), mark5, mark75, template77, [
       (EN.Certificate.SharedKeys.v16263, maskMove171), (EN.Certificate.SharedKeys.v17059,
       maskMove829)]⟩,
     ⟨(blockIndex 5), (blockIndex 76), mark5, mark76, template77, [
       (EN.Certificate.SharedKeys.v16265, maskMove171), (EN.Certificate.SharedKeys.v17060,
       maskMove829)]⟩,
     ⟨(blockIndex 5), (blockIndex 77), mark5, mark77, template78, [
       (EN.Certificate.SharedKeys.v16304, maskMove173), (EN.Certificate.SharedKeys.v17087,
       maskMove831)]⟩,
     ⟨(blockIndex 5), (blockIndex 78), mark5, mark78, template78, [
       (EN.Certificate.SharedKeys.v16306, maskMove173), (EN.Certificate.SharedKeys.v17088,
       maskMove831)]⟩,
     ⟨(blockIndex 5), (blockIndex 79), mark5, mark79, template78, [
       (EN.Certificate.SharedKeys.v16307, maskMove173), (EN.Certificate.SharedKeys.v17089,
       maskMove831)]⟩,
     ⟨(blockIndex 5), (blockIndex 80), mark5, mark80, template78, [
       (EN.Certificate.SharedKeys.v16305, maskMove173), (EN.Certificate.SharedKeys.v17081,
       maskMove831)]⟩,
     ⟨(blockIndex 5), (blockIndex 81), mark5, mark81, template78, [
       (EN.Certificate.SharedKeys.v16309, maskMove173), (EN.Certificate.SharedKeys.v17092,
       maskMove831)]⟩,
     ⟨(blockIndex 5), (blockIndex 82), mark5, mark82, template78, [
       (EN.Certificate.SharedKeys.v16308, maskMove173), (EN.Certificate.SharedKeys.v17090,
       maskMove831)]⟩,
     ⟨(blockIndex 5), (blockIndex 83), mark5, mark83, template78, [
       (EN.Certificate.SharedKeys.v16310, maskMove173), (EN.Certificate.SharedKeys.v17091,
       maskMove831)]⟩,
     ⟨(blockIndex 5), (blockIndex 84), mark5, mark84, template79, [
       (EN.Certificate.SharedKeys.v16333, maskMove214), (EN.Certificate.SharedKeys.v17111,
       maskMove860)]⟩,
     ⟨(blockIndex 5), (blockIndex 85), mark5, mark85, template79, [
       (EN.Certificate.SharedKeys.v16334, maskMove216), (EN.Certificate.SharedKeys.v17112,
       maskMove860)]⟩,
     ⟨(blockIndex 5), (blockIndex 86), mark5, mark86, template79, [
       (EN.Certificate.SharedKeys.v16335, maskMove214), (EN.Certificate.SharedKeys.v17113,
       maskMove860)]⟩,
     ⟨(blockIndex 5), (blockIndex 87), mark5, mark87, template79, [
       (EN.Certificate.SharedKeys.v16338, maskMove214), (EN.Certificate.SharedKeys.v17116,
       maskMove860)]⟩,
     ⟨(blockIndex 5), (blockIndex 88), mark5, mark88, template79, [
       (EN.Certificate.SharedKeys.v16336, maskMove214), (EN.Certificate.SharedKeys.v17114,
       maskMove860)]⟩,
     ⟨(blockIndex 5), (blockIndex 89), mark5, mark89, template79, [
       (EN.Certificate.SharedKeys.v16337, maskMove214), (EN.Certificate.SharedKeys.v17115,
       maskMove860)]⟩,
     ⟨(blockIndex 5), (blockIndex 90), mark5, mark90, template80, [
       (EN.Certificate.SharedKeys.v16354, maskMove218), (EN.Certificate.SharedKeys.v17142,
       maskMove862)]⟩,
     ⟨(blockIndex 5), (blockIndex 91), mark5, mark91, template80, [
       (EN.Certificate.SharedKeys.v16355, maskMove218), (EN.Certificate.SharedKeys.v17143,
       maskMove862)]⟩,
     ⟨(blockIndex 5), (blockIndex 92), mark5, mark92, template80, [
       (EN.Certificate.SharedKeys.v16356, maskMove218), (EN.Certificate.SharedKeys.v17144,
       maskMove862)]⟩,
     ⟨(blockIndex 5), (blockIndex 93), mark5, mark93, template80, [
       (EN.Certificate.SharedKeys.v16348, maskMove218), (EN.Certificate.SharedKeys.v17136,
       maskMove862)]⟩] (by checked_rfl)

end Representatives0704

namespace Representatives0736


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 94), mark5, mark94, template80, [
      (EN.Certificate.SharedKeys.v16359, maskMove218), (EN.Certificate.SharedKeys.v17147,
      maskMove862)]⟩,
     ⟨(blockIndex 5), (blockIndex 95), mark5, mark95, template80, [
       (EN.Certificate.SharedKeys.v16357, maskMove218), (EN.Certificate.SharedKeys.v17145,
       maskMove862)]⟩,
     ⟨(blockIndex 5), (blockIndex 96), mark5, mark96, template80, [
       (EN.Certificate.SharedKeys.v16358, maskMove218), (EN.Certificate.SharedKeys.v17146,
       maskMove862)]⟩,
     ⟨(blockIndex 5), (blockIndex 97), mark5, mark97, template81, [
       (EN.Certificate.SharedKeys.v16550, maskMove226), (EN.Certificate.SharedKeys.v17321,
       maskMove870)]⟩,
     ⟨(blockIndex 5), (blockIndex 98), mark5, mark98, template81, [
       (EN.Certificate.SharedKeys.v16551, maskMove226), (EN.Certificate.SharedKeys.v17322,
       maskMove870)]⟩,
     ⟨(blockIndex 5), (blockIndex 99), mark5, mark99, template81, [
       (EN.Certificate.SharedKeys.v16552, maskMove226), (EN.Certificate.SharedKeys.v17323,
       maskMove870)]⟩,
     ⟨(blockIndex 5), (blockIndex 100), mark5, mark100, template81, [
       (EN.Certificate.SharedKeys.v16556, maskMove226), (EN.Certificate.SharedKeys.v17327,
       maskMove870)]⟩,
     ⟨(blockIndex 5), (blockIndex 101), mark5, mark101, template81, [
       (EN.Certificate.SharedKeys.v16553, maskMove226), (EN.Certificate.SharedKeys.v17324,
       maskMove870)]⟩,
     ⟨(blockIndex 5), (blockIndex 102), mark5, mark102, template81, [
       (EN.Certificate.SharedKeys.v16554, maskMove226), (EN.Certificate.SharedKeys.v17325,
       maskMove870)]⟩,
     ⟨(blockIndex 5), (blockIndex 103), mark5, mark103, template81, [
       (EN.Certificate.SharedKeys.v16555, maskMove226), (EN.Certificate.SharedKeys.v17326,
       maskMove870)]⟩,
     ⟨(blockIndex 5), (blockIndex 104), mark5, mark104, template82, [
       (EN.Certificate.SharedKeys.v16587, maskMove228), (EN.Certificate.SharedKeys.v17360,
       maskMove872)]⟩,
     ⟨(blockIndex 5), (blockIndex 105), mark5, mark105, template82, [
       (EN.Certificate.SharedKeys.v16588, maskMove228), (EN.Certificate.SharedKeys.v17361,
       maskMove872)]⟩,
     ⟨(blockIndex 5), (blockIndex 106), mark5, mark106, template82, [
       (EN.Certificate.SharedKeys.v16589, maskMove228), (EN.Certificate.SharedKeys.v17362,
       maskMove872)]⟩,
     ⟨(blockIndex 5), (blockIndex 107), mark5, mark107, template82, [
       (EN.Certificate.SharedKeys.v16580, maskMove228), (EN.Certificate.SharedKeys.v17353,
       maskMove872)]⟩,
     ⟨(blockIndex 5), (blockIndex 108), mark5, mark108, template82, [
       (EN.Certificate.SharedKeys.v16593, maskMove228), (EN.Certificate.SharedKeys.v17366,
       maskMove872)]⟩,
     ⟨(blockIndex 5), (blockIndex 109), mark5, mark109, template82, [
       (EN.Certificate.SharedKeys.v16590, maskMove228), (EN.Certificate.SharedKeys.v17363,
       maskMove872)]⟩,
     ⟨(blockIndex 5), (blockIndex 110), mark5, mark110, template82, [
       (EN.Certificate.SharedKeys.v16591, maskMove228), (EN.Certificate.SharedKeys.v17364,
       maskMove872)]⟩,
     ⟨(blockIndex 5), (blockIndex 111), mark5, mark111, template82, [
       (EN.Certificate.SharedKeys.v16592, maskMove228), (EN.Certificate.SharedKeys.v17365,
       maskMove872)]⟩,
     ⟨(blockIndex 5), (blockIndex 168), mark5, mark168, template83, [
       (EN.Certificate.SharedKeys.v16773, maskMove453), (EN.Certificate.SharedKeys.v17452,
       maskMove1089)]⟩,
     ⟨(blockIndex 5), (blockIndex 169), mark5, mark169, template83, [
       (EN.Certificate.SharedKeys.v16774, maskMove453), (EN.Certificate.SharedKeys.v17453,
       maskMove1089)]⟩,
     ⟨(blockIndex 5), (blockIndex 171), mark5, mark171, template83, [
       (EN.Certificate.SharedKeys.v16777, maskMove453), (EN.Certificate.SharedKeys.v17455,
       maskMove1089)]⟩,
     ⟨(blockIndex 5), (blockIndex 172), mark5, mark172, template83, [
       (EN.Certificate.SharedKeys.v16776, maskMove453), (EN.Certificate.SharedKeys.v17454,
       maskMove1089)]⟩,
     ⟨(blockIndex 5), (blockIndex 174), mark5, mark174, template84, [
       (EN.Certificate.SharedKeys.v16797, maskMove454), (EN.Certificate.SharedKeys.v17470,
       maskMove1092)]⟩,
     ⟨(blockIndex 5), (blockIndex 175), mark5, mark175, template84, [
       (EN.Certificate.SharedKeys.v16798, maskMove454), (EN.Certificate.SharedKeys.v17471,
       maskMove1092)]⟩,
     ⟨(blockIndex 5), (blockIndex 177), mark5, mark177, template84, [
       (EN.Certificate.SharedKeys.v16792, maskMove454), (EN.Certificate.SharedKeys.v17466,
       maskMove1092)]⟩,
     ⟨(blockIndex 5), (blockIndex 178), mark5, mark178, template84, [
       (EN.Certificate.SharedKeys.v16801, maskMove454), (EN.Certificate.SharedKeys.v17473,
       maskMove1092)]⟩,
     ⟨(blockIndex 5), (blockIndex 179), mark5, mark179, template84, [
       (EN.Certificate.SharedKeys.v16800, maskMove454), (EN.Certificate.SharedKeys.v17472,
       maskMove1092)]⟩,
     ⟨(blockIndex 5), (blockIndex 181), mark5, mark181, template85, [
       (EN.Certificate.SharedKeys.v17056, maskMove461), (EN.Certificate.SharedKeys.v17516,
       maskMove1101)]⟩,
     ⟨(blockIndex 5), (blockIndex 182), mark5, mark182, template85, [
       (EN.Certificate.SharedKeys.v17057, maskMove461), (EN.Certificate.SharedKeys.v17517,
       maskMove1101)]⟩,
     ⟨(blockIndex 5), (blockIndex 184), mark5, mark184, template85, [
       (EN.Certificate.SharedKeys.v17061, maskMove461), (EN.Certificate.SharedKeys.v17520,
       maskMove1101)]⟩,
     ⟨(blockIndex 5), (blockIndex 185), mark5, mark185, template85, [
       (EN.Certificate.SharedKeys.v17059, maskMove461), (EN.Certificate.SharedKeys.v17518,
       maskMove1101)]⟩,
     ⟨(blockIndex 5), (blockIndex 186), mark5, mark186, template85, [
       (EN.Certificate.SharedKeys.v17060, maskMove461), (EN.Certificate.SharedKeys.v17519,
       maskMove1101)]⟩] (by checked_rfl)

end Representatives0736

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives0768


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 188), mark5, mark188, template86, [
      (EN.Certificate.SharedKeys.v17087, maskMove462), (EN.Certificate.SharedKeys.v17531,
      maskMove1106)]⟩,
     ⟨(blockIndex 5), (blockIndex 189), mark5, mark189, template86, [
       (EN.Certificate.SharedKeys.v17088, maskMove462), (EN.Certificate.SharedKeys.v17532,
       maskMove1106)]⟩,
     ⟨(blockIndex 5), (blockIndex 191), mark5, mark191, template86, [
       (EN.Certificate.SharedKeys.v17081, maskMove462), (EN.Certificate.SharedKeys.v17528,
       maskMove1106)]⟩,
     ⟨(blockIndex 5), (blockIndex 192), mark5, mark192, template86, [
       (EN.Certificate.SharedKeys.v17092, maskMove462), (EN.Certificate.SharedKeys.v17535,
       maskMove1106)]⟩,
     ⟨(blockIndex 5), (blockIndex 193), mark5, mark193, template86, [
       (EN.Certificate.SharedKeys.v17090, maskMove462), (EN.Certificate.SharedKeys.v17533,
       maskMove1106)]⟩,
     ⟨(blockIndex 5), (blockIndex 194), mark5, mark194, template86, [
       (EN.Certificate.SharedKeys.v17091, maskMove462), (EN.Certificate.SharedKeys.v17534,
       maskMove1106)]⟩,
     ⟨(blockIndex 5), (blockIndex 196), mark5, mark196, template87, [
       (EN.Certificate.SharedKeys.v17111, maskMove505), (EN.Certificate.SharedKeys.v17542,
       maskMove1155)]⟩,
     ⟨(blockIndex 5), (blockIndex 197), mark5, mark197, template87, [
       (EN.Certificate.SharedKeys.v17112, maskMove505), (EN.Certificate.SharedKeys.v17543,
       maskMove1155)]⟩,
     ⟨(blockIndex 5), (blockIndex 199), mark5, mark199, template87, [
       (EN.Certificate.SharedKeys.v17116, maskMove505), (EN.Certificate.SharedKeys.v17546,
       maskMove1155)]⟩,
     ⟨(blockIndex 5), (blockIndex 200), mark5, mark200, template87, [
       (EN.Certificate.SharedKeys.v17114, maskMove505), (EN.Certificate.SharedKeys.v17544,
       maskMove1155)]⟩,
     ⟨(blockIndex 5), (blockIndex 201), mark5, mark201, template87, [
       (EN.Certificate.SharedKeys.v17115, maskMove505), (EN.Certificate.SharedKeys.v17545,
       maskMove1155)]⟩,
     ⟨(blockIndex 5), (blockIndex 203), mark5, mark203, template88, [
       (EN.Certificate.SharedKeys.v17142, maskMove506), (EN.Certificate.SharedKeys.v17557,
       maskMove1160)]⟩,
     ⟨(blockIndex 5), (blockIndex 204), mark5, mark204, template88, [
       (EN.Certificate.SharedKeys.v17143, maskMove506), (EN.Certificate.SharedKeys.v17558,
       maskMove1160)]⟩,
     ⟨(blockIndex 5), (blockIndex 206), mark5, mark206, template88, [
       (EN.Certificate.SharedKeys.v17136, maskMove506), (EN.Certificate.SharedKeys.v17554,
       maskMove1160)]⟩,
     ⟨(blockIndex 5), (blockIndex 207), mark5, mark207, template88, [
       (EN.Certificate.SharedKeys.v17147, maskMove506), (EN.Certificate.SharedKeys.v17561,
       maskMove1160)]⟩,
     ⟨(blockIndex 5), (blockIndex 208), mark5, mark208, template88, [
       (EN.Certificate.SharedKeys.v17145, maskMove506), (EN.Certificate.SharedKeys.v17559,
       maskMove1160)]⟩,
     ⟨(blockIndex 5), (blockIndex 209), mark5, mark209, template88, [
       (EN.Certificate.SharedKeys.v17146, maskMove506), (EN.Certificate.SharedKeys.v17560,
       maskMove1160)]⟩,
     ⟨(blockIndex 5), (blockIndex 211), mark5, mark211, template89, [
       (EN.Certificate.SharedKeys.v17321, maskMove513), (EN.Certificate.SharedKeys.v17585,
       maskMove1178)]⟩,
     ⟨(blockIndex 5), (blockIndex 212), mark5, mark212, template89, [
       (EN.Certificate.SharedKeys.v17322, maskMove513), (EN.Certificate.SharedKeys.v17586,
       maskMove1178)]⟩,
     ⟨(blockIndex 5), (blockIndex 214), mark5, mark214, template89, [
       (EN.Certificate.SharedKeys.v17327, maskMove513), (EN.Certificate.SharedKeys.v17587,
       maskMove1178)]⟩,
     ⟨(blockIndex 5), (blockIndex 215), mark5, mark215, template89, [
       (EN.Certificate.SharedKeys.v17324, maskMove513), (EN.Certificate.SharedKeys.v17571,
       maskMove1178)]⟩,
     ⟨(blockIndex 5), (blockIndex 216), mark5, mark216, template89, [
       (EN.Certificate.SharedKeys.v17325, maskMove513), (EN.Certificate.SharedKeys.v17576,
       maskMove1178)]⟩,
     ⟨(blockIndex 5), (blockIndex 217), mark5, mark217, template89, [
       (EN.Certificate.SharedKeys.v17326, maskMove513), (EN.Certificate.SharedKeys.v17581,
       maskMove1178)]⟩,
     ⟨(blockIndex 5), (blockIndex 219), mark5, mark219, template90, [
       (EN.Certificate.SharedKeys.v17360, maskMove514), (EN.Certificate.SharedKeys.v17616,
       maskMove1182)]⟩,
     ⟨(blockIndex 5), (blockIndex 220), mark5, mark220, template90, [
       (EN.Certificate.SharedKeys.v17361, maskMove514), (EN.Certificate.SharedKeys.v17617,
       maskMove1182)]⟩,
     ⟨(blockIndex 5), (blockIndex 222), mark5, mark222, template90, [
       (EN.Certificate.SharedKeys.v17353, maskMove514), (EN.Certificate.SharedKeys.v17596,
       maskMove1182)]⟩,
     ⟨(blockIndex 5), (blockIndex 223), mark5, mark223, template90, [
       (EN.Certificate.SharedKeys.v17366, maskMove514), (EN.Certificate.SharedKeys.v17618,
       maskMove1182)]⟩,
     ⟨(blockIndex 5), (blockIndex 224), mark5, mark224, template90, [
       (EN.Certificate.SharedKeys.v17363, maskMove514), (EN.Certificate.SharedKeys.v17602,
       maskMove1182)]⟩,
     ⟨(blockIndex 5), (blockIndex 225), mark5, mark225, template90, [
       (EN.Certificate.SharedKeys.v17364, maskMove514), (EN.Certificate.SharedKeys.v17607,
       maskMove1182)]⟩,
     ⟨(blockIndex 5), (blockIndex 226), mark5, mark226, template90, [
       (EN.Certificate.SharedKeys.v17365, maskMove514), (EN.Certificate.SharedKeys.v17612,
       maskMove1182)]⟩,
     ⟨(blockIndex 6), (blockIndex 6), mark6, mark6, template37, [
       (EN.Certificate.SharedKeys.v00822, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 7), mark6, mark7, template38, [
       (EN.Certificate.SharedKeys.v03816, maskMove2)]⟩] (by checked_rfl)

end Representatives0768

namespace Representatives0800


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 8), mark6, mark8, template37, [
      (EN.Certificate.SharedKeys.v00838, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 9), mark6, mark9, template38, [
       (EN.Certificate.SharedKeys.v03822, maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 10), mark6, mark10, template38, [
       (EN.Certificate.SharedKeys.v03822, maskMove3)]⟩,
     ⟨(blockIndex 6), (blockIndex 11), mark6, mark11, template37, [
       (EN.Certificate.SharedKeys.v00859, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 12), mark6, mark12, template38, [
       (EN.Certificate.SharedKeys.v03828, maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 13), mark6, mark13, template39, [
       (EN.Certificate.SharedKeys.v00784, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 14), mark6, mark14, template40, [
       (EN.Certificate.SharedKeys.v03881, maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 15), mark6, mark15, template39, [
       (EN.Certificate.SharedKeys.v00821, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 16), mark6, mark16, template40, [
       (EN.Certificate.SharedKeys.v03887, maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 17), mark6, mark17, template39, [
       (EN.Certificate.SharedKeys.v00837, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 18), mark6, mark18, template40, [
       (EN.Certificate.SharedKeys.v03892, maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 19), mark6, mark19, template39, [
       (EN.Certificate.SharedKeys.v00858, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 20), mark6, mark20, template40, [
       (EN.Certificate.SharedKeys.v03896, maskMove12)]⟩,
     ⟨(blockIndex 6), (blockIndex 21), mark6, mark21, template40, [
       (EN.Certificate.SharedKeys.v03896, maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 22), mark6, mark22, template41, [
       (EN.Certificate.SharedKeys.v03985, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 23), mark6, mark23, template41, [
       (EN.Certificate.SharedKeys.v04029, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 24), mark6, mark24, template41, [
       (EN.Certificate.SharedKeys.v04035, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 25), mark6, mark25, template41, [
       (EN.Certificate.SharedKeys.v04010, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 26), mark6, mark26, template41, [
       (EN.Certificate.SharedKeys.v04049, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 27), mark6, mark27, template41, [
       (EN.Certificate.SharedKeys.v04042, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 28), mark6, mark28, template42, [
       (EN.Certificate.SharedKeys.v00783, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 29), mark6, mark29, template43, [
       (EN.Certificate.SharedKeys.v03909, maskMove18)]⟩,
     ⟨(blockIndex 6), (blockIndex 30), mark6, mark30, template42, [
       (EN.Certificate.SharedKeys.v00820, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 31), mark6, mark31, template43, [
       (EN.Certificate.SharedKeys.v03928, maskMove18)]⟩,
     ⟨(blockIndex 6), (blockIndex 32), mark6, mark32, template42, [
       (EN.Certificate.SharedKeys.v00836, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 33), mark6, mark33, template43, [
       (EN.Certificate.SharedKeys.v03934, maskMove18)]⟩,
     ⟨(blockIndex 6), (blockIndex 34), mark6, mark34, template42, [
       (EN.Certificate.SharedKeys.v00857, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 35), mark6, mark35, template43, [
       (EN.Certificate.SharedKeys.v03941, maskMove18)]⟩,
     ⟨(blockIndex 6), (blockIndex 36), mark6, mark36, template43, [
       (EN.Certificate.SharedKeys.v03948, maskMove18)]⟩,
     ⟨(blockIndex 6), (blockIndex 37), mark6, mark37, template44, [
       (EN.Certificate.SharedKeys.v04085, maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 38), mark6, mark38, template44, [
       (EN.Certificate.SharedKeys.v04103, maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 39), mark6, mark39, template44, [
       (EN.Certificate.SharedKeys.v04108, maskMove20)]⟩] (by checked_rfl)

end Representatives0800

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives0832


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 40), mark6, mark40, template44, [
      (EN.Certificate.SharedKeys.v04085, maskMove22)]⟩,
     ⟨(blockIndex 6), (blockIndex 41), mark6, mark41, template44, [
       (EN.Certificate.SharedKeys.v04115, maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 42), mark6, mark42, template44, [
       (EN.Certificate.SharedKeys.v04115, maskMove22)]⟩,
     ⟨(blockIndex 6), (blockIndex 43), mark6, mark43, template45, [
       (EN.Certificate.SharedKeys.v04502, maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 44), mark6, mark44, template45, [
       (EN.Certificate.SharedKeys.v04519, maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 45), mark6, mark45, template45, [
       (EN.Certificate.SharedKeys.v04524, maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 46), mark6, mark46, template45, [
       (EN.Certificate.SharedKeys.v04531, maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 47), mark6, mark47, template45, [
       (EN.Certificate.SharedKeys.v04531, maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 48), mark6, mark48, template45, [
       (EN.Certificate.SharedKeys.v04537, maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 49), mark6, mark49, template46, [
       (EN.Certificate.SharedKeys.v04577, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 50), mark6, mark50, template46, [
       (EN.Certificate.SharedKeys.v04601, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 51), mark6, mark51, template46, [
       (EN.Certificate.SharedKeys.v04606, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 52), mark6, mark52, template46, [
       (EN.Certificate.SharedKeys.v04577, maskMove30)]⟩,
     ⟨(blockIndex 6), (blockIndex 53), mark6, mark53, template46, [
       (EN.Certificate.SharedKeys.v04619, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 54), mark6, mark54, template46, [
       (EN.Certificate.SharedKeys.v04612, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 55), mark6, mark55, template46, [
       (EN.Certificate.SharedKeys.v04619, maskMove30)]⟩,
     ⟨(blockIndex 6), (blockIndex 56), mark6, mark56, template47, [
       (EN.Certificate.SharedKeys.v00782, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 57), mark6, mark57, template48, [
       (EN.Certificate.SharedKeys.v04705, maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 58), mark6, mark58, template47, [
       (EN.Certificate.SharedKeys.v00819, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 59), mark6, mark59, template48, [
       (EN.Certificate.SharedKeys.v04700, maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 60), mark6, mark60, template47, [
       (EN.Certificate.SharedKeys.v00835, maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 61), mark6, mark61, template48, [
       (EN.Certificate.SharedKeys.v04712, maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 62), mark6, mark62, template47, [
       (EN.Certificate.SharedKeys.v00856, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 63), mark6, mark63, template48, [
       (EN.Certificate.SharedKeys.v04726, maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 64), mark6, mark64, template48, [
       (EN.Certificate.SharedKeys.v04719, maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 65), mark6, mark65, template49, [
       (EN.Certificate.SharedKeys.v04763, maskMove34)]⟩,
     ⟨(blockIndex 6), (blockIndex 66), mark6, mark66, template49, [
       (EN.Certificate.SharedKeys.v04788, maskMove34)]⟩,
     ⟨(blockIndex 6), (blockIndex 67), mark6, mark67, template49, [
       (EN.Certificate.SharedKeys.v04801, maskMove34)]⟩,
     ⟨(blockIndex 6), (blockIndex 68), mark6, mark68, template49, [
       (EN.Certificate.SharedKeys.v04794, maskMove34)]⟩,
     ⟨(blockIndex 6), (blockIndex 69), mark6, mark69, template49, [
       (EN.Certificate.SharedKeys.v04808, maskMove34)]⟩,
     ⟨(blockIndex 6), (blockIndex 70), mark6, mark70, template49, [
       (EN.Certificate.SharedKeys.v04815, maskMove34)]⟩,
     ⟨(blockIndex 6), (blockIndex 71), mark6, mark71, template50, [
       (EN.Certificate.SharedKeys.v05000, maskMove36)]⟩] (by checked_rfl)

end Representatives0832

namespace Representatives0864


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 72), mark6, mark72, template50, [
      (EN.Certificate.SharedKeys.v05018, maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 73), mark6, mark73, template50, [
       (EN.Certificate.SharedKeys.v05025, maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 74), mark6, mark74, template50, [
       (EN.Certificate.SharedKeys.v05036, maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 75), mark6, mark75, template50, [
       (EN.Certificate.SharedKeys.v05029, maskMove37)]⟩,
     ⟨(blockIndex 6), (blockIndex 76), mark6, mark76, template50, [
       (EN.Certificate.SharedKeys.v05043, maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 77), mark6, mark77, template51, [
       (EN.Certificate.SharedKeys.v05233, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 78), mark6, mark78, template51, [
       (EN.Certificate.SharedKeys.v05310, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 79), mark6, mark79, template51, [
       (EN.Certificate.SharedKeys.v05317, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 80), mark6, mark80, template51, [
       (EN.Certificate.SharedKeys.v05275, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 81), mark6, mark81, template51, [
       (EN.Certificate.SharedKeys.v05331, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 82), mark6, mark82, template51, [
       (EN.Certificate.SharedKeys.v05324, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 83), mark6, mark83, template51, [
       (EN.Certificate.SharedKeys.v05338, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 84), mark6, mark84, template52, [
       (EN.Certificate.SharedKeys.v05420, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 85), mark6, mark85, template52, [
       (EN.Certificate.SharedKeys.v05415, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 86), mark6, mark86, template52, [
       (EN.Certificate.SharedKeys.v05427, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 87), mark6, mark87, template52, [
       (EN.Certificate.SharedKeys.v05441, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 88), mark6, mark88, template52, [
       (EN.Certificate.SharedKeys.v05434, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 89), mark6, mark89, template52, [
       (EN.Certificate.SharedKeys.v05448, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 90), mark6, mark90, template53, [
       (EN.Certificate.SharedKeys.v05552, maskMove41)]⟩,
     ⟨(blockIndex 6), (blockIndex 91), mark6, mark91, template53, [
       (EN.Certificate.SharedKeys.v05587, maskMove41)]⟩,
     ⟨(blockIndex 6), (blockIndex 92), mark6, mark92, template53, [
       (EN.Certificate.SharedKeys.v05594, maskMove41)]⟩,
     ⟨(blockIndex 6), (blockIndex 93), mark6, mark93, template53, [
       (EN.Certificate.SharedKeys.v05510, maskMove41)]⟩,
     ⟨(blockIndex 6), (blockIndex 94), mark6, mark94, template53, [
       (EN.Certificate.SharedKeys.v05615, maskMove41)]⟩,
     ⟨(blockIndex 6), (blockIndex 95), mark6, mark95, template53, [
       (EN.Certificate.SharedKeys.v05601, maskMove41)]⟩,
     ⟨(blockIndex 6), (blockIndex 96), mark6, mark96, template53, [
       (EN.Certificate.SharedKeys.v05608, maskMove41)]⟩,
     ⟨(blockIndex 6), (blockIndex 97), mark6, mark97, template54, [
       (EN.Certificate.SharedKeys.v06220, maskMove42)]⟩,
     ⟨(blockIndex 6), (blockIndex 98), mark6, mark98, template54, [
       (EN.Certificate.SharedKeys.v06262, maskMove42)]⟩,
     ⟨(blockIndex 6), (blockIndex 99), mark6, mark99, template54, [
       (EN.Certificate.SharedKeys.v06269, maskMove42)]⟩,
     ⟨(blockIndex 6), (blockIndex 100), mark6, mark100, template54, [
       (EN.Certificate.SharedKeys.v06297, maskMove42)]⟩,
     ⟨(blockIndex 6), (blockIndex 101), mark6, mark101, template54, [
       (EN.Certificate.SharedKeys.v06276, maskMove42)]⟩,
     ⟨(blockIndex 6), (blockIndex 102), mark6, mark102, template54, [
       (EN.Certificate.SharedKeys.v06283, maskMove42)]⟩,
     ⟨(blockIndex 6), (blockIndex 103), mark6, mark103, template54, [
       (EN.Certificate.SharedKeys.v06290, maskMove42)]⟩] (by checked_rfl)

end Representatives0864

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives0896


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 104), mark6, mark104, template55, [
      (EN.Certificate.SharedKeys.v06472, maskMove43)]⟩,
     ⟨(blockIndex 6), (blockIndex 105), mark6, mark105, template55, [
       (EN.Certificate.SharedKeys.v06514, maskMove43)]⟩,
     ⟨(blockIndex 6), (blockIndex 106), mark6, mark106, template55, [
       (EN.Certificate.SharedKeys.v06521, maskMove43)]⟩,
     ⟨(blockIndex 6), (blockIndex 107), mark6, mark107, template55, [
       (EN.Certificate.SharedKeys.v06423, maskMove43)]⟩,
     ⟨(blockIndex 6), (blockIndex 108), mark6, mark108, template55, [
       (EN.Certificate.SharedKeys.v06549, maskMove43)]⟩,
     ⟨(blockIndex 6), (blockIndex 109), mark6, mark109, template55, [
       (EN.Certificate.SharedKeys.v06528, maskMove43)]⟩,
     ⟨(blockIndex 6), (blockIndex 110), mark6, mark110, template55, [
       (EN.Certificate.SharedKeys.v06535, maskMove43)]⟩,
     ⟨(blockIndex 6), (blockIndex 111), mark6, mark111, template55, [
       (EN.Certificate.SharedKeys.v06542, maskMove43)]⟩,
     ⟨(blockIndex 6), (blockIndex 112), mark6, mark112, template91, [
       (EN.Certificate.SharedKeys.v00781, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 113), mark6, mark113, template92, [
       (EN.Certificate.SharedKeys.v04712, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 114), mark6, mark114, template91, [
       (EN.Certificate.SharedKeys.v00818, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 115), mark6, mark115, template92, [
       (EN.Certificate.SharedKeys.v04731, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 116), mark6, mark116, template91, [
       (EN.Certificate.SharedKeys.v00835, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 117), mark6, mark117, template92, [
       (EN.Certificate.SharedKeys.v04712, maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 118), mark6, mark118, template91, [
       (EN.Certificate.SharedKeys.v00855, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 119), mark6, mark119, template92, [
       (EN.Certificate.SharedKeys.v04738, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 120), mark6, mark120, template92, [
       (EN.Certificate.SharedKeys.v04738, maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 121), mark6, mark121, template93, [
       (EN.Certificate.SharedKeys.v04769, maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 122), mark6, mark122, template93, [
       (EN.Certificate.SharedKeys.v04821, maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 123), mark6, mark123, template93, [
       (EN.Certificate.SharedKeys.v04801, maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 124), mark6, mark124, template93, [
       (EN.Certificate.SharedKeys.v04801, maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 125), mark6, mark125, template93, [
       (EN.Certificate.SharedKeys.v04827, maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 126), mark6, mark126, template93, [
       (EN.Certificate.SharedKeys.v04833, maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 127), mark6, mark127, template94, [
       (EN.Certificate.SharedKeys.v05007, maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 128), mark6, mark128, template94, [
       (EN.Certificate.SharedKeys.v05050, maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 129), mark6, mark129, template94, [
       (EN.Certificate.SharedKeys.v05025, maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 130), mark6, mark130, template94, [
       (EN.Certificate.SharedKeys.v05054, maskMove49)]⟩,
     ⟨(blockIndex 6), (blockIndex 131), mark6, mark131, template94, [
       (EN.Certificate.SharedKeys.v05035, maskMove49)]⟩,
     ⟨(blockIndex 6), (blockIndex 132), mark6, mark132, template94, [
       (EN.Certificate.SharedKeys.v05061, maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 133), mark6, mark133, template95, [
       (EN.Certificate.SharedKeys.v05240, maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 134), mark6, mark134, template95, [
       (EN.Certificate.SharedKeys.v05345, maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 135), mark6, mark135, template95, [
       (EN.Certificate.SharedKeys.v05317, maskMove50)]⟩] (by checked_rfl)

end Representatives0896

namespace Representatives0928


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 136), mark6, mark136, template95, [
      (EN.Certificate.SharedKeys.v05282, maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 137), mark6, mark137, template95, [
       (EN.Certificate.SharedKeys.v05359, maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 138), mark6, mark138, template95, [
       (EN.Certificate.SharedKeys.v05352, maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 139), mark6, mark139, template95, [
       (EN.Certificate.SharedKeys.v05366, maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 140), mark6, mark140, template96, [
       (EN.Certificate.SharedKeys.v05427, maskMove51)]⟩,
     ⟨(blockIndex 6), (blockIndex 141), mark6, mark141, template96, [
       (EN.Certificate.SharedKeys.v05453, maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 142), mark6, mark142, template96, [
       (EN.Certificate.SharedKeys.v05427, maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 143), mark6, mark143, template96, [
       (EN.Certificate.SharedKeys.v05465, maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 144), mark6, mark144, template96, [
       (EN.Certificate.SharedKeys.v05458, maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 145), mark6, mark145, template96, [
       (EN.Certificate.SharedKeys.v05465, maskMove51)]⟩,
     ⟨(blockIndex 6), (blockIndex 146), mark6, mark146, template97, [
       (EN.Certificate.SharedKeys.v05559, maskMove53)]⟩,
     ⟨(blockIndex 6), (blockIndex 147), mark6, mark147, template97, [
       (EN.Certificate.SharedKeys.v05622, maskMove53)]⟩,
     ⟨(blockIndex 6), (blockIndex 148), mark6, mark148, template97, [
       (EN.Certificate.SharedKeys.v05594, maskMove53)]⟩,
     ⟨(blockIndex 6), (blockIndex 149), mark6, mark149, template97, [
       (EN.Certificate.SharedKeys.v05517, maskMove53)]⟩,
     ⟨(blockIndex 6), (blockIndex 150), mark6, mark150, template97, [
       (EN.Certificate.SharedKeys.v05643, maskMove53)]⟩,
     ⟨(blockIndex 6), (blockIndex 151), mark6, mark151, template97, [
       (EN.Certificate.SharedKeys.v05629, maskMove53)]⟩,
     ⟨(blockIndex 6), (blockIndex 152), mark6, mark152, template97, [
       (EN.Certificate.SharedKeys.v05636, maskMove53)]⟩,
     ⟨(blockIndex 6), (blockIndex 153), mark6, mark153, template98, [
       (EN.Certificate.SharedKeys.v06227, maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 154), mark6, mark154, template98, [
       (EN.Certificate.SharedKeys.v06304, maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 155), mark6, mark155, template98, [
       (EN.Certificate.SharedKeys.v06269, maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 156), mark6, mark156, template98, [
       (EN.Certificate.SharedKeys.v06332, maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 157), mark6, mark157, template98, [
       (EN.Certificate.SharedKeys.v06311, maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 158), mark6, mark158, template98, [
       (EN.Certificate.SharedKeys.v06318, maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 159), mark6, mark159, template98, [
       (EN.Certificate.SharedKeys.v06325, maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 160), mark6, mark160, template99, [
       (EN.Certificate.SharedKeys.v06479, maskMove55)]⟩,
     ⟨(blockIndex 6), (blockIndex 161), mark6, mark161, template99, [
       (EN.Certificate.SharedKeys.v06556, maskMove55)]⟩,
     ⟨(blockIndex 6), (blockIndex 162), mark6, mark162, template99, [
       (EN.Certificate.SharedKeys.v06521, maskMove55)]⟩,
     ⟨(blockIndex 6), (blockIndex 163), mark6, mark163, template99, [
       (EN.Certificate.SharedKeys.v06430, maskMove55)]⟩,
     ⟨(blockIndex 6), (blockIndex 164), mark6, mark164, template99, [
       (EN.Certificate.SharedKeys.v06584, maskMove55)]⟩,
     ⟨(blockIndex 6), (blockIndex 165), mark6, mark165, template99, [
       (EN.Certificate.SharedKeys.v06563, maskMove55)]⟩,
     ⟨(blockIndex 6), (blockIndex 166), mark6, mark166, template99, [
       (EN.Certificate.SharedKeys.v06570, maskMove55)]⟩,
     ⟨(blockIndex 6), (blockIndex 167), mark6, mark167, template99, [
       (EN.Certificate.SharedKeys.v06577, maskMove55)]⟩] (by checked_rfl)

end Representatives0928

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives0960


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 168), mark6, mark168, template56, [
      (EN.Certificate.SharedKeys.v07023, maskMove56)]⟩,
     ⟨(blockIndex 6), (blockIndex 169), mark6, mark169, template56, [
       (EN.Certificate.SharedKeys.v07043, maskMove56)]⟩,
     ⟨(blockIndex 6), (blockIndex 170), mark6, mark170, template56, [
       (EN.Certificate.SharedKeys.v07049, maskMove56)]⟩,
     ⟨(blockIndex 6), (blockIndex 171), mark6, mark171, template56, [
       (EN.Certificate.SharedKeys.v07070, maskMove56)]⟩,
     ⟨(blockIndex 6), (blockIndex 172), mark6, mark172, template56, [
       (EN.Certificate.SharedKeys.v07056, maskMove56)]⟩,
     ⟨(blockIndex 6), (blockIndex 173), mark6, mark173, template56, [
       (EN.Certificate.SharedKeys.v07063, maskMove56)]⟩,
     ⟨(blockIndex 6), (blockIndex 174), mark6, mark174, template57, [
       (EN.Certificate.SharedKeys.v07141, maskMove58)]⟩,
     ⟨(blockIndex 6), (blockIndex 175), mark6, mark175, template57, [
       (EN.Certificate.SharedKeys.v07161, maskMove58)]⟩,
     ⟨(blockIndex 6), (blockIndex 176), mark6, mark176, template57, [
       (EN.Certificate.SharedKeys.v07167, maskMove58)]⟩,
     ⟨(blockIndex 6), (blockIndex 177), mark6, mark177, template57, [
       (EN.Certificate.SharedKeys.v07115, maskMove58)]⟩,
     ⟨(blockIndex 6), (blockIndex 178), mark6, mark178, template57, [
       (EN.Certificate.SharedKeys.v07188, maskMove58)]⟩,
     ⟨(blockIndex 6), (blockIndex 179), mark6, mark179, template57, [
       (EN.Certificate.SharedKeys.v07174, maskMove58)]⟩,
     ⟨(blockIndex 6), (blockIndex 180), mark6, mark180, template57, [
       (EN.Certificate.SharedKeys.v07181, maskMove58)]⟩,
     ⟨(blockIndex 6), (blockIndex 181), mark6, mark181, template58, [
       (EN.Certificate.SharedKeys.v07419, maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 182), mark6, mark182, template58, [
       (EN.Certificate.SharedKeys.v07444, maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 183), mark6, mark183, template58, [
       (EN.Certificate.SharedKeys.v07450, maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 184), mark6, mark184, template58, [
       (EN.Certificate.SharedKeys.v07468, maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 185), mark6, mark185, template58, [
       (EN.Certificate.SharedKeys.v07430, maskMove62)]⟩,
     ⟨(blockIndex 6), (blockIndex 186), mark6, mark186, template58, [
       (EN.Certificate.SharedKeys.v07456, maskMove62)]⟩,
     ⟨(blockIndex 6), (blockIndex 187), mark6, mark187, template58, [
       (EN.Certificate.SharedKeys.v07461, maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 188), mark6, mark188, template59, [
       (EN.Certificate.SharedKeys.v07509, maskMove64)]⟩,
     ⟨(blockIndex 6), (blockIndex 189), mark6, mark189, template59, [
       (EN.Certificate.SharedKeys.v07534, maskMove64)]⟩,
     ⟨(blockIndex 6), (blockIndex 190), mark6, mark190, template59, [
       (EN.Certificate.SharedKeys.v07540, maskMove64)]⟩,
     ⟨(blockIndex 6), (blockIndex 191), mark6, mark191, template59, [
       (EN.Certificate.SharedKeys.v07491, maskMove64)]⟩,
     ⟨(blockIndex 6), (blockIndex 192), mark6, mark192, template59, [
       (EN.Certificate.SharedKeys.v07558, maskMove64)]⟩,
     ⟨(blockIndex 6), (blockIndex 193), mark6, mark193, template59, [
       (EN.Certificate.SharedKeys.v07520, maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 194), mark6, mark194, template59, [
       (EN.Certificate.SharedKeys.v07546, maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 195), mark6, mark195, template59, [
       (EN.Certificate.SharedKeys.v07551, maskMove67)]⟩,
     ⟨(blockIndex 6), (blockIndex 196), mark6, mark196, template60, [
       (EN.Certificate.SharedKeys.v07576, maskMove68)]⟩,
     ⟨(blockIndex 6), (blockIndex 197), mark6, mark197, template60, [
       (EN.Certificate.SharedKeys.v07600, maskMove68)]⟩,
     ⟨(blockIndex 6), (blockIndex 198), mark6, mark198, template60, [
       (EN.Certificate.SharedKeys.v07606, maskMove68)]⟩,
     ⟨(blockIndex 6), (blockIndex 199), mark6, mark199, template60, [
       (EN.Certificate.SharedKeys.v07622, maskMove68)]⟩] (by checked_rfl)

end Representatives0960

namespace Representatives0992


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 200), mark6, mark200, template60, [
      (EN.Certificate.SharedKeys.v07586, maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 201), mark6, mark201, template60, [
       (EN.Certificate.SharedKeys.v07611, maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 202), mark6, mark202, template60, [
       (EN.Certificate.SharedKeys.v07615, maskMove71)]⟩,
     ⟨(blockIndex 6), (blockIndex 203), mark6, mark203, template61, [
       (EN.Certificate.SharedKeys.v07660, maskMove72)]⟩,
     ⟨(blockIndex 6), (blockIndex 204), mark6, mark204, template61, [
       (EN.Certificate.SharedKeys.v07684, maskMove72)]⟩,
     ⟨(blockIndex 6), (blockIndex 205), mark6, mark205, template61, [
       (EN.Certificate.SharedKeys.v07690, maskMove72)]⟩,
     ⟨(blockIndex 6), (blockIndex 206), mark6, mark206, template61, [
       (EN.Certificate.SharedKeys.v07643, maskMove72)]⟩,
     ⟨(blockIndex 6), (blockIndex 207), mark6, mark207, template61, [
       (EN.Certificate.SharedKeys.v07706, maskMove72)]⟩,
     ⟨(blockIndex 6), (blockIndex 208), mark6, mark208, template61, [
       (EN.Certificate.SharedKeys.v07670, maskMove74)]⟩,
     ⟨(blockIndex 6), (blockIndex 209), mark6, mark209, template61, [
       (EN.Certificate.SharedKeys.v07695, maskMove74)]⟩,
     ⟨(blockIndex 6), (blockIndex 210), mark6, mark210, template61, [
       (EN.Certificate.SharedKeys.v07699, maskMove75)]⟩,
     ⟨(blockIndex 6), (blockIndex 211), mark6, mark211, template62, [
       (EN.Certificate.SharedKeys.v07833, maskMove76)]⟩,
     ⟨(blockIndex 6), (blockIndex 212), mark6, mark212, template62, [
       (EN.Certificate.SharedKeys.v07846, maskMove76)]⟩,
     ⟨(blockIndex 6), (blockIndex 213), mark6, mark213, template62, [
       (EN.Certificate.SharedKeys.v07852, maskMove76)]⟩,
     ⟨(blockIndex 6), (blockIndex 214), mark6, mark214, template62, [
       (EN.Certificate.SharedKeys.v07859, maskMove76)]⟩,
     ⟨(blockIndex 6), (blockIndex 215), mark6, mark215, template62, [
       (EN.Certificate.SharedKeys.v07741, maskMove76)]⟩,
     ⟨(blockIndex 6), (blockIndex 216), mark6, mark216, template62, [
       (EN.Certificate.SharedKeys.v07773, maskMove76)]⟩,
     ⟨(blockIndex 6), (blockIndex 217), mark6, mark217, template62, [
       (EN.Certificate.SharedKeys.v07806, maskMove76)]⟩,
     ⟨(blockIndex 6), (blockIndex 218), mark6, mark218, template62, [
       (EN.Certificate.SharedKeys.v07813, maskMove77)]⟩,
     ⟨(blockIndex 6), (blockIndex 219), mark6, mark219, template63, [
       (EN.Certificate.SharedKeys.v08033, maskMove78)]⟩,
     ⟨(blockIndex 6), (blockIndex 220), mark6, mark220, template63, [
       (EN.Certificate.SharedKeys.v08046, maskMove78)]⟩,
     ⟨(blockIndex 6), (blockIndex 221), mark6, mark221, template63, [
       (EN.Certificate.SharedKeys.v08052, maskMove78)]⟩,
     ⟨(blockIndex 6), (blockIndex 222), mark6, mark222, template63, [
       (EN.Certificate.SharedKeys.v07903, maskMove78)]⟩,
     ⟨(blockIndex 6), (blockIndex 223), mark6, mark223, template63, [
       (EN.Certificate.SharedKeys.v08059, maskMove78)]⟩,
     ⟨(blockIndex 6), (blockIndex 224), mark6, mark224, template63, [
       (EN.Certificate.SharedKeys.v07941, maskMove78)]⟩,
     ⟨(blockIndex 6), (blockIndex 225), mark6, mark225, template63, [
       (EN.Certificate.SharedKeys.v07973, maskMove78)]⟩,
     ⟨(blockIndex 6), (blockIndex 226), mark6, mark226, template63, [
       (EN.Certificate.SharedKeys.v08006, maskMove78)]⟩,
     ⟨(blockIndex 6), (blockIndex 227), mark6, mark227, template63, [
       (EN.Certificate.SharedKeys.v08013, maskMove79)]⟩,
     ⟨(blockIndex 7), (blockIndex 7), mark7, mark7, template64, [
       (EN.Certificate.SharedKeys.v15944, maskMove80), (EN.Certificate.SharedKeys.v16196,
       maskMove758)]⟩,
     ⟨(blockIndex 7), (blockIndex 9), mark7, mark9, template64, [
       (EN.Certificate.SharedKeys.v15945, maskMove80), (EN.Certificate.SharedKeys.v16197,
       maskMove758)]⟩,
     ⟨(blockIndex 7), (blockIndex 10), mark7, mark10, template64, [
       (EN.Certificate.SharedKeys.v15945, maskMove81), (EN.Certificate.SharedKeys.v16193,
       maskMove759)]⟩,
     ⟨(blockIndex 7), (blockIndex 11), mark7, mark11, template65, [
       (EN.Certificate.SharedKeys.v03828, maskMove2)]⟩] (by checked_rfl)

end Representatives0992

end EN.Certificate.ReplayFlagActions.Block313
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives10048


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 80), (blockIndex 183), mark80, mark183, template461, [
      (EN.Certificate.SharedKeys.v26147, maskMove574), (EN.Certificate.SharedKeys.v28932,
      maskMove1258)]⟩,
     ⟨(blockIndex 80), (blockIndex 184), mark80, mark184, template461, [
       (EN.Certificate.SharedKeys.v26136, maskMove574), (EN.Certificate.SharedKeys.v28937,
       maskMove1258)]⟩,
     ⟨(blockIndex 80), (blockIndex 185), mark80, mark185, template461, [
       (EN.Certificate.SharedKeys.v26121, maskMove574), (EN.Certificate.SharedKeys.v28924,
       maskMove1259)]⟩,
     ⟨(blockIndex 80), (blockIndex 186), mark80, mark186, template461, [
       (EN.Certificate.SharedKeys.v26152, maskMove574), (EN.Certificate.SharedKeys.v28934,
       maskMove1258)]⟩,
     ⟨(blockIndex 80), (blockIndex 187), mark80, mark187, template461, [
       (EN.Certificate.SharedKeys.v26154, maskMove574), (EN.Certificate.SharedKeys.v28935,
       maskMove1258)]⟩,
     ⟨(blockIndex 80), (blockIndex 188), mark80, mark188, template462, [
       (EN.Certificate.SharedKeys.v26658, maskMove577), (EN.Certificate.SharedKeys.v28966,
       maskMove1261)]⟩,
     ⟨(blockIndex 80), (blockIndex 189), mark80, mark189, template462, [
       (EN.Certificate.SharedKeys.v26698, maskMove577), (EN.Certificate.SharedKeys.v28977,
       maskMove1261)]⟩,
     ⟨(blockIndex 80), (blockIndex 190), mark80, mark190, template462, [
       (EN.Certificate.SharedKeys.v26704, maskMove577), (EN.Certificate.SharedKeys.v28978,
       maskMove1261)]⟩,
     ⟨(blockIndex 80), (blockIndex 191), mark80, mark191, template462, [
       (EN.Certificate.SharedKeys.v26692, maskMove577), (EN.Certificate.SharedKeys.v28959,
       maskMove1261)]⟩,
     ⟨(blockIndex 80), (blockIndex 192), mark80, mark192, template462, [
       (EN.Certificate.SharedKeys.v26685, maskMove577), (EN.Certificate.SharedKeys.v28983,
       maskMove1261)]⟩,
     ⟨(blockIndex 80), (blockIndex 193), mark80, mark193, template462, [
       (EN.Certificate.SharedKeys.v26668, maskMove577), (EN.Certificate.SharedKeys.v28970,
       maskMove1262)]⟩,
     ⟨(blockIndex 80), (blockIndex 194), mark80, mark194, template462, [
       (EN.Certificate.SharedKeys.v26705, maskMove577), (EN.Certificate.SharedKeys.v28980,
       maskMove1261)]⟩,
     ⟨(blockIndex 80), (blockIndex 195), mark80, mark195, template462, [
       (EN.Certificate.SharedKeys.v26706, maskMove577), (EN.Certificate.SharedKeys.v28981,
       maskMove1261)]⟩,
     ⟨(blockIndex 80), (blockIndex 196), mark80, mark196, template463, [
       (EN.Certificate.SharedKeys.v29110, maskMove613), (EN.Certificate.SharedKeys.v29386,
       maskMove1293)]⟩,
     ⟨(blockIndex 80), (blockIndex 197), mark80, mark197, template463, [
       (EN.Certificate.SharedKeys.v29117, maskMove613), (EN.Certificate.SharedKeys.v29393,
       maskMove1293)]⟩,
     ⟨(blockIndex 80), (blockIndex 198), mark80, mark198, template463, [
       (EN.Certificate.SharedKeys.v29118, maskMove613), (EN.Certificate.SharedKeys.v29394,
       maskMove1293)]⟩,
     ⟨(blockIndex 80), (blockIndex 199), mark80, mark199, template463, [
       (EN.Certificate.SharedKeys.v29120, maskMove613), (EN.Certificate.SharedKeys.v29396,
       maskMove1293)]⟩,
     ⟨(blockIndex 80), (blockIndex 200), mark80, mark200, template463, [
       (EN.Certificate.SharedKeys.v29095, maskMove613), (EN.Certificate.SharedKeys.v29371,
       maskMove1293)]⟩,
     ⟨(blockIndex 80), (blockIndex 201), mark80, mark201, template463, [
       (EN.Certificate.SharedKeys.v29086, maskMove613), (EN.Certificate.SharedKeys.v29362,
       maskMove1293)]⟩,
     ⟨(blockIndex 80), (blockIndex 202), mark80, mark202, template463, [
       (EN.Certificate.SharedKeys.v29103, maskMove613), (EN.Certificate.SharedKeys.v29379,
       maskMove1293)]⟩,
     ⟨(blockIndex 80), (blockIndex 203), mark80, mark203, template464, [
       (EN.Certificate.SharedKeys.v29176, maskMove615), (EN.Certificate.SharedKeys.v29464,
       maskMove1295)]⟩,
     ⟨(blockIndex 80), (blockIndex 204), mark80, mark204, template464, [
       (EN.Certificate.SharedKeys.v29183, maskMove615), (EN.Certificate.SharedKeys.v29471,
       maskMove1295)]⟩,
     ⟨(blockIndex 80), (blockIndex 205), mark80, mark205, template464, [
       (EN.Certificate.SharedKeys.v29184, maskMove615), (EN.Certificate.SharedKeys.v29472,
       maskMove1295)]⟩,
     ⟨(blockIndex 80), (blockIndex 206), mark80, mark206, template464, [
       (EN.Certificate.SharedKeys.v29142, maskMove615), (EN.Certificate.SharedKeys.v29419,
       maskMove1295)]⟩,
     ⟨(blockIndex 80), (blockIndex 207), mark80, mark207, template464, [
       (EN.Certificate.SharedKeys.v29186, maskMove615), (EN.Certificate.SharedKeys.v29474,
       maskMove1295)]⟩,
     ⟨(blockIndex 80), (blockIndex 208), mark80, mark208, template464, [
       (EN.Certificate.SharedKeys.v29161, maskMove615), (EN.Certificate.SharedKeys.v29449,
       maskMove1295)]⟩,
     ⟨(blockIndex 80), (blockIndex 209), mark80, mark209, template464, [
       (EN.Certificate.SharedKeys.v29152, maskMove615), (EN.Certificate.SharedKeys.v29440,
       maskMove1295)]⟩,
     ⟨(blockIndex 80), (blockIndex 210), mark80, mark210, template464, [
       (EN.Certificate.SharedKeys.v29169, maskMove615), (EN.Certificate.SharedKeys.v29457,
       maskMove1295)]⟩,
     ⟨(blockIndex 80), (blockIndex 211), mark80, mark211, template465, [
       (EN.Certificate.SharedKeys.v29242, maskMove624), (EN.Certificate.SharedKeys.v29542,
       maskMove1305)]⟩,
     ⟨(blockIndex 80), (blockIndex 212), mark80, mark212, template465, [
       (EN.Certificate.SharedKeys.v29249, maskMove624), (EN.Certificate.SharedKeys.v29549,
       maskMove1305)]⟩,
     ⟨(blockIndex 80), (blockIndex 213), mark80, mark213, template465, [
       (EN.Certificate.SharedKeys.v29250, maskMove624), (EN.Certificate.SharedKeys.v29550,
       maskMove1305)]⟩,
     ⟨(blockIndex 80), (blockIndex 214), mark80, mark214, template465, [
       (EN.Certificate.SharedKeys.v29252, maskMove624), (EN.Certificate.SharedKeys.v29552,
       maskMove1305)]⟩] (by checked_rfl)

end Representatives10048

namespace Representatives10080


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 80), (blockIndex 215), mark80, mark215, template465, [
      (EN.Certificate.SharedKeys.v29208, maskMove624), (EN.Certificate.SharedKeys.v29497,
      maskMove1305)]⟩,
     ⟨(blockIndex 80), (blockIndex 216), mark80, mark216, template465, [
       (EN.Certificate.SharedKeys.v29227, maskMove624), (EN.Certificate.SharedKeys.v29527,
       maskMove1305)]⟩,
     ⟨(blockIndex 80), (blockIndex 217), mark80, mark217, template465, [
       (EN.Certificate.SharedKeys.v29218, maskMove624), (EN.Certificate.SharedKeys.v29518,
       maskMove1305)]⟩,
     ⟨(blockIndex 80), (blockIndex 218), mark80, mark218, template465, [
       (EN.Certificate.SharedKeys.v29235, maskMove624), (EN.Certificate.SharedKeys.v29535,
       maskMove1305)]⟩,
     ⟨(blockIndex 80), (blockIndex 219), mark80, mark219, template466, [
       (EN.Certificate.SharedKeys.v29320, maskMove626), (EN.Certificate.SharedKeys.v29633,
       maskMove1308)]⟩,
     ⟨(blockIndex 80), (blockIndex 220), mark80, mark220, template466, [
       (EN.Certificate.SharedKeys.v29327, maskMove626), (EN.Certificate.SharedKeys.v29640,
       maskMove1308)]⟩,
     ⟨(blockIndex 80), (blockIndex 221), mark80, mark221, template466, [
       (EN.Certificate.SharedKeys.v29328, maskMove626), (EN.Certificate.SharedKeys.v29641,
       maskMove1308)]⟩,
     ⟨(blockIndex 80), (blockIndex 222), mark80, mark222, template466, [
       (EN.Certificate.SharedKeys.v29275, maskMove626), (EN.Certificate.SharedKeys.v29576,
       maskMove1308)]⟩,
     ⟨(blockIndex 80), (blockIndex 223), mark80, mark223, template466, [
       (EN.Certificate.SharedKeys.v29330, maskMove626), (EN.Certificate.SharedKeys.v29643,
       maskMove1308)]⟩,
     ⟨(blockIndex 80), (blockIndex 224), mark80, mark224, template466, [
       (EN.Certificate.SharedKeys.v29286, maskMove626), (EN.Certificate.SharedKeys.v29588,
       maskMove1308)]⟩,
     ⟨(blockIndex 80), (blockIndex 225), mark80, mark225, template466, [
       (EN.Certificate.SharedKeys.v29305, maskMove626), (EN.Certificate.SharedKeys.v29618,
       maskMove1308)]⟩,
     ⟨(blockIndex 80), (blockIndex 226), mark80, mark226, template466, [
       (EN.Certificate.SharedKeys.v29296, maskMove626), (EN.Certificate.SharedKeys.v29609,
       maskMove1308)]⟩,
     ⟨(blockIndex 80), (blockIndex 227), mark80, mark227, template466, [
       (EN.Certificate.SharedKeys.v29313, maskMove626), (EN.Certificate.SharedKeys.v29626,
       maskMove1308)]⟩,
     ⟨(blockIndex 81), (blockIndex 81), mark81, mark81, template449, [
       (EN.Certificate.SharedKeys.v18916, maskMove272), (EN.Certificate.SharedKeys.v22647,
       maskMove926)]⟩,
     ⟨(blockIndex 81), (blockIndex 82), mark81, mark82, template449, [
       (EN.Certificate.SharedKeys.v18913, maskMove273), (EN.Certificate.SharedKeys.v22643,
       maskMove927)]⟩,
     ⟨(blockIndex 81), (blockIndex 83), mark81, mark83, template449, [
       (EN.Certificate.SharedKeys.v18917, maskMove273), (EN.Certificate.SharedKeys.v22649,
       maskMove927)]⟩,
     ⟨(blockIndex 81), (blockIndex 84), mark81, mark84, template450, [
       (EN.Certificate.SharedKeys.v25673, maskMove281), (EN.Certificate.SharedKeys.v26179,
       maskMove935)]⟩,
     ⟨(blockIndex 81), (blockIndex 85), mark81, mark85, template450, [
       (EN.Certificate.SharedKeys.v25674, maskMove282), (EN.Certificate.SharedKeys.v26187,
       maskMove935)]⟩,
     ⟨(blockIndex 81), (blockIndex 86), mark81, mark86, template450, [
       (EN.Certificate.SharedKeys.v25684, maskMove281), (EN.Certificate.SharedKeys.v26194,
       maskMove935)]⟩,
     ⟨(blockIndex 81), (blockIndex 87), mark81, mark87, template450, [
       (EN.Certificate.SharedKeys.v25691, maskMove281), (EN.Certificate.SharedKeys.v26215,
       maskMove935)]⟩,
     ⟨(blockIndex 81), (blockIndex 88), mark81, mark88, template450, [
       (EN.Certificate.SharedKeys.v25693, maskMove281), (EN.Certificate.SharedKeys.v26205,
       maskMove935)]⟩,
     ⟨(blockIndex 81), (blockIndex 89), mark81, mark89, template450, [
       (EN.Certificate.SharedKeys.v25692, maskMove281), (EN.Certificate.SharedKeys.v26209,
       maskMove935)]⟩,
     ⟨(blockIndex 81), (blockIndex 90), mark81, mark90, template451, [
       (EN.Certificate.SharedKeys.v25701, maskMove285), (EN.Certificate.SharedKeys.v26245,
       maskMove937)]⟩,
     ⟨(blockIndex 81), (blockIndex 91), mark81, mark91, template451, [
       (EN.Certificate.SharedKeys.v25709, maskMove285), (EN.Certificate.SharedKeys.v26253,
       maskMove937)]⟩,
     ⟨(blockIndex 81), (blockIndex 92), mark81, mark92, template451, [
       (EN.Certificate.SharedKeys.v25715, maskMove285), (EN.Certificate.SharedKeys.v26260,
       maskMove937)]⟩,
     ⟨(blockIndex 81), (blockIndex 93), mark81, mark93, template451, [
       (EN.Certificate.SharedKeys.v25703, maskMove286), (EN.Certificate.SharedKeys.v26226,
       maskMove937)]⟩,
     ⟨(blockIndex 81), (blockIndex 94), mark81, mark94, template451, [
       (EN.Certificate.SharedKeys.v25722, maskMove285), (EN.Certificate.SharedKeys.v26281,
       maskMove937)]⟩,
     ⟨(blockIndex 81), (blockIndex 95), mark81, mark95, template451, [
       (EN.Certificate.SharedKeys.v25723, maskMove285), (EN.Certificate.SharedKeys.v26271,
       maskMove937)]⟩,
     ⟨(blockIndex 81), (blockIndex 96), mark81, mark96, template451, [
       (EN.Certificate.SharedKeys.v25720, maskMove286), (EN.Certificate.SharedKeys.v26275,
       maskMove937)]⟩,
     ⟨(blockIndex 81), (blockIndex 97), mark81, mark97, template452, [
       (EN.Certificate.SharedKeys.v25871, maskMove293), (EN.Certificate.SharedKeys.v26848,
       maskMove947)]⟩,
     ⟨(blockIndex 81), (blockIndex 98), mark81, mark98, template452, [
       (EN.Certificate.SharedKeys.v25880, maskMove293), (EN.Certificate.SharedKeys.v26867,
       maskMove947)]⟩,
     ⟨(blockIndex 81), (blockIndex 99), mark81, mark99, template452, [
       (EN.Certificate.SharedKeys.v25895, maskMove293), (EN.Certificate.SharedKeys.v26875,
       maskMove947)]⟩] (by checked_rfl)

end Representatives10080

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives10112


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 100), mark81, mark100, template452, [
      (EN.Certificate.SharedKeys.v25910, maskMove293), (EN.Certificate.SharedKeys.v26902,
      maskMove947)]⟩,
     ⟨(blockIndex 81), (blockIndex 101), mark81, mark101, template452, [
       (EN.Certificate.SharedKeys.v25901, maskMove293), (EN.Certificate.SharedKeys.v26882,
       maskMove947)]⟩,
     ⟨(blockIndex 81), (blockIndex 102), mark81, mark102, template452, [
       (EN.Certificate.SharedKeys.v25912, maskMove293), (EN.Certificate.SharedKeys.v26897,
       maskMove947)]⟩,
     ⟨(blockIndex 81), (blockIndex 103), mark81, mark103, template452, [
       (EN.Certificate.SharedKeys.v25911, maskMove293), (EN.Certificate.SharedKeys.v26893,
       maskMove947)]⟩,
     ⟨(blockIndex 81), (blockIndex 104), mark81, mark104, template453, [
       (EN.Certificate.SharedKeys.v25927, maskMove295), (EN.Certificate.SharedKeys.v26926,
       maskMove949)]⟩,
     ⟨(blockIndex 81), (blockIndex 105), mark81, mark105, template453, [
       (EN.Certificate.SharedKeys.v25936, maskMove295), (EN.Certificate.SharedKeys.v26945,
       maskMove949)]⟩,
     ⟨(blockIndex 81), (blockIndex 106), mark81, mark106, template453, [
       (EN.Certificate.SharedKeys.v25943, maskMove295), (EN.Certificate.SharedKeys.v26953,
       maskMove949)]⟩,
     ⟨(blockIndex 81), (blockIndex 107), mark81, mark107, template453, [
       (EN.Certificate.SharedKeys.v25929, maskMove296), (EN.Certificate.SharedKeys.v26915,
       maskMove949)]⟩,
     ⟨(blockIndex 81), (blockIndex 108), mark81, mark108, template453, [
       (EN.Certificate.SharedKeys.v25954, maskMove295), (EN.Certificate.SharedKeys.v26980,
       maskMove949)]⟩,
     ⟨(blockIndex 81), (blockIndex 109), mark81, mark109, template453, [
       (EN.Certificate.SharedKeys.v25947, maskMove295), (EN.Certificate.SharedKeys.v26960,
       maskMove949)]⟩,
     ⟨(blockIndex 81), (blockIndex 110), mark81, mark110, template453, [
       (EN.Certificate.SharedKeys.v25955, maskMove295), (EN.Certificate.SharedKeys.v26975,
       maskMove949)]⟩,
     ⟨(blockIndex 81), (blockIndex 111), mark81, mark111, template453, [
       (EN.Certificate.SharedKeys.v25952, maskMove296), (EN.Certificate.SharedKeys.v26971,
       maskMove949)]⟩,
     ⟨(blockIndex 81), (blockIndex 137), mark81, mark137, template454, [
       (EN.Certificate.SharedKeys.v24252, maskMove411), (EN.Certificate.SharedKeys.v26476,
       maskMove1042)]⟩,
     ⟨(blockIndex 81), (blockIndex 138), mark81, mark138, template454, [
       (EN.Certificate.SharedKeys.v24245, maskMove410), (EN.Certificate.SharedKeys.v26468,
       maskMove1041)]⟩,
     ⟨(blockIndex 81), (blockIndex 139), mark81, mark139, template454, [
       (EN.Certificate.SharedKeys.v24255, maskMove410), (EN.Certificate.SharedKeys.v26480,
       maskMove1041)]⟩,
     ⟨(blockIndex 81), (blockIndex 140), mark81, mark140, template455, [
       (EN.Certificate.SharedKeys.v27526, maskMove423), (EN.Certificate.SharedKeys.v27831,
       maskMove1055)]⟩,
     ⟨(blockIndex 81), (blockIndex 141), mark81, mark141, template455, [
       (EN.Certificate.SharedKeys.v27533, maskMove423), (EN.Certificate.SharedKeys.v27839,
       maskMove1055)]⟩,
     ⟨(blockIndex 81), (blockIndex 142), mark81, mark142, template455, [
       (EN.Certificate.SharedKeys.v27539, maskMove423), (EN.Certificate.SharedKeys.v27846,
       maskMove1055)]⟩,
     ⟨(blockIndex 81), (blockIndex 143), mark81, mark143, template455, [
       (EN.Certificate.SharedKeys.v27554, maskMove423), (EN.Certificate.SharedKeys.v27867,
       maskMove1055)]⟩,
     ⟨(blockIndex 81), (blockIndex 144), mark81, mark144, template455, [
       (EN.Certificate.SharedKeys.v27544, maskMove423), (EN.Certificate.SharedKeys.v27857,
       maskMove1055)]⟩,
     ⟨(blockIndex 81), (blockIndex 145), mark81, mark145, template455, [
       (EN.Certificate.SharedKeys.v27548, maskMove423), (EN.Certificate.SharedKeys.v27861,
       maskMove1055)]⟩,
     ⟨(blockIndex 81), (blockIndex 146), mark81, mark146, template456, [
       (EN.Certificate.SharedKeys.v27581, maskMove425), (EN.Certificate.SharedKeys.v27897,
       maskMove1058)]⟩,
     ⟨(blockIndex 81), (blockIndex 147), mark81, mark147, template456, [
       (EN.Certificate.SharedKeys.v27588, maskMove425), (EN.Certificate.SharedKeys.v27905,
       maskMove1058)]⟩,
     ⟨(blockIndex 81), (blockIndex 148), mark81, mark148, template456, [
       (EN.Certificate.SharedKeys.v27594, maskMove425), (EN.Certificate.SharedKeys.v27912,
       maskMove1058)]⟩,
     ⟨(blockIndex 81), (blockIndex 149), mark81, mark149, template456, [
       (EN.Certificate.SharedKeys.v27564, maskMove425), (EN.Certificate.SharedKeys.v27878,
       maskMove1058)]⟩,
     ⟨(blockIndex 81), (blockIndex 150), mark81, mark150, template456, [
       (EN.Certificate.SharedKeys.v27609, maskMove425), (EN.Certificate.SharedKeys.v27933,
       maskMove1058)]⟩,
     ⟨(blockIndex 81), (blockIndex 151), mark81, mark151, template456, [
       (EN.Certificate.SharedKeys.v27599, maskMove425), (EN.Certificate.SharedKeys.v27923,
       maskMove1058)]⟩,
     ⟨(blockIndex 81), (blockIndex 152), mark81, mark152, template456, [
       (EN.Certificate.SharedKeys.v27603, maskMove425), (EN.Certificate.SharedKeys.v27927,
       maskMove1058)]⟩,
     ⟨(blockIndex 81), (blockIndex 153), mark81, mark153, template457, [
       (EN.Certificate.SharedKeys.v28330, maskMove433), (EN.Certificate.SharedKeys.v29022,
       maskMove1066)]⟩,
     ⟨(blockIndex 81), (blockIndex 154), mark81, mark154, template457, [
       (EN.Certificate.SharedKeys.v28338, maskMove433), (EN.Certificate.SharedKeys.v29029,
       maskMove1066)]⟩,
     ⟨(blockIndex 81), (blockIndex 155), mark81, mark155, template457, [
       (EN.Certificate.SharedKeys.v28345, maskMove433), (EN.Certificate.SharedKeys.v29034,
       maskMove1066)]⟩,
     ⟨(blockIndex 81), (blockIndex 156), mark81, mark156, template457, [
       (EN.Certificate.SharedKeys.v28366, maskMove433), (EN.Certificate.SharedKeys.v29037,
       maskMove1067)]⟩] (by checked_rfl)

end Representatives10112

namespace Representatives10144


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 157), mark81, mark157, template457, [
      (EN.Certificate.SharedKeys.v28351, maskMove433), (EN.Certificate.SharedKeys.v29012,
      maskMove1067)]⟩,
     ⟨(blockIndex 81), (blockIndex 158), mark81, mark158, template457, [
       (EN.Certificate.SharedKeys.v28356, maskMove433), (EN.Certificate.SharedKeys.v29028,
       maskMove1067)]⟩,
     ⟨(blockIndex 81), (blockIndex 159), mark81, mark159, template457, [
       (EN.Certificate.SharedKeys.v28360, maskMove433), (EN.Certificate.SharedKeys.v29033,
       maskMove1067)]⟩,
     ⟨(blockIndex 81), (blockIndex 160), mark81, mark160, template458, [
       (EN.Certificate.SharedKeys.v28396, maskMove436), (EN.Certificate.SharedKeys.v29065,
       maskMove1069)]⟩,
     ⟨(blockIndex 81), (blockIndex 161), mark81, mark161, template458, [
       (EN.Certificate.SharedKeys.v28404, maskMove436), (EN.Certificate.SharedKeys.v29072,
       maskMove1069)]⟩,
     ⟨(blockIndex 81), (blockIndex 162), mark81, mark162, template458, [
       (EN.Certificate.SharedKeys.v28411, maskMove436), (EN.Certificate.SharedKeys.v29077,
       maskMove1069)]⟩,
     ⟨(blockIndex 81), (blockIndex 163), mark81, mark163, template458, [
       (EN.Certificate.SharedKeys.v28377, maskMove436), (EN.Certificate.SharedKeys.v29045,
       maskMove1070)]⟩,
     ⟨(blockIndex 81), (blockIndex 164), mark81, mark164, template458, [
       (EN.Certificate.SharedKeys.v28432, maskMove436), (EN.Certificate.SharedKeys.v29080,
       maskMove1070)]⟩,
     ⟨(blockIndex 81), (blockIndex 165), mark81, mark165, template458, [
       (EN.Certificate.SharedKeys.v28417, maskMove436), (EN.Certificate.SharedKeys.v29055,
       maskMove1070)]⟩,
     ⟨(blockIndex 81), (blockIndex 166), mark81, mark166, template458, [
       (EN.Certificate.SharedKeys.v28422, maskMove436), (EN.Certificate.SharedKeys.v29071,
       maskMove1070)]⟩,
     ⟨(blockIndex 81), (blockIndex 167), mark81, mark167, template458, [
       (EN.Certificate.SharedKeys.v28426, maskMove436), (EN.Certificate.SharedKeys.v29076,
       maskMove1070)]⟩,
     ⟨(blockIndex 81), (blockIndex 168), mark81, mark168, template459, [
       (EN.Certificate.SharedKeys.v25984, maskMove559), (EN.Certificate.SharedKeys.v28143,
       maskMove1244)]⟩,
     ⟨(blockIndex 81), (blockIndex 169), mark81, mark169, template459, [
       (EN.Certificate.SharedKeys.v26000, maskMove559), (EN.Certificate.SharedKeys.v28160,
       maskMove1244)]⟩,
     ⟨(blockIndex 81), (blockIndex 170), mark81, mark170, template459, [
       (EN.Certificate.SharedKeys.v26001, maskMove559), (EN.Certificate.SharedKeys.v28167,
       maskMove1244)]⟩,
     ⟨(blockIndex 81), (blockIndex 171), mark81, mark171, template459, [
       (EN.Certificate.SharedKeys.v25999, maskMove559), (EN.Certificate.SharedKeys.v28187,
       maskMove1244)]⟩,
     ⟨(blockIndex 81), (blockIndex 172), mark81, mark172, template459, [
       (EN.Certificate.SharedKeys.v26003, maskMove559), (EN.Certificate.SharedKeys.v28178,
       maskMove1244)]⟩,
     ⟨(blockIndex 81), (blockIndex 173), mark81, mark173, template459, [
       (EN.Certificate.SharedKeys.v26005, maskMove559), (EN.Certificate.SharedKeys.v28182,
       maskMove1244)]⟩,
     ⟨(blockIndex 81), (blockIndex 174), mark81, mark174, template460, [
       (EN.Certificate.SharedKeys.v26544, maskMove561), (EN.Certificate.SharedKeys.v28209,
       maskMove1246)]⟩,
     ⟨(blockIndex 81), (blockIndex 175), mark81, mark175, template460, [
       (EN.Certificate.SharedKeys.v26563, maskMove561), (EN.Certificate.SharedKeys.v28226,
       maskMove1246)]⟩,
     ⟨(blockIndex 81), (blockIndex 176), mark81, mark176, template460, [
       (EN.Certificate.SharedKeys.v26565, maskMove561), (EN.Certificate.SharedKeys.v28233,
       maskMove1246)]⟩,
     ⟨(blockIndex 81), (blockIndex 177), mark81, mark177, template460, [
       (EN.Certificate.SharedKeys.v26562, maskMove561), (EN.Certificate.SharedKeys.v28199,
       maskMove1246)]⟩,
     ⟨(blockIndex 81), (blockIndex 178), mark81, mark178, template460, [
       (EN.Certificate.SharedKeys.v26561, maskMove561), (EN.Certificate.SharedKeys.v28253,
       maskMove1246)]⟩,
     ⟨(blockIndex 81), (blockIndex 179), mark81, mark179, template460, [
       (EN.Certificate.SharedKeys.v26566, maskMove561), (EN.Certificate.SharedKeys.v28244,
       maskMove1246)]⟩,
     ⟨(blockIndex 81), (blockIndex 180), mark81, mark180, template460, [
       (EN.Certificate.SharedKeys.v26567, maskMove561), (EN.Certificate.SharedKeys.v28248,
       maskMove1246)]⟩,
     ⟨(blockIndex 81), (blockIndex 181), mark81, mark181, template461, [
       (EN.Certificate.SharedKeys.v26109, maskMove574), (EN.Certificate.SharedKeys.v28928,
       maskMove1258)]⟩,
     ⟨(blockIndex 81), (blockIndex 182), mark81, mark182, template461, [
       (EN.Certificate.SharedKeys.v26134, maskMove574), (EN.Certificate.SharedKeys.v28944,
       maskMove1258)]⟩,
     ⟨(blockIndex 81), (blockIndex 183), mark81, mark183, template461, [
       (EN.Certificate.SharedKeys.v26135, maskMove574), (EN.Certificate.SharedKeys.v28949,
       maskMove1258)]⟩,
     ⟨(blockIndex 81), (blockIndex 184), mark81, mark184, template461, [
       (EN.Certificate.SharedKeys.v26133, maskMove574), (EN.Certificate.SharedKeys.v28954,
       maskMove1258)]⟩,
     ⟨(blockIndex 81), (blockIndex 185), mark81, mark185, template461, [
       (EN.Certificate.SharedKeys.v26118, maskMove574), (EN.Certificate.SharedKeys.v28928,
       maskMove1259)]⟩,
     ⟨(blockIndex 81), (blockIndex 186), mark81, mark186, template461, [
       (EN.Certificate.SharedKeys.v26137, maskMove574), (EN.Certificate.SharedKeys.v28944,
       maskMove1259)]⟩,
     ⟨(blockIndex 81), (blockIndex 187), mark81, mark187, template461, [
       (EN.Certificate.SharedKeys.v26139, maskMove574), (EN.Certificate.SharedKeys.v28949,
       maskMove1259)]⟩,
     ⟨(blockIndex 81), (blockIndex 188), mark81, mark188, template462, [
       (EN.Certificate.SharedKeys.v26655, maskMove577), (EN.Certificate.SharedKeys.v28974,
       maskMove1261)]⟩] (by checked_rfl)

end Representatives10144

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives10176


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 189), mark81, mark189, template462, [
      (EN.Certificate.SharedKeys.v26684, maskMove577), (EN.Certificate.SharedKeys.v28990,
      maskMove1261)]⟩,
     ⟨(blockIndex 81), (blockIndex 190), mark81, mark190, template462, [
       (EN.Certificate.SharedKeys.v26686, maskMove577), (EN.Certificate.SharedKeys.v28995,
       maskMove1261)]⟩,
     ⟨(blockIndex 81), (blockIndex 191), mark81, mark191, template462, [
       (EN.Certificate.SharedKeys.v26683, maskMove577), (EN.Certificate.SharedKeys.v28963,
       maskMove1261)]⟩,
     ⟨(blockIndex 81), (blockIndex 192), mark81, mark192, template462, [
       (EN.Certificate.SharedKeys.v26682, maskMove577), (EN.Certificate.SharedKeys.v29000,
       maskMove1261)]⟩,
     ⟨(blockIndex 81), (blockIndex 193), mark81, mark193, template462, [
       (EN.Certificate.SharedKeys.v26665, maskMove577), (EN.Certificate.SharedKeys.v28974,
       maskMove1262)]⟩,
     ⟨(blockIndex 81), (blockIndex 194), mark81, mark194, template462, [
       (EN.Certificate.SharedKeys.v26687, maskMove577), (EN.Certificate.SharedKeys.v28990,
       maskMove1262)]⟩,
     ⟨(blockIndex 81), (blockIndex 195), mark81, mark195, template462, [
       (EN.Certificate.SharedKeys.v26688, maskMove577), (EN.Certificate.SharedKeys.v28995,
       maskMove1262)]⟩,
     ⟨(blockIndex 81), (blockIndex 196), mark81, mark196, template463, [
       (EN.Certificate.SharedKeys.v29114, maskMove613), (EN.Certificate.SharedKeys.v29390,
       maskMove1293)]⟩,
     ⟨(blockIndex 81), (blockIndex 197), mark81, mark197, template463, [
       (EN.Certificate.SharedKeys.v29125, maskMove613), (EN.Certificate.SharedKeys.v29401,
       maskMove1293)]⟩,
     ⟨(blockIndex 81), (blockIndex 198), mark81, mark198, template463, [
       (EN.Certificate.SharedKeys.v29129, maskMove613), (EN.Certificate.SharedKeys.v29405,
       maskMove1293)]⟩,
     ⟨(blockIndex 81), (blockIndex 199), mark81, mark199, template463, [
       (EN.Certificate.SharedKeys.v29134, maskMove613), (EN.Certificate.SharedKeys.v29410,
       maskMove1293)]⟩,
     ⟨(blockIndex 81), (blockIndex 200), mark81, mark200, template463, [
       (EN.Certificate.SharedKeys.v29099, maskMove613), (EN.Certificate.SharedKeys.v29375,
       maskMove1293)]⟩,
     ⟨(blockIndex 81), (blockIndex 201), mark81, mark201, template463, [
       (EN.Certificate.SharedKeys.v29090, maskMove613), (EN.Certificate.SharedKeys.v29366,
       maskMove1293)]⟩,
     ⟨(blockIndex 81), (blockIndex 202), mark81, mark202, template463, [
       (EN.Certificate.SharedKeys.v29107, maskMove613), (EN.Certificate.SharedKeys.v29383,
       maskMove1293)]⟩,
     ⟨(blockIndex 81), (blockIndex 203), mark81, mark203, template464, [
       (EN.Certificate.SharedKeys.v29180, maskMove615), (EN.Certificate.SharedKeys.v29468,
       maskMove1295)]⟩,
     ⟨(blockIndex 81), (blockIndex 204), mark81, mark204, template464, [
       (EN.Certificate.SharedKeys.v29191, maskMove615), (EN.Certificate.SharedKeys.v29479,
       maskMove1295)]⟩,
     ⟨(blockIndex 81), (blockIndex 205), mark81, mark205, template464, [
       (EN.Certificate.SharedKeys.v29195, maskMove615), (EN.Certificate.SharedKeys.v29483,
       maskMove1295)]⟩,
     ⟨(blockIndex 81), (blockIndex 206), mark81, mark206, template464, [
       (EN.Certificate.SharedKeys.v29146, maskMove615), (EN.Certificate.SharedKeys.v29423,
       maskMove1295)]⟩,
     ⟨(blockIndex 81), (blockIndex 207), mark81, mark207, template464, [
       (EN.Certificate.SharedKeys.v29200, maskMove615), (EN.Certificate.SharedKeys.v29488,
       maskMove1295)]⟩,
     ⟨(blockIndex 81), (blockIndex 208), mark81, mark208, template464, [
       (EN.Certificate.SharedKeys.v29165, maskMove615), (EN.Certificate.SharedKeys.v29453,
       maskMove1295)]⟩,
     ⟨(blockIndex 81), (blockIndex 209), mark81, mark209, template464, [
       (EN.Certificate.SharedKeys.v29156, maskMove615), (EN.Certificate.SharedKeys.v29444,
       maskMove1295)]⟩,
     ⟨(blockIndex 81), (blockIndex 210), mark81, mark210, template464, [
       (EN.Certificate.SharedKeys.v29173, maskMove615), (EN.Certificate.SharedKeys.v29461,
       maskMove1295)]⟩,
     ⟨(blockIndex 81), (blockIndex 211), mark81, mark211, template465, [
       (EN.Certificate.SharedKeys.v29246, maskMove624), (EN.Certificate.SharedKeys.v29546,
       maskMove1305)]⟩,
     ⟨(blockIndex 81), (blockIndex 212), mark81, mark212, template465, [
       (EN.Certificate.SharedKeys.v29257, maskMove624), (EN.Certificate.SharedKeys.v29557,
       maskMove1305)]⟩,
     ⟨(blockIndex 81), (blockIndex 213), mark81, mark213, template465, [
       (EN.Certificate.SharedKeys.v29261, maskMove624), (EN.Certificate.SharedKeys.v29561,
       maskMove1305)]⟩,
     ⟨(blockIndex 81), (blockIndex 214), mark81, mark214, template465, [
       (EN.Certificate.SharedKeys.v29266, maskMove624), (EN.Certificate.SharedKeys.v29566,
       maskMove1305)]⟩,
     ⟨(blockIndex 81), (blockIndex 215), mark81, mark215, template465, [
       (EN.Certificate.SharedKeys.v29212, maskMove624), (EN.Certificate.SharedKeys.v29501,
       maskMove1305)]⟩,
     ⟨(blockIndex 81), (blockIndex 216), mark81, mark216, template465, [
       (EN.Certificate.SharedKeys.v29231, maskMove624), (EN.Certificate.SharedKeys.v29531,
       maskMove1305)]⟩,
     ⟨(blockIndex 81), (blockIndex 217), mark81, mark217, template465, [
       (EN.Certificate.SharedKeys.v29222, maskMove624), (EN.Certificate.SharedKeys.v29522,
       maskMove1305)]⟩,
     ⟨(blockIndex 81), (blockIndex 218), mark81, mark218, template465, [
       (EN.Certificate.SharedKeys.v29239, maskMove624), (EN.Certificate.SharedKeys.v29539,
       maskMove1305)]⟩,
     ⟨(blockIndex 81), (blockIndex 219), mark81, mark219, template466, [
       (EN.Certificate.SharedKeys.v29324, maskMove626), (EN.Certificate.SharedKeys.v29637,
       maskMove1308)]⟩,
     ⟨(blockIndex 81), (blockIndex 220), mark81, mark220, template466, [
       (EN.Certificate.SharedKeys.v29335, maskMove626), (EN.Certificate.SharedKeys.v29648,
       maskMove1308)]⟩] (by checked_rfl)

end Representatives10176

namespace Representatives10208


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 221), mark81, mark221, template466, [
      (EN.Certificate.SharedKeys.v29339, maskMove626), (EN.Certificate.SharedKeys.v29652,
      maskMove1308)]⟩,
     ⟨(blockIndex 81), (blockIndex 222), mark81, mark222, template466, [
       (EN.Certificate.SharedKeys.v29279, maskMove626), (EN.Certificate.SharedKeys.v29580,
       maskMove1308)]⟩,
     ⟨(blockIndex 81), (blockIndex 223), mark81, mark223, template466, [
       (EN.Certificate.SharedKeys.v29344, maskMove626), (EN.Certificate.SharedKeys.v29657,
       maskMove1308)]⟩,
     ⟨(blockIndex 81), (blockIndex 224), mark81, mark224, template466, [
       (EN.Certificate.SharedKeys.v29290, maskMove626), (EN.Certificate.SharedKeys.v29592,
       maskMove1308)]⟩,
     ⟨(blockIndex 81), (blockIndex 225), mark81, mark225, template466, [
       (EN.Certificate.SharedKeys.v29309, maskMove626), (EN.Certificate.SharedKeys.v29622,
       maskMove1308)]⟩,
     ⟨(blockIndex 81), (blockIndex 226), mark81, mark226, template466, [
       (EN.Certificate.SharedKeys.v29300, maskMove626), (EN.Certificate.SharedKeys.v29613,
       maskMove1308)]⟩,
     ⟨(blockIndex 81), (blockIndex 227), mark81, mark227, template466, [
       (EN.Certificate.SharedKeys.v29317, maskMove626), (EN.Certificate.SharedKeys.v29630,
       maskMove1308)]⟩,
     ⟨(blockIndex 82), (blockIndex 82), mark82, mark82, template449, [
       (EN.Certificate.SharedKeys.v18912, maskMove272), (EN.Certificate.SharedKeys.v22642,
       maskMove926)]⟩,
     ⟨(blockIndex 82), (blockIndex 83), mark82, mark83, template449, [
       (EN.Certificate.SharedKeys.v18915, maskMove272), (EN.Certificate.SharedKeys.v22646,
       maskMove926)]⟩,
     ⟨(blockIndex 82), (blockIndex 84), mark82, mark84, template450, [
       (EN.Certificate.SharedKeys.v25672, maskMove281), (EN.Certificate.SharedKeys.v26177,
       maskMove935)]⟩,
     ⟨(blockIndex 82), (blockIndex 85), mark82, mark85, template450, [
       (EN.Certificate.SharedKeys.v25676, maskMove282), (EN.Certificate.SharedKeys.v26185,
       maskMove935)]⟩,
     ⟨(blockIndex 82), (blockIndex 86), mark82, mark86, template450, [
       (EN.Certificate.SharedKeys.v25683, maskMove281), (EN.Certificate.SharedKeys.v26192,
       maskMove935)]⟩,
     ⟨(blockIndex 82), (blockIndex 87), mark82, mark87, template450, [
       (EN.Certificate.SharedKeys.v25687, maskMove281), (EN.Certificate.SharedKeys.v26212,
       maskMove935)]⟩,
     ⟨(blockIndex 82), (blockIndex 88), mark82, mark88, template450, [
       (EN.Certificate.SharedKeys.v25689, maskMove281), (EN.Certificate.SharedKeys.v26203,
       maskMove935)]⟩,
     ⟨(blockIndex 82), (blockIndex 89), mark82, mark89, template450, [
       (EN.Certificate.SharedKeys.v25688, maskMove281), (EN.Certificate.SharedKeys.v26207,
       maskMove935)]⟩,
     ⟨(blockIndex 82), (blockIndex 90), mark82, mark90, template451, [
       (EN.Certificate.SharedKeys.v25700, maskMove285), (EN.Certificate.SharedKeys.v26243,
       maskMove937)]⟩,
     ⟨(blockIndex 82), (blockIndex 91), mark82, mark91, template451, [
       (EN.Certificate.SharedKeys.v25708, maskMove285), (EN.Certificate.SharedKeys.v26251,
       maskMove937)]⟩,
     ⟨(blockIndex 82), (blockIndex 92), mark82, mark92, template451, [
       (EN.Certificate.SharedKeys.v25714, maskMove285), (EN.Certificate.SharedKeys.v26258,
       maskMove937)]⟩,
     ⟨(blockIndex 82), (blockIndex 93), mark82, mark93, template451, [
       (EN.Certificate.SharedKeys.v25702, maskMove286), (EN.Certificate.SharedKeys.v26224,
       maskMove937)]⟩,
     ⟨(blockIndex 82), (blockIndex 94), mark82, mark94, template451, [
       (EN.Certificate.SharedKeys.v25718, maskMove285), (EN.Certificate.SharedKeys.v26278,
       maskMove937)]⟩,
     ⟨(blockIndex 82), (blockIndex 95), mark82, mark95, template451, [
       (EN.Certificate.SharedKeys.v25720, maskMove285), (EN.Certificate.SharedKeys.v26269,
       maskMove937)]⟩,
     ⟨(blockIndex 82), (blockIndex 96), mark82, mark96, template451, [
       (EN.Certificate.SharedKeys.v25719, maskMove285), (EN.Certificate.SharedKeys.v26273,
       maskMove937)]⟩,
     ⟨(blockIndex 82), (blockIndex 97), mark82, mark97, template452, [
       (EN.Certificate.SharedKeys.v25870, maskMove293), (EN.Certificate.SharedKeys.v26847,
       maskMove947)]⟩,
     ⟨(blockIndex 82), (blockIndex 98), mark82, mark98, template452, [
       (EN.Certificate.SharedKeys.v25879, maskMove293), (EN.Certificate.SharedKeys.v26866,
       maskMove947)]⟩,
     ⟨(blockIndex 82), (blockIndex 99), mark82, mark99, template452, [
       (EN.Certificate.SharedKeys.v25894, maskMove293), (EN.Certificate.SharedKeys.v26874,
       maskMove947)]⟩,
     ⟨(blockIndex 82), (blockIndex 100), mark82, mark100, template452, [
       (EN.Certificate.SharedKeys.v25906, maskMove293), (EN.Certificate.SharedKeys.v26900,
       maskMove947)]⟩,
     ⟨(blockIndex 82), (blockIndex 101), mark82, mark101, template452, [
       (EN.Certificate.SharedKeys.v25900, maskMove293), (EN.Certificate.SharedKeys.v26881,
       maskMove947)]⟩,
     ⟨(blockIndex 82), (blockIndex 102), mark82, mark102, template452, [
       (EN.Certificate.SharedKeys.v25908, maskMove293), (EN.Certificate.SharedKeys.v26896,
       maskMove947)]⟩,
     ⟨(blockIndex 82), (blockIndex 103), mark82, mark103, template452, [
       (EN.Certificate.SharedKeys.v25907, maskMove293), (EN.Certificate.SharedKeys.v26892,
       maskMove947)]⟩,
     ⟨(blockIndex 82), (blockIndex 104), mark82, mark104, template453, [
       (EN.Certificate.SharedKeys.v25926, maskMove295), (EN.Certificate.SharedKeys.v26925,
       maskMove949)]⟩,
     ⟨(blockIndex 82), (blockIndex 105), mark82, mark105, template453, [
       (EN.Certificate.SharedKeys.v25935, maskMove295), (EN.Certificate.SharedKeys.v26944,
       maskMove949)]⟩,
     ⟨(blockIndex 82), (blockIndex 106), mark82, mark106, template453, [
       (EN.Certificate.SharedKeys.v25942, maskMove295), (EN.Certificate.SharedKeys.v26952,
       maskMove949)]⟩] (by checked_rfl)

end Representatives10208

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives1024


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 12), mark7, mark12, template64, [
      (EN.Certificate.SharedKeys.v15946, maskMove80), (EN.Certificate.SharedKeys.v16198,
      maskMove758)]⟩,
     ⟨(blockIndex 7), (blockIndex 13), mark7, mark13, template66, [
       (EN.Certificate.SharedKeys.v03804, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 14), mark7, mark14, template67, [
       (EN.Certificate.SharedKeys.v15957, maskMove85), (EN.Certificate.SharedKeys.v16262,
       maskMove760)]⟩,
     ⟨(blockIndex 7), (blockIndex 15), mark7, mark15, template66, [
       (EN.Certificate.SharedKeys.v03815, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 16), mark7, mark16, template67, [
       (EN.Certificate.SharedKeys.v15959, maskMove85), (EN.Certificate.SharedKeys.v16271,
       maskMove760)]⟩,
     ⟨(blockIndex 7), (blockIndex 17), mark7, mark17, template66, [
       (EN.Certificate.SharedKeys.v03821, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 18), mark7, mark18, template67, [
       (EN.Certificate.SharedKeys.v15960, maskMove85), (EN.Certificate.SharedKeys.v16272,
       maskMove760)]⟩,
     ⟨(blockIndex 7), (blockIndex 19), mark7, mark19, template66, [
       (EN.Certificate.SharedKeys.v03827, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 20), mark7, mark20, template67, [
       (EN.Certificate.SharedKeys.v15961, maskMove85), (EN.Certificate.SharedKeys.v16274,
       maskMove760)]⟩,
     ⟨(blockIndex 7), (blockIndex 21), mark7, mark21, template67, [
       (EN.Certificate.SharedKeys.v15961, maskMove88), (EN.Certificate.SharedKeys.v16273,
       maskMove760)]⟩,
     ⟨(blockIndex 7), (blockIndex 22), mark7, mark22, template68, [
       (EN.Certificate.SharedKeys.v15977, maskMove90), (EN.Certificate.SharedKeys.v16307,
       maskMove761)]⟩,
     ⟨(blockIndex 7), (blockIndex 23), mark7, mark23, template68, [
       (EN.Certificate.SharedKeys.v15984, maskMove90), (EN.Certificate.SharedKeys.v16322,
       maskMove761)]⟩,
     ⟨(blockIndex 7), (blockIndex 24), mark7, mark24, template68, [
       (EN.Certificate.SharedKeys.v15985, maskMove90), (EN.Certificate.SharedKeys.v16323,
       maskMove761)]⟩,
     ⟨(blockIndex 7), (blockIndex 25), mark7, mark25, template68, [
       (EN.Certificate.SharedKeys.v15981, maskMove90), (EN.Certificate.SharedKeys.v16313,
       maskMove761)]⟩,
     ⟨(blockIndex 7), (blockIndex 26), mark7, mark26, template68, [
       (EN.Certificate.SharedKeys.v15987, maskMove90), (EN.Certificate.SharedKeys.v16325,
       maskMove761)]⟩,
     ⟨(blockIndex 7), (blockIndex 27), mark7, mark27, template68, [
       (EN.Certificate.SharedKeys.v15986, maskMove90), (EN.Certificate.SharedKeys.v16324,
       maskMove761)]⟩,
     ⟨(blockIndex 7), (blockIndex 28), mark7, mark28, template69, [
       (EN.Certificate.SharedKeys.v03803, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 29), mark7, mark29, template70, [
       (EN.Certificate.SharedKeys.v15965, maskMove103), (EN.Certificate.SharedKeys.v16335,
       maskMove767)]⟩,
     ⟨(blockIndex 7), (blockIndex 30), mark7, mark30, template69, [
       (EN.Certificate.SharedKeys.v03814, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 31), mark7, mark31, template70, [
       (EN.Certificate.SharedKeys.v15968, maskMove103), (EN.Certificate.SharedKeys.v16339,
       maskMove768)]⟩,
     ⟨(blockIndex 7), (blockIndex 32), mark7, mark32, template69, [
       (EN.Certificate.SharedKeys.v03820, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 33), mark7, mark33, template70, [
       (EN.Certificate.SharedKeys.v15969, maskMove103), (EN.Certificate.SharedKeys.v16340,
       maskMove768)]⟩,
     ⟨(blockIndex 7), (blockIndex 34), mark7, mark34, template69, [
       (EN.Certificate.SharedKeys.v03826, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 35), mark7, mark35, template70, [
       (EN.Certificate.SharedKeys.v15970, maskMove103), (EN.Certificate.SharedKeys.v16342,
       maskMove768)]⟩,
     ⟨(blockIndex 7), (blockIndex 36), mark7, mark36, template70, [
       (EN.Certificate.SharedKeys.v15971, maskMove103), (EN.Certificate.SharedKeys.v16341,
       maskMove768)]⟩,
     ⟨(blockIndex 7), (blockIndex 37), mark7, mark37, template71, [
       (EN.Certificate.SharedKeys.v15993, maskMove106), (EN.Certificate.SharedKeys.v16356,
       maskMove769)]⟩,
     ⟨(blockIndex 7), (blockIndex 38), mark7, mark38, template71, [
       (EN.Certificate.SharedKeys.v15996, maskMove106), (EN.Certificate.SharedKeys.v16365,
       maskMove769)]⟩,
     ⟨(blockIndex 7), (blockIndex 39), mark7, mark39, template71, [
       (EN.Certificate.SharedKeys.v15997, maskMove106), (EN.Certificate.SharedKeys.v16366,
       maskMove769)]⟩,
     ⟨(blockIndex 7), (blockIndex 40), mark7, mark40, template71, [
       (EN.Certificate.SharedKeys.v15993, maskMove109), (EN.Certificate.SharedKeys.v16350,
       maskMove769)]⟩,
     ⟨(blockIndex 7), (blockIndex 41), mark7, mark41, template71, [
       (EN.Certificate.SharedKeys.v15998, maskMove106), (EN.Certificate.SharedKeys.v16369,
       maskMove769)]⟩,
     ⟨(blockIndex 7), (blockIndex 42), mark7, mark42, template71, [
       (EN.Certificate.SharedKeys.v15998, maskMove109), (EN.Certificate.SharedKeys.v16367,
       maskMove769)]⟩,
     ⟨(blockIndex 7), (blockIndex 43), mark7, mark43, template72, [
       (EN.Certificate.SharedKeys.v16141, maskMove115), (EN.Certificate.SharedKeys.v16552,
       maskMove780)]⟩] (by checked_rfl)

end Representatives1024

namespace Representatives1056


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 44), mark7, mark44, template72, [
      (EN.Certificate.SharedKeys.v16144, maskMove115), (EN.Certificate.SharedKeys.v16563,
      maskMove780)]⟩,
     ⟨(blockIndex 7), (blockIndex 45), mark7, mark45, template72, [
       (EN.Certificate.SharedKeys.v16145, maskMove115), (EN.Certificate.SharedKeys.v16564,
       maskMove780)]⟩,
     ⟨(blockIndex 7), (blockIndex 46), mark7, mark46, template72, [
       (EN.Certificate.SharedKeys.v16146, maskMove115), (EN.Certificate.SharedKeys.v16568,
       maskMove780)]⟩,
     ⟨(blockIndex 7), (blockIndex 47), mark7, mark47, template72, [
       (EN.Certificate.SharedKeys.v16146, maskMove118), (EN.Certificate.SharedKeys.v16565,
       maskMove780)]⟩,
     ⟨(blockIndex 7), (blockIndex 48), mark7, mark48, template72, [
       (EN.Certificate.SharedKeys.v16147, maskMove115), (EN.Certificate.SharedKeys.v16566,
       maskMove780)]⟩,
     ⟨(blockIndex 7), (blockIndex 49), mark7, mark49, template73, [
       (EN.Certificate.SharedKeys.v16154, maskMove120), (EN.Certificate.SharedKeys.v16589,
       maskMove781)]⟩,
     ⟨(blockIndex 7), (blockIndex 50), mark7, mark50, template73, [
       (EN.Certificate.SharedKeys.v16158, maskMove120), (EN.Certificate.SharedKeys.v16600,
       maskMove781)]⟩,
     ⟨(blockIndex 7), (blockIndex 51), mark7, mark51, template73, [
       (EN.Certificate.SharedKeys.v16159, maskMove120), (EN.Certificate.SharedKeys.v16601,
       maskMove781)]⟩,
     ⟨(blockIndex 7), (blockIndex 52), mark7, mark52, template73, [
       (EN.Certificate.SharedKeys.v16154, maskMove123), (EN.Certificate.SharedKeys.v16582,
       maskMove781)]⟩,
     ⟨(blockIndex 7), (blockIndex 53), mark7, mark53, template73, [
       (EN.Certificate.SharedKeys.v16161, maskMove120), (EN.Certificate.SharedKeys.v16605,
       maskMove781)]⟩,
     ⟨(blockIndex 7), (blockIndex 54), mark7, mark54, template73, [
       (EN.Certificate.SharedKeys.v16160, maskMove120), (EN.Certificate.SharedKeys.v16602,
       maskMove781)]⟩,
     ⟨(blockIndex 7), (blockIndex 55), mark7, mark55, template73, [
       (EN.Certificate.SharedKeys.v16161, maskMove123), (EN.Certificate.SharedKeys.v16603,
       maskMove781)]⟩,
     ⟨(blockIndex 7), (blockIndex 56), mark7, mark56, template74, [
       (EN.Certificate.SharedKeys.v03802, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 57), mark7, mark57, template75, [
       (EN.Certificate.SharedKeys.v16177, maskMove154), (EN.Certificate.SharedKeys.v16774,
       maskMove820)]⟩,
     ⟨(blockIndex 7), (blockIndex 58), mark7, mark58, template74, [
       (EN.Certificate.SharedKeys.v03813, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 59), mark7, mark59, template75, [
       (EN.Certificate.SharedKeys.v16176, maskMove156), (EN.Certificate.SharedKeys.v16778,
       maskMove820)]⟩,
     ⟨(blockIndex 7), (blockIndex 60), mark7, mark60, template74, [
       (EN.Certificate.SharedKeys.v03819, maskMove4)]⟩,
     ⟨(blockIndex 7), (blockIndex 61), mark7, mark61, template75, [
       (EN.Certificate.SharedKeys.v16178, maskMove156), (EN.Certificate.SharedKeys.v16780,
       maskMove820)]⟩,
     ⟨(blockIndex 7), (blockIndex 62), mark7, mark62, template74, [
       (EN.Certificate.SharedKeys.v03825, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 63), mark7, mark63, template75, [
       (EN.Certificate.SharedKeys.v16180, maskMove156), (EN.Certificate.SharedKeys.v16783,
       maskMove820)]⟩,
     ⟨(blockIndex 7), (blockIndex 64), mark7, mark64, template75, [
       (EN.Certificate.SharedKeys.v16179, maskMove156), (EN.Certificate.SharedKeys.v16781,
       maskMove820)]⟩,
     ⟨(blockIndex 7), (blockIndex 65), mark7, mark65, template76, [
       (EN.Certificate.SharedKeys.v16187, maskMove158), (EN.Certificate.SharedKeys.v16798,
       maskMove822)]⟩,
     ⟨(blockIndex 7), (blockIndex 66), mark7, mark66, template76, [
       (EN.Certificate.SharedKeys.v16191, maskMove158), (EN.Certificate.SharedKeys.v16802,
       maskMove822)]⟩,
     ⟨(blockIndex 7), (blockIndex 67), mark7, mark67, template76, [
       (EN.Certificate.SharedKeys.v16193, maskMove158), (EN.Certificate.SharedKeys.v16804,
       maskMove822)]⟩,
     ⟨(blockIndex 7), (blockIndex 68), mark7, mark68, template76, [
       (EN.Certificate.SharedKeys.v16192, maskMove158), (EN.Certificate.SharedKeys.v16793,
       maskMove822)]⟩,
     ⟨(blockIndex 7), (blockIndex 69), mark7, mark69, template76, [
       (EN.Certificate.SharedKeys.v16194, maskMove158), (EN.Certificate.SharedKeys.v16807,
       maskMove822)]⟩,
     ⟨(blockIndex 7), (blockIndex 70), mark7, mark70, template76, [
       (EN.Certificate.SharedKeys.v16195, maskMove158), (EN.Certificate.SharedKeys.v16805,
       maskMove822)]⟩,
     ⟨(blockIndex 7), (blockIndex 71), mark7, mark71, template77, [
       (EN.Certificate.SharedKeys.v16261, maskMove171), (EN.Certificate.SharedKeys.v17057,
       maskMove829)]⟩,
     ⟨(blockIndex 7), (blockIndex 72), mark7, mark72, template77, [
       (EN.Certificate.SharedKeys.v16266, maskMove171), (EN.Certificate.SharedKeys.v17062,
       maskMove829)]⟩,
     ⟨(blockIndex 7), (blockIndex 73), mark7, mark73, template77, [
       (EN.Certificate.SharedKeys.v16267, maskMove171), (EN.Certificate.SharedKeys.v17064,
       maskMove829)]⟩,
     ⟨(blockIndex 7), (blockIndex 74), mark7, mark74, template77, [
       (EN.Certificate.SharedKeys.v16269, maskMove171), (EN.Certificate.SharedKeys.v17068,
       maskMove829)]⟩,
     ⟨(blockIndex 7), (blockIndex 75), mark7, mark75, template77, [
       (EN.Certificate.SharedKeys.v16268, maskMove171), (EN.Certificate.SharedKeys.v17065,
       maskMove829)]⟩] (by checked_rfl)

end Representatives1056

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives10240


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 82), (blockIndex 107), mark82, mark107, template453, [
      (EN.Certificate.SharedKeys.v25928, maskMove296), (EN.Certificate.SharedKeys.v26914,
      maskMove949)]⟩,
     ⟨(blockIndex 82), (blockIndex 108), mark82, mark108, template453, [
       (EN.Certificate.SharedKeys.v25950, maskMove295), (EN.Certificate.SharedKeys.v26978,
       maskMove949)]⟩,
     ⟨(blockIndex 82), (blockIndex 109), mark82, mark109, template453, [
       (EN.Certificate.SharedKeys.v25946, maskMove295), (EN.Certificate.SharedKeys.v26959,
       maskMove949)]⟩,
     ⟨(blockIndex 82), (blockIndex 110), mark82, mark110, template453, [
       (EN.Certificate.SharedKeys.v25952, maskMove295), (EN.Certificate.SharedKeys.v26974,
       maskMove949)]⟩,
     ⟨(blockIndex 82), (blockIndex 111), mark82, mark111, template453, [
       (EN.Certificate.SharedKeys.v25951, maskMove295), (EN.Certificate.SharedKeys.v26970,
       maskMove949)]⟩,
     ⟨(blockIndex 82), (blockIndex 138), mark82, mark138, template454, [
       (EN.Certificate.SharedKeys.v24244, maskMove411), (EN.Certificate.SharedKeys.v26467,
       maskMove1042)]⟩,
     ⟨(blockIndex 82), (blockIndex 139), mark82, mark139, template454, [
       (EN.Certificate.SharedKeys.v24251, maskMove411), (EN.Certificate.SharedKeys.v26475,
       maskMove1042)]⟩,
     ⟨(blockIndex 82), (blockIndex 140), mark82, mark140, template455, [
       (EN.Certificate.SharedKeys.v27524, maskMove423), (EN.Certificate.SharedKeys.v27829,
       maskMove1055)]⟩,
     ⟨(blockIndex 82), (blockIndex 141), mark82, mark141, template455, [
       (EN.Certificate.SharedKeys.v27531, maskMove423), (EN.Certificate.SharedKeys.v27837,
       maskMove1055)]⟩,
     ⟨(blockIndex 82), (blockIndex 142), mark82, mark142, template455, [
       (EN.Certificate.SharedKeys.v27537, maskMove423), (EN.Certificate.SharedKeys.v27844,
       maskMove1055)]⟩,
     ⟨(blockIndex 82), (blockIndex 143), mark82, mark143, template455, [
       (EN.Certificate.SharedKeys.v27551, maskMove423), (EN.Certificate.SharedKeys.v27864,
       maskMove1055)]⟩,
     ⟨(blockIndex 82), (blockIndex 144), mark82, mark144, template455, [
       (EN.Certificate.SharedKeys.v27542, maskMove423), (EN.Certificate.SharedKeys.v27855,
       maskMove1055)]⟩,
     ⟨(blockIndex 82), (blockIndex 145), mark82, mark145, template455, [
       (EN.Certificate.SharedKeys.v27546, maskMove423), (EN.Certificate.SharedKeys.v27859,
       maskMove1055)]⟩,
     ⟨(blockIndex 82), (blockIndex 146), mark82, mark146, template456, [
       (EN.Certificate.SharedKeys.v27579, maskMove425), (EN.Certificate.SharedKeys.v27895,
       maskMove1058)]⟩,
     ⟨(blockIndex 82), (blockIndex 147), mark82, mark147, template456, [
       (EN.Certificate.SharedKeys.v27586, maskMove425), (EN.Certificate.SharedKeys.v27903,
       maskMove1058)]⟩,
     ⟨(blockIndex 82), (blockIndex 148), mark82, mark148, template456, [
       (EN.Certificate.SharedKeys.v27592, maskMove425), (EN.Certificate.SharedKeys.v27910,
       maskMove1058)]⟩,
     ⟨(blockIndex 82), (blockIndex 149), mark82, mark149, template456, [
       (EN.Certificate.SharedKeys.v27562, maskMove425), (EN.Certificate.SharedKeys.v27876,
       maskMove1058)]⟩,
     ⟨(blockIndex 82), (blockIndex 150), mark82, mark150, template456, [
       (EN.Certificate.SharedKeys.v27606, maskMove425), (EN.Certificate.SharedKeys.v27930,
       maskMove1058)]⟩,
     ⟨(blockIndex 82), (blockIndex 151), mark82, mark151, template456, [
       (EN.Certificate.SharedKeys.v27597, maskMove425), (EN.Certificate.SharedKeys.v27921,
       maskMove1058)]⟩,
     ⟨(blockIndex 82), (blockIndex 152), mark82, mark152, template456, [
       (EN.Certificate.SharedKeys.v27601, maskMove425), (EN.Certificate.SharedKeys.v27925,
       maskMove1058)]⟩,
     ⟨(blockIndex 82), (blockIndex 153), mark82, mark153, template457, [
       (EN.Certificate.SharedKeys.v28328, maskMove433), (EN.Certificate.SharedKeys.v29020,
       maskMove1066)]⟩,
     ⟨(blockIndex 82), (blockIndex 154), mark82, mark154, template457, [
       (EN.Certificate.SharedKeys.v28336, maskMove433), (EN.Certificate.SharedKeys.v29027,
       maskMove1066)]⟩,
     ⟨(blockIndex 82), (blockIndex 155), mark82, mark155, template457, [
       (EN.Certificate.SharedKeys.v28343, maskMove433), (EN.Certificate.SharedKeys.v29032,
       maskMove1066)]⟩,
     ⟨(blockIndex 82), (blockIndex 156), mark82, mark156, template457, [
       (EN.Certificate.SharedKeys.v28363, maskMove433), (EN.Certificate.SharedKeys.v29036,
       maskMove1067)]⟩,
     ⟨(blockIndex 82), (blockIndex 157), mark82, mark157, template457, [
       (EN.Certificate.SharedKeys.v28349, maskMove433), (EN.Certificate.SharedKeys.v29011,
       maskMove1067)]⟩,
     ⟨(blockIndex 82), (blockIndex 158), mark82, mark158, template457, [
       (EN.Certificate.SharedKeys.v28354, maskMove433), (EN.Certificate.SharedKeys.v29027,
       maskMove1067)]⟩,
     ⟨(blockIndex 82), (blockIndex 159), mark82, mark159, template457, [
       (EN.Certificate.SharedKeys.v28358, maskMove433), (EN.Certificate.SharedKeys.v29032,
       maskMove1067)]⟩,
     ⟨(blockIndex 82), (blockIndex 160), mark82, mark160, template458, [
       (EN.Certificate.SharedKeys.v28394, maskMove436), (EN.Certificate.SharedKeys.v29063,
       maskMove1069)]⟩,
     ⟨(blockIndex 82), (blockIndex 161), mark82, mark161, template458, [
       (EN.Certificate.SharedKeys.v28402, maskMove436), (EN.Certificate.SharedKeys.v29070,
       maskMove1069)]⟩,
     ⟨(blockIndex 82), (blockIndex 162), mark82, mark162, template458, [
       (EN.Certificate.SharedKeys.v28409, maskMove436), (EN.Certificate.SharedKeys.v29075,
       maskMove1069)]⟩,
     ⟨(blockIndex 82), (blockIndex 163), mark82, mark163, template458, [
       (EN.Certificate.SharedKeys.v28375, maskMove436), (EN.Certificate.SharedKeys.v29044,
       maskMove1069)]⟩,
     ⟨(blockIndex 82), (blockIndex 164), mark82, mark164, template458, [
       (EN.Certificate.SharedKeys.v28429, maskMove436), (EN.Certificate.SharedKeys.v29079,
       maskMove1070)]⟩] (by checked_rfl)

end Representatives10240

namespace Representatives10272


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 82), (blockIndex 165), mark82, mark165, template458, [
      (EN.Certificate.SharedKeys.v28415, maskMove436), (EN.Certificate.SharedKeys.v29054,
      maskMove1070)]⟩,
     ⟨(blockIndex 82), (blockIndex 166), mark82, mark166, template458, [
       (EN.Certificate.SharedKeys.v28420, maskMove436), (EN.Certificate.SharedKeys.v29070,
       maskMove1070)]⟩,
     ⟨(blockIndex 82), (blockIndex 167), mark82, mark167, template458, [
       (EN.Certificate.SharedKeys.v28424, maskMove436), (EN.Certificate.SharedKeys.v29075,
       maskMove1070)]⟩,
     ⟨(blockIndex 82), (blockIndex 168), mark82, mark168, template459, [
       (EN.Certificate.SharedKeys.v25983, maskMove559), (EN.Certificate.SharedKeys.v28142,
       maskMove1244)]⟩,
     ⟨(blockIndex 82), (blockIndex 169), mark82, mark169, template459, [
       (EN.Certificate.SharedKeys.v25993, maskMove559), (EN.Certificate.SharedKeys.v28159,
       maskMove1244)]⟩,
     ⟨(blockIndex 82), (blockIndex 170), mark82, mark170, template459, [
       (EN.Certificate.SharedKeys.v25994, maskMove559), (EN.Certificate.SharedKeys.v28166,
       maskMove1244)]⟩,
     ⟨(blockIndex 82), (blockIndex 171), mark82, mark171, template459, [
       (EN.Certificate.SharedKeys.v25992, maskMove559), (EN.Certificate.SharedKeys.v28185,
       maskMove1244)]⟩,
     ⟨(blockIndex 82), (blockIndex 172), mark82, mark172, template459, [
       (EN.Certificate.SharedKeys.v25996, maskMove559), (EN.Certificate.SharedKeys.v28177,
       maskMove1244)]⟩,
     ⟨(blockIndex 82), (blockIndex 173), mark82, mark173, template459, [
       (EN.Certificate.SharedKeys.v25998, maskMove559), (EN.Certificate.SharedKeys.v28181,
       maskMove1244)]⟩,
     ⟨(blockIndex 82), (blockIndex 174), mark82, mark174, template460, [
       (EN.Certificate.SharedKeys.v26543, maskMove561), (EN.Certificate.SharedKeys.v28208,
       maskMove1246)]⟩,
     ⟨(blockIndex 82), (blockIndex 175), mark82, mark175, template460, [
       (EN.Certificate.SharedKeys.v26555, maskMove561), (EN.Certificate.SharedKeys.v28225,
       maskMove1246)]⟩,
     ⟨(blockIndex 82), (blockIndex 176), mark82, mark176, template460, [
       (EN.Certificate.SharedKeys.v26557, maskMove561), (EN.Certificate.SharedKeys.v28232,
       maskMove1246)]⟩,
     ⟨(blockIndex 82), (blockIndex 177), mark82, mark177, template460, [
       (EN.Certificate.SharedKeys.v26554, maskMove561), (EN.Certificate.SharedKeys.v28198,
       maskMove1246)]⟩,
     ⟨(blockIndex 82), (blockIndex 178), mark82, mark178, template460, [
       (EN.Certificate.SharedKeys.v26553, maskMove561), (EN.Certificate.SharedKeys.v28251,
       maskMove1246)]⟩,
     ⟨(blockIndex 82), (blockIndex 179), mark82, mark179, template460, [
       (EN.Certificate.SharedKeys.v26558, maskMove561), (EN.Certificate.SharedKeys.v28243,
       maskMove1246)]⟩,
     ⟨(blockIndex 82), (blockIndex 180), mark82, mark180, template460, [
       (EN.Certificate.SharedKeys.v26559, maskMove561), (EN.Certificate.SharedKeys.v28247,
       maskMove1246)]⟩,
     ⟨(blockIndex 82), (blockIndex 181), mark82, mark181, template461, [
       (EN.Certificate.SharedKeys.v26108, maskMove574), (EN.Certificate.SharedKeys.v28927,
       maskMove1258)]⟩,
     ⟨(blockIndex 82), (blockIndex 182), mark82, mark182, template461, [
       (EN.Certificate.SharedKeys.v26127, maskMove574), (EN.Certificate.SharedKeys.v28943,
       maskMove1258)]⟩,
     ⟨(blockIndex 82), (blockIndex 183), mark82, mark183, template461, [
       (EN.Certificate.SharedKeys.v26128, maskMove574), (EN.Certificate.SharedKeys.v28948,
       maskMove1258)]⟩,
     ⟨(blockIndex 82), (blockIndex 184), mark82, mark184, template461, [
       (EN.Certificate.SharedKeys.v26126, maskMove574), (EN.Certificate.SharedKeys.v28952,
       maskMove1258)]⟩,
     ⟨(blockIndex 82), (blockIndex 185), mark82, mark185, template461, [
       (EN.Certificate.SharedKeys.v26117, maskMove574), (EN.Certificate.SharedKeys.v28927,
       maskMove1259)]⟩,
     ⟨(blockIndex 82), (blockIndex 186), mark82, mark186, template461, [
       (EN.Certificate.SharedKeys.v26130, maskMove574), (EN.Certificate.SharedKeys.v28943,
       maskMove1259)]⟩,
     ⟨(blockIndex 82), (blockIndex 187), mark82, mark187, template461, [
       (EN.Certificate.SharedKeys.v26132, maskMove574), (EN.Certificate.SharedKeys.v28948,
       maskMove1259)]⟩,
     ⟨(blockIndex 82), (blockIndex 188), mark82, mark188, template462, [
       (EN.Certificate.SharedKeys.v26654, maskMove577), (EN.Certificate.SharedKeys.v28973,
       maskMove1261)]⟩,
     ⟨(blockIndex 82), (blockIndex 189), mark82, mark189, template462, [
       (EN.Certificate.SharedKeys.v26676, maskMove577), (EN.Certificate.SharedKeys.v28989,
       maskMove1261)]⟩,
     ⟨(blockIndex 82), (blockIndex 190), mark82, mark190, template462, [
       (EN.Certificate.SharedKeys.v26678, maskMove577), (EN.Certificate.SharedKeys.v28994,
       maskMove1261)]⟩,
     ⟨(blockIndex 82), (blockIndex 191), mark82, mark191, template462, [
       (EN.Certificate.SharedKeys.v26675, maskMove577), (EN.Certificate.SharedKeys.v28962,
       maskMove1261)]⟩,
     ⟨(blockIndex 82), (blockIndex 192), mark82, mark192, template462, [
       (EN.Certificate.SharedKeys.v26674, maskMove577), (EN.Certificate.SharedKeys.v28998,
       maskMove1261)]⟩,
     ⟨(blockIndex 82), (blockIndex 193), mark82, mark193, template462, [
       (EN.Certificate.SharedKeys.v26664, maskMove577), (EN.Certificate.SharedKeys.v28973,
       maskMove1262)]⟩,
     ⟨(blockIndex 82), (blockIndex 194), mark82, mark194, template462, [
       (EN.Certificate.SharedKeys.v26679, maskMove577), (EN.Certificate.SharedKeys.v28989,
       maskMove1262)]⟩,
     ⟨(blockIndex 82), (blockIndex 195), mark82, mark195, template462, [
       (EN.Certificate.SharedKeys.v26680, maskMove577), (EN.Certificate.SharedKeys.v28994,
       maskMove1262)]⟩,
     ⟨(blockIndex 82), (blockIndex 196), mark82, mark196, template463, [
       (EN.Certificate.SharedKeys.v29113, maskMove613), (EN.Certificate.SharedKeys.v29389,
       maskMove1293)]⟩] (by checked_rfl)

end Representatives10272

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives10304


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 82), (blockIndex 197), mark82, mark197, template463, [
      (EN.Certificate.SharedKeys.v29124, maskMove613), (EN.Certificate.SharedKeys.v29400,
      maskMove1293)]⟩,
     ⟨(blockIndex 82), (blockIndex 198), mark82, mark198, template463, [
       (EN.Certificate.SharedKeys.v29128, maskMove613), (EN.Certificate.SharedKeys.v29404,
       maskMove1293)]⟩,
     ⟨(blockIndex 82), (blockIndex 199), mark82, mark199, template463, [
       (EN.Certificate.SharedKeys.v29132, maskMove613), (EN.Certificate.SharedKeys.v29408,
       maskMove1293)]⟩,
     ⟨(blockIndex 82), (blockIndex 200), mark82, mark200, template463, [
       (EN.Certificate.SharedKeys.v29098, maskMove613), (EN.Certificate.SharedKeys.v29374,
       maskMove1293)]⟩,
     ⟨(blockIndex 82), (blockIndex 201), mark82, mark201, template463, [
       (EN.Certificate.SharedKeys.v29089, maskMove613), (EN.Certificate.SharedKeys.v29365,
       maskMove1293)]⟩,
     ⟨(blockIndex 82), (blockIndex 202), mark82, mark202, template463, [
       (EN.Certificate.SharedKeys.v29106, maskMove613), (EN.Certificate.SharedKeys.v29382,
       maskMove1293)]⟩,
     ⟨(blockIndex 82), (blockIndex 203), mark82, mark203, template464, [
       (EN.Certificate.SharedKeys.v29179, maskMove615), (EN.Certificate.SharedKeys.v29467,
       maskMove1295)]⟩,
     ⟨(blockIndex 82), (blockIndex 204), mark82, mark204, template464, [
       (EN.Certificate.SharedKeys.v29190, maskMove615), (EN.Certificate.SharedKeys.v29478,
       maskMove1295)]⟩,
     ⟨(blockIndex 82), (blockIndex 205), mark82, mark205, template464, [
       (EN.Certificate.SharedKeys.v29194, maskMove615), (EN.Certificate.SharedKeys.v29482,
       maskMove1295)]⟩,
     ⟨(blockIndex 82), (blockIndex 206), mark82, mark206, template464, [
       (EN.Certificate.SharedKeys.v29145, maskMove615), (EN.Certificate.SharedKeys.v29422,
       maskMove1295)]⟩,
     ⟨(blockIndex 82), (blockIndex 207), mark82, mark207, template464, [
       (EN.Certificate.SharedKeys.v29198, maskMove615), (EN.Certificate.SharedKeys.v29486,
       maskMove1295)]⟩,
     ⟨(blockIndex 82), (blockIndex 208), mark82, mark208, template464, [
       (EN.Certificate.SharedKeys.v29164, maskMove615), (EN.Certificate.SharedKeys.v29452,
       maskMove1295)]⟩,
     ⟨(blockIndex 82), (blockIndex 209), mark82, mark209, template464, [
       (EN.Certificate.SharedKeys.v29155, maskMove615), (EN.Certificate.SharedKeys.v29443,
       maskMove1295)]⟩,
     ⟨(blockIndex 82), (blockIndex 210), mark82, mark210, template464, [
       (EN.Certificate.SharedKeys.v29172, maskMove615), (EN.Certificate.SharedKeys.v29460,
       maskMove1295)]⟩,
     ⟨(blockIndex 82), (blockIndex 211), mark82, mark211, template465, [
       (EN.Certificate.SharedKeys.v29245, maskMove624), (EN.Certificate.SharedKeys.v29545,
       maskMove1305)]⟩,
     ⟨(blockIndex 82), (blockIndex 212), mark82, mark212, template465, [
       (EN.Certificate.SharedKeys.v29256, maskMove624), (EN.Certificate.SharedKeys.v29556,
       maskMove1305)]⟩,
     ⟨(blockIndex 82), (blockIndex 213), mark82, mark213, template465, [
       (EN.Certificate.SharedKeys.v29260, maskMove624), (EN.Certificate.SharedKeys.v29560,
       maskMove1305)]⟩,
     ⟨(blockIndex 82), (blockIndex 214), mark82, mark214, template465, [
       (EN.Certificate.SharedKeys.v29264, maskMove624), (EN.Certificate.SharedKeys.v29564,
       maskMove1305)]⟩,
     ⟨(blockIndex 82), (blockIndex 215), mark82, mark215, template465, [
       (EN.Certificate.SharedKeys.v29211, maskMove624), (EN.Certificate.SharedKeys.v29500,
       maskMove1305)]⟩,
     ⟨(blockIndex 82), (blockIndex 216), mark82, mark216, template465, [
       (EN.Certificate.SharedKeys.v29230, maskMove624), (EN.Certificate.SharedKeys.v29530,
       maskMove1305)]⟩,
     ⟨(blockIndex 82), (blockIndex 217), mark82, mark217, template465, [
       (EN.Certificate.SharedKeys.v29221, maskMove624), (EN.Certificate.SharedKeys.v29521,
       maskMove1305)]⟩,
     ⟨(blockIndex 82), (blockIndex 218), mark82, mark218, template465, [
       (EN.Certificate.SharedKeys.v29238, maskMove624), (EN.Certificate.SharedKeys.v29538,
       maskMove1305)]⟩,
     ⟨(blockIndex 82), (blockIndex 219), mark82, mark219, template466, [
       (EN.Certificate.SharedKeys.v29323, maskMove626), (EN.Certificate.SharedKeys.v29636,
       maskMove1308)]⟩,
     ⟨(blockIndex 82), (blockIndex 220), mark82, mark220, template466, [
       (EN.Certificate.SharedKeys.v29334, maskMove626), (EN.Certificate.SharedKeys.v29647,
       maskMove1308)]⟩,
     ⟨(blockIndex 82), (blockIndex 221), mark82, mark221, template466, [
       (EN.Certificate.SharedKeys.v29338, maskMove626), (EN.Certificate.SharedKeys.v29651,
       maskMove1308)]⟩,
     ⟨(blockIndex 82), (blockIndex 222), mark82, mark222, template466, [
       (EN.Certificate.SharedKeys.v29278, maskMove626), (EN.Certificate.SharedKeys.v29579,
       maskMove1308)]⟩,
     ⟨(blockIndex 82), (blockIndex 223), mark82, mark223, template466, [
       (EN.Certificate.SharedKeys.v29342, maskMove626), (EN.Certificate.SharedKeys.v29655,
       maskMove1308)]⟩,
     ⟨(blockIndex 82), (blockIndex 224), mark82, mark224, template466, [
       (EN.Certificate.SharedKeys.v29289, maskMove626), (EN.Certificate.SharedKeys.v29591,
       maskMove1308)]⟩,
     ⟨(blockIndex 82), (blockIndex 225), mark82, mark225, template466, [
       (EN.Certificate.SharedKeys.v29308, maskMove626), (EN.Certificate.SharedKeys.v29621,
       maskMove1308)]⟩,
     ⟨(blockIndex 82), (blockIndex 226), mark82, mark226, template466, [
       (EN.Certificate.SharedKeys.v29299, maskMove626), (EN.Certificate.SharedKeys.v29612,
       maskMove1308)]⟩,
     ⟨(blockIndex 82), (blockIndex 227), mark82, mark227, template466, [
       (EN.Certificate.SharedKeys.v29316, maskMove626), (EN.Certificate.SharedKeys.v29629,
       maskMove1308)]⟩,
     ⟨(blockIndex 83), (blockIndex 83), mark83, mark83, template449, [
       (EN.Certificate.SharedKeys.v18919, maskMove272), (EN.Certificate.SharedKeys.v22653,
       maskMove926)]⟩] (by checked_rfl)

end Representatives10304

namespace Representatives10336


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 84), mark83, mark84, template450, [
      (EN.Certificate.SharedKeys.v25676, maskMove281), (EN.Certificate.SharedKeys.v26178,
      maskMove935)]⟩,
     ⟨(blockIndex 83), (blockIndex 85), mark83, mark85, template450, [
       (EN.Certificate.SharedKeys.v25672, maskMove282), (EN.Certificate.SharedKeys.v26186,
       maskMove935)]⟩,
     ⟨(blockIndex 83), (blockIndex 86), mark83, mark86, template450, [
       (EN.Certificate.SharedKeys.v25683, maskMove282), (EN.Certificate.SharedKeys.v26193,
       maskMove935)]⟩,
     ⟨(blockIndex 83), (blockIndex 87), mark83, mark87, template450, [
       (EN.Certificate.SharedKeys.v25688, maskMove282), (EN.Certificate.SharedKeys.v26214,
       maskMove935)]⟩,
     ⟨(blockIndex 83), (blockIndex 88), mark83, mark88, template450, [
       (EN.Certificate.SharedKeys.v25689, maskMove282), (EN.Certificate.SharedKeys.v26204,
       maskMove935)]⟩,
     ⟨(blockIndex 83), (blockIndex 89), mark83, mark89, template450, [
       (EN.Certificate.SharedKeys.v25687, maskMove282), (EN.Certificate.SharedKeys.v26208,
       maskMove935)]⟩,
     ⟨(blockIndex 83), (blockIndex 90), mark83, mark90, template451, [
       (EN.Certificate.SharedKeys.v25704, maskMove285), (EN.Certificate.SharedKeys.v26244,
       maskMove937)]⟩,
     ⟨(blockIndex 83), (blockIndex 91), mark83, mark91, template451, [
       (EN.Certificate.SharedKeys.v25712, maskMove285), (EN.Certificate.SharedKeys.v26252,
       maskMove937)]⟩,
     ⟨(blockIndex 83), (blockIndex 92), mark83, mark92, template451, [
       (EN.Certificate.SharedKeys.v25716, maskMove285), (EN.Certificate.SharedKeys.v26259,
       maskMove937)]⟩,
     ⟨(blockIndex 83), (blockIndex 93), mark83, mark93, template451, [
       (EN.Certificate.SharedKeys.v25704, maskMove286), (EN.Certificate.SharedKeys.v26225,
       maskMove937)]⟩,
     ⟨(blockIndex 83), (blockIndex 94), mark83, mark94, template451, [
       (EN.Certificate.SharedKeys.v25724, maskMove285), (EN.Certificate.SharedKeys.v26280,
       maskMove937)]⟩,
     ⟨(blockIndex 83), (blockIndex 95), mark83, mark95, template451, [
       (EN.Certificate.SharedKeys.v25724, maskMove286), (EN.Certificate.SharedKeys.v26270,
       maskMove937)]⟩,
     ⟨(blockIndex 83), (blockIndex 96), mark83, mark96, template451, [
       (EN.Certificate.SharedKeys.v25721, maskMove286), (EN.Certificate.SharedKeys.v26274,
       maskMove937)]⟩,
     ⟨(blockIndex 83), (blockIndex 97), mark83, mark97, template452, [
       (EN.Certificate.SharedKeys.v25874, maskMove293), (EN.Certificate.SharedKeys.v26849,
       maskMove947)]⟩,
     ⟨(blockIndex 83), (blockIndex 98), mark83, mark98, template452, [
       (EN.Certificate.SharedKeys.v25883, maskMove293), (EN.Certificate.SharedKeys.v26868,
       maskMove947)]⟩,
     ⟨(blockIndex 83), (blockIndex 99), mark83, mark99, template452, [
       (EN.Certificate.SharedKeys.v25898, maskMove293), (EN.Certificate.SharedKeys.v26876,
       maskMove947)]⟩,
     ⟨(blockIndex 83), (blockIndex 100), mark83, mark100, template452, [
       (EN.Certificate.SharedKeys.v25913, maskMove293), (EN.Certificate.SharedKeys.v26903,
       maskMove947)]⟩,
     ⟨(blockIndex 83), (blockIndex 101), mark83, mark101, template452, [
       (EN.Certificate.SharedKeys.v25904, maskMove293), (EN.Certificate.SharedKeys.v26883,
       maskMove947)]⟩,
     ⟨(blockIndex 83), (blockIndex 102), mark83, mark102, template452, [
       (EN.Certificate.SharedKeys.v25918, maskMove293), (EN.Certificate.SharedKeys.v26898,
       maskMove947)]⟩,
     ⟨(blockIndex 83), (blockIndex 103), mark83, mark103, template452, [
       (EN.Certificate.SharedKeys.v25916, maskMove293), (EN.Certificate.SharedKeys.v26894,
       maskMove947)]⟩,
     ⟨(blockIndex 83), (blockIndex 104), mark83, mark104, template453, [
       (EN.Certificate.SharedKeys.v25930, maskMove295), (EN.Certificate.SharedKeys.v26927,
       maskMove949)]⟩,
     ⟨(blockIndex 83), (blockIndex 105), mark83, mark105, template453, [
       (EN.Certificate.SharedKeys.v25939, maskMove295), (EN.Certificate.SharedKeys.v26946,
       maskMove949)]⟩,
     ⟨(blockIndex 83), (blockIndex 106), mark83, mark106, template453, [
       (EN.Certificate.SharedKeys.v25944, maskMove295), (EN.Certificate.SharedKeys.v26954,
       maskMove949)]⟩,
     ⟨(blockIndex 83), (blockIndex 107), mark83, mark107, template453, [
       (EN.Certificate.SharedKeys.v25930, maskMove296), (EN.Certificate.SharedKeys.v26916,
       maskMove949)]⟩,
     ⟨(blockIndex 83), (blockIndex 108), mark83, mark108, template453, [
       (EN.Certificate.SharedKeys.v25956, maskMove295), (EN.Certificate.SharedKeys.v26981,
       maskMove949)]⟩,
     ⟨(blockIndex 83), (blockIndex 109), mark83, mark109, template453, [
       (EN.Certificate.SharedKeys.v25948, maskMove295), (EN.Certificate.SharedKeys.v26961,
       maskMove949)]⟩,
     ⟨(blockIndex 83), (blockIndex 110), mark83, mark110, template453, [
       (EN.Certificate.SharedKeys.v25956, maskMove296), (EN.Certificate.SharedKeys.v26976,
       maskMove949)]⟩,
     ⟨(blockIndex 83), (blockIndex 111), mark83, mark111, template453, [
       (EN.Certificate.SharedKeys.v25953, maskMove296), (EN.Certificate.SharedKeys.v26972,
       maskMove949)]⟩,
     ⟨(blockIndex 83), (blockIndex 139), mark83, mark139, template454, [
       (EN.Certificate.SharedKeys.v24267, maskMove411), (EN.Certificate.SharedKeys.v26496,
       maskMove1042)]⟩,
     ⟨(blockIndex 83), (blockIndex 140), mark83, mark140, template455, [
       (EN.Certificate.SharedKeys.v27525, maskMove423), (EN.Certificate.SharedKeys.v27830,
       maskMove1055)]⟩,
     ⟨(blockIndex 83), (blockIndex 141), mark83, mark141, template455, [
       (EN.Certificate.SharedKeys.v27532, maskMove423), (EN.Certificate.SharedKeys.v27838,
       maskMove1055)]⟩,
     ⟨(blockIndex 83), (blockIndex 142), mark83, mark142, template455, [
       (EN.Certificate.SharedKeys.v27538, maskMove423), (EN.Certificate.SharedKeys.v27845,
       maskMove1055)]⟩] (by checked_rfl)

end Representatives10336

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives10368


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 143), mark83, mark143, template455, [
      (EN.Certificate.SharedKeys.v27553, maskMove423), (EN.Certificate.SharedKeys.v27866,
      maskMove1055)]⟩,
     ⟨(blockIndex 83), (blockIndex 144), mark83, mark144, template455, [
       (EN.Certificate.SharedKeys.v27543, maskMove423), (EN.Certificate.SharedKeys.v27856,
       maskMove1055)]⟩,
     ⟨(blockIndex 83), (blockIndex 145), mark83, mark145, template455, [
       (EN.Certificate.SharedKeys.v27547, maskMove423), (EN.Certificate.SharedKeys.v27860,
       maskMove1055)]⟩,
     ⟨(blockIndex 83), (blockIndex 146), mark83, mark146, template456, [
       (EN.Certificate.SharedKeys.v27580, maskMove425), (EN.Certificate.SharedKeys.v27896,
       maskMove1058)]⟩,
     ⟨(blockIndex 83), (blockIndex 147), mark83, mark147, template456, [
       (EN.Certificate.SharedKeys.v27587, maskMove425), (EN.Certificate.SharedKeys.v27904,
       maskMove1058)]⟩,
     ⟨(blockIndex 83), (blockIndex 148), mark83, mark148, template456, [
       (EN.Certificate.SharedKeys.v27593, maskMove425), (EN.Certificate.SharedKeys.v27911,
       maskMove1058)]⟩,
     ⟨(blockIndex 83), (blockIndex 149), mark83, mark149, template456, [
       (EN.Certificate.SharedKeys.v27563, maskMove425), (EN.Certificate.SharedKeys.v27877,
       maskMove1058)]⟩,
     ⟨(blockIndex 83), (blockIndex 150), mark83, mark150, template456, [
       (EN.Certificate.SharedKeys.v27608, maskMove425), (EN.Certificate.SharedKeys.v27932,
       maskMove1058)]⟩,
     ⟨(blockIndex 83), (blockIndex 151), mark83, mark151, template456, [
       (EN.Certificate.SharedKeys.v27598, maskMove425), (EN.Certificate.SharedKeys.v27922,
       maskMove1058)]⟩,
     ⟨(blockIndex 83), (blockIndex 152), mark83, mark152, template456, [
       (EN.Certificate.SharedKeys.v27602, maskMove425), (EN.Certificate.SharedKeys.v27926,
       maskMove1058)]⟩,
     ⟨(blockIndex 83), (blockIndex 153), mark83, mark153, template457, [
       (EN.Certificate.SharedKeys.v28329, maskMove433), (EN.Certificate.SharedKeys.v29021,
       maskMove1066)]⟩,
     ⟨(blockIndex 83), (blockIndex 154), mark83, mark154, template457, [
       (EN.Certificate.SharedKeys.v28337, maskMove433), (EN.Certificate.SharedKeys.v29028,
       maskMove1066)]⟩,
     ⟨(blockIndex 83), (blockIndex 155), mark83, mark155, template457, [
       (EN.Certificate.SharedKeys.v28344, maskMove433), (EN.Certificate.SharedKeys.v29033,
       maskMove1066)]⟩,
     ⟨(blockIndex 83), (blockIndex 156), mark83, mark156, template457, [
       (EN.Certificate.SharedKeys.v28365, maskMove433), (EN.Certificate.SharedKeys.v29038,
       maskMove1066)]⟩,
     ⟨(blockIndex 83), (blockIndex 157), mark83, mark157, template457, [
       (EN.Certificate.SharedKeys.v28350, maskMove433), (EN.Certificate.SharedKeys.v29013,
       maskMove1067)]⟩,
     ⟨(blockIndex 83), (blockIndex 158), mark83, mark158, template457, [
       (EN.Certificate.SharedKeys.v28355, maskMove433), (EN.Certificate.SharedKeys.v29029,
       maskMove1067)]⟩,
     ⟨(blockIndex 83), (blockIndex 159), mark83, mark159, template457, [
       (EN.Certificate.SharedKeys.v28359, maskMove433), (EN.Certificate.SharedKeys.v29034,
       maskMove1067)]⟩,
     ⟨(blockIndex 83), (blockIndex 160), mark83, mark160, template458, [
       (EN.Certificate.SharedKeys.v28395, maskMove436), (EN.Certificate.SharedKeys.v29064,
       maskMove1069)]⟩,
     ⟨(blockIndex 83), (blockIndex 161), mark83, mark161, template458, [
       (EN.Certificate.SharedKeys.v28403, maskMove436), (EN.Certificate.SharedKeys.v29071,
       maskMove1069)]⟩,
     ⟨(blockIndex 83), (blockIndex 162), mark83, mark162, template458, [
       (EN.Certificate.SharedKeys.v28410, maskMove436), (EN.Certificate.SharedKeys.v29076,
       maskMove1069)]⟩,
     ⟨(blockIndex 83), (blockIndex 163), mark83, mark163, template458, [
       (EN.Certificate.SharedKeys.v28376, maskMove436), (EN.Certificate.SharedKeys.v29045,
       maskMove1069)]⟩,
     ⟨(blockIndex 83), (blockIndex 164), mark83, mark164, template458, [
       (EN.Certificate.SharedKeys.v28431, maskMove436), (EN.Certificate.SharedKeys.v29081,
       maskMove1069)]⟩,
     ⟨(blockIndex 83), (blockIndex 165), mark83, mark165, template458, [
       (EN.Certificate.SharedKeys.v28416, maskMove436), (EN.Certificate.SharedKeys.v29056,
       maskMove1070)]⟩,
     ⟨(blockIndex 83), (blockIndex 166), mark83, mark166, template458, [
       (EN.Certificate.SharedKeys.v28421, maskMove436), (EN.Certificate.SharedKeys.v29072,
       maskMove1070)]⟩,
     ⟨(blockIndex 83), (blockIndex 167), mark83, mark167, template458, [
       (EN.Certificate.SharedKeys.v28425, maskMove436), (EN.Certificate.SharedKeys.v29077,
       maskMove1070)]⟩,
     ⟨(blockIndex 83), (blockIndex 168), mark83, mark168, template459, [
       (EN.Certificate.SharedKeys.v25989, maskMove559), (EN.Certificate.SharedKeys.v28144,
       maskMove1244)]⟩,
     ⟨(blockIndex 83), (blockIndex 169), mark83, mark169, template459, [
       (EN.Certificate.SharedKeys.v26010, maskMove559), (EN.Certificate.SharedKeys.v28161,
       maskMove1244)]⟩,
     ⟨(blockIndex 83), (blockIndex 170), mark83, mark170, template459, [
       (EN.Certificate.SharedKeys.v26015, maskMove559), (EN.Certificate.SharedKeys.v28168,
       maskMove1244)]⟩,
     ⟨(blockIndex 83), (blockIndex 171), mark83, mark171, template459, [
       (EN.Certificate.SharedKeys.v26004, maskMove559), (EN.Certificate.SharedKeys.v28188,
       maskMove1244)]⟩,
     ⟨(blockIndex 83), (blockIndex 172), mark83, mark172, template459, [
       (EN.Certificate.SharedKeys.v26022, maskMove559), (EN.Certificate.SharedKeys.v28179,
       maskMove1244)]⟩,
     ⟨(blockIndex 83), (blockIndex 173), mark83, mark173, template459, [
       (EN.Certificate.SharedKeys.v26025, maskMove559), (EN.Certificate.SharedKeys.v28183,
       maskMove1244)]⟩,
     ⟨(blockIndex 83), (blockIndex 174), mark83, mark174, template460, [
       (EN.Certificate.SharedKeys.v26551, maskMove561), (EN.Certificate.SharedKeys.v28210,
       maskMove1246)]⟩] (by checked_rfl)

end Representatives10368

namespace Representatives10400


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 175), mark83, mark175, template460, [
      (EN.Certificate.SharedKeys.v26581, maskMove561), (EN.Certificate.SharedKeys.v28227,
      maskMove1246)]⟩,
     ⟨(blockIndex 83), (blockIndex 176), mark83, mark176, template460, [
       (EN.Certificate.SharedKeys.v26590, maskMove561), (EN.Certificate.SharedKeys.v28234,
       maskMove1246)]⟩,
     ⟨(blockIndex 83), (blockIndex 177), mark83, mark177, template460, [
       (EN.Certificate.SharedKeys.v26575, maskMove561), (EN.Certificate.SharedKeys.v28200,
       maskMove1246)]⟩,
     ⟨(blockIndex 83), (blockIndex 178), mark83, mark178, template460, [
       (EN.Certificate.SharedKeys.v26568, maskMove561), (EN.Certificate.SharedKeys.v28254,
       maskMove1246)]⟩,
     ⟨(blockIndex 83), (blockIndex 179), mark83, mark179, template460, [
       (EN.Certificate.SharedKeys.v26593, maskMove561), (EN.Certificate.SharedKeys.v28245,
       maskMove1246)]⟩,
     ⟨(blockIndex 83), (blockIndex 180), mark83, mark180, template460, [
       (EN.Certificate.SharedKeys.v26595, maskMove561), (EN.Certificate.SharedKeys.v28249,
       maskMove1246)]⟩,
     ⟨(blockIndex 83), (blockIndex 181), mark83, mark181, template461, [
       (EN.Certificate.SharedKeys.v26114, maskMove574), (EN.Certificate.SharedKeys.v28929,
       maskMove1258)]⟩,
     ⟨(blockIndex 83), (blockIndex 182), mark83, mark182, template461, [
       (EN.Certificate.SharedKeys.v26144, maskMove574), (EN.Certificate.SharedKeys.v28945,
       maskMove1258)]⟩,
     ⟨(blockIndex 83), (blockIndex 183), mark83, mark183, template461, [
       (EN.Certificate.SharedKeys.v26149, maskMove574), (EN.Certificate.SharedKeys.v28950,
       maskMove1258)]⟩,
     ⟨(blockIndex 83), (blockIndex 184), mark83, mark184, template461, [
       (EN.Certificate.SharedKeys.v26138, maskMove574), (EN.Certificate.SharedKeys.v28955,
       maskMove1258)]⟩,
     ⟨(blockIndex 83), (blockIndex 185), mark83, mark185, template461, [
       (EN.Certificate.SharedKeys.v26123, maskMove574), (EN.Certificate.SharedKeys.v28929,
       maskMove1259)]⟩,
     ⟨(blockIndex 83), (blockIndex 186), mark83, mark186, template461, [
       (EN.Certificate.SharedKeys.v26156, maskMove574), (EN.Certificate.SharedKeys.v28945,
       maskMove1259)]⟩,
     ⟨(blockIndex 83), (blockIndex 187), mark83, mark187, template461, [
       (EN.Certificate.SharedKeys.v26159, maskMove574), (EN.Certificate.SharedKeys.v28950,
       maskMove1259)]⟩,
     ⟨(blockIndex 83), (blockIndex 188), mark83, mark188, template462, [
       (EN.Certificate.SharedKeys.v26662, maskMove577), (EN.Certificate.SharedKeys.v28975,
       maskMove1261)]⟩,
     ⟨(blockIndex 83), (blockIndex 189), mark83, mark189, template462, [
       (EN.Certificate.SharedKeys.v26702, maskMove577), (EN.Certificate.SharedKeys.v28991,
       maskMove1261)]⟩,
     ⟨(blockIndex 83), (blockIndex 190), mark83, mark190, template462, [
       (EN.Certificate.SharedKeys.v26711, maskMove577), (EN.Certificate.SharedKeys.v28996,
       maskMove1261)]⟩,
     ⟨(blockIndex 83), (blockIndex 191), mark83, mark191, template462, [
       (EN.Certificate.SharedKeys.v26696, maskMove577), (EN.Certificate.SharedKeys.v28964,
       maskMove1261)]⟩,
     ⟨(blockIndex 83), (blockIndex 192), mark83, mark192, template462, [
       (EN.Certificate.SharedKeys.v26689, maskMove577), (EN.Certificate.SharedKeys.v29001,
       maskMove1261)]⟩,
     ⟨(blockIndex 83), (blockIndex 193), mark83, mark193, template462, [
       (EN.Certificate.SharedKeys.v26672, maskMove577), (EN.Certificate.SharedKeys.v28975,
       maskMove1262)]⟩,
     ⟨(blockIndex 83), (blockIndex 194), mark83, mark194, template462, [
       (EN.Certificate.SharedKeys.v26714, maskMove577), (EN.Certificate.SharedKeys.v28991,
       maskMove1262)]⟩,
     ⟨(blockIndex 83), (blockIndex 195), mark83, mark195, template462, [
       (EN.Certificate.SharedKeys.v26716, maskMove577), (EN.Certificate.SharedKeys.v28996,
       maskMove1262)]⟩,
     ⟨(blockIndex 83), (blockIndex 196), mark83, mark196, template463, [
       (EN.Certificate.SharedKeys.v29115, maskMove613), (EN.Certificate.SharedKeys.v29391,
       maskMove1293)]⟩,
     ⟨(blockIndex 83), (blockIndex 197), mark83, mark197, template463, [
       (EN.Certificate.SharedKeys.v29126, maskMove613), (EN.Certificate.SharedKeys.v29402,
       maskMove1293)]⟩,
     ⟨(blockIndex 83), (blockIndex 198), mark83, mark198, template463, [
       (EN.Certificate.SharedKeys.v29130, maskMove613), (EN.Certificate.SharedKeys.v29406,
       maskMove1293)]⟩,
     ⟨(blockIndex 83), (blockIndex 199), mark83, mark199, template463, [
       (EN.Certificate.SharedKeys.v29135, maskMove613), (EN.Certificate.SharedKeys.v29411,
       maskMove1293)]⟩,
     ⟨(blockIndex 83), (blockIndex 200), mark83, mark200, template463, [
       (EN.Certificate.SharedKeys.v29100, maskMove613), (EN.Certificate.SharedKeys.v29376,
       maskMove1293)]⟩,
     ⟨(blockIndex 83), (blockIndex 201), mark83, mark201, template463, [
       (EN.Certificate.SharedKeys.v29091, maskMove613), (EN.Certificate.SharedKeys.v29367,
       maskMove1293)]⟩,
     ⟨(blockIndex 83), (blockIndex 202), mark83, mark202, template463, [
       (EN.Certificate.SharedKeys.v29108, maskMove613), (EN.Certificate.SharedKeys.v29384,
       maskMove1293)]⟩,
     ⟨(blockIndex 83), (blockIndex 203), mark83, mark203, template464, [
       (EN.Certificate.SharedKeys.v29181, maskMove615), (EN.Certificate.SharedKeys.v29469,
       maskMove1295)]⟩,
     ⟨(blockIndex 83), (blockIndex 204), mark83, mark204, template464, [
       (EN.Certificate.SharedKeys.v29192, maskMove615), (EN.Certificate.SharedKeys.v29480,
       maskMove1295)]⟩,
     ⟨(blockIndex 83), (blockIndex 205), mark83, mark205, template464, [
       (EN.Certificate.SharedKeys.v29196, maskMove615), (EN.Certificate.SharedKeys.v29484,
       maskMove1295)]⟩,
     ⟨(blockIndex 83), (blockIndex 206), mark83, mark206, template464, [
       (EN.Certificate.SharedKeys.v29147, maskMove615), (EN.Certificate.SharedKeys.v29424,
       maskMove1295)]⟩] (by checked_rfl)

end Representatives10400

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives10432


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 207), mark83, mark207, template464, [
      (EN.Certificate.SharedKeys.v29201, maskMove615), (EN.Certificate.SharedKeys.v29489,
      maskMove1295)]⟩,
     ⟨(blockIndex 83), (blockIndex 208), mark83, mark208, template464, [
       (EN.Certificate.SharedKeys.v29166, maskMove615), (EN.Certificate.SharedKeys.v29454,
       maskMove1295)]⟩,
     ⟨(blockIndex 83), (blockIndex 209), mark83, mark209, template464, [
       (EN.Certificate.SharedKeys.v29157, maskMove615), (EN.Certificate.SharedKeys.v29445,
       maskMove1295)]⟩,
     ⟨(blockIndex 83), (blockIndex 210), mark83, mark210, template464, [
       (EN.Certificate.SharedKeys.v29174, maskMove615), (EN.Certificate.SharedKeys.v29462,
       maskMove1295)]⟩,
     ⟨(blockIndex 83), (blockIndex 211), mark83, mark211, template465, [
       (EN.Certificate.SharedKeys.v29247, maskMove624), (EN.Certificate.SharedKeys.v29547,
       maskMove1305)]⟩,
     ⟨(blockIndex 83), (blockIndex 212), mark83, mark212, template465, [
       (EN.Certificate.SharedKeys.v29258, maskMove624), (EN.Certificate.SharedKeys.v29558,
       maskMove1305)]⟩,
     ⟨(blockIndex 83), (blockIndex 213), mark83, mark213, template465, [
       (EN.Certificate.SharedKeys.v29262, maskMove624), (EN.Certificate.SharedKeys.v29562,
       maskMove1305)]⟩,
     ⟨(blockIndex 83), (blockIndex 214), mark83, mark214, template465, [
       (EN.Certificate.SharedKeys.v29267, maskMove624), (EN.Certificate.SharedKeys.v29567,
       maskMove1305)]⟩,
     ⟨(blockIndex 83), (blockIndex 215), mark83, mark215, template465, [
       (EN.Certificate.SharedKeys.v29213, maskMove624), (EN.Certificate.SharedKeys.v29502,
       maskMove1305)]⟩,
     ⟨(blockIndex 83), (blockIndex 216), mark83, mark216, template465, [
       (EN.Certificate.SharedKeys.v29232, maskMove624), (EN.Certificate.SharedKeys.v29532,
       maskMove1305)]⟩,
     ⟨(blockIndex 83), (blockIndex 217), mark83, mark217, template465, [
       (EN.Certificate.SharedKeys.v29223, maskMove624), (EN.Certificate.SharedKeys.v29523,
       maskMove1305)]⟩,
     ⟨(blockIndex 83), (blockIndex 218), mark83, mark218, template465, [
       (EN.Certificate.SharedKeys.v29240, maskMove624), (EN.Certificate.SharedKeys.v29540,
       maskMove1305)]⟩,
     ⟨(blockIndex 83), (blockIndex 219), mark83, mark219, template466, [
       (EN.Certificate.SharedKeys.v29325, maskMove626), (EN.Certificate.SharedKeys.v29638,
       maskMove1308)]⟩,
     ⟨(blockIndex 83), (blockIndex 220), mark83, mark220, template466, [
       (EN.Certificate.SharedKeys.v29336, maskMove626), (EN.Certificate.SharedKeys.v29649,
       maskMove1308)]⟩,
     ⟨(blockIndex 83), (blockIndex 221), mark83, mark221, template466, [
       (EN.Certificate.SharedKeys.v29340, maskMove626), (EN.Certificate.SharedKeys.v29653,
       maskMove1308)]⟩,
     ⟨(blockIndex 83), (blockIndex 222), mark83, mark222, template466, [
       (EN.Certificate.SharedKeys.v29280, maskMove626), (EN.Certificate.SharedKeys.v29581,
       maskMove1308)]⟩,
     ⟨(blockIndex 83), (blockIndex 223), mark83, mark223, template466, [
       (EN.Certificate.SharedKeys.v29345, maskMove626), (EN.Certificate.SharedKeys.v29658,
       maskMove1308)]⟩,
     ⟨(blockIndex 83), (blockIndex 224), mark83, mark224, template466, [
       (EN.Certificate.SharedKeys.v29291, maskMove626), (EN.Certificate.SharedKeys.v29593,
       maskMove1308)]⟩,
     ⟨(blockIndex 83), (blockIndex 225), mark83, mark225, template466, [
       (EN.Certificate.SharedKeys.v29310, maskMove626), (EN.Certificate.SharedKeys.v29623,
       maskMove1308)]⟩,
     ⟨(blockIndex 83), (blockIndex 226), mark83, mark226, template466, [
       (EN.Certificate.SharedKeys.v29301, maskMove626), (EN.Certificate.SharedKeys.v29614,
       maskMove1308)]⟩,
     ⟨(blockIndex 83), (blockIndex 227), mark83, mark227, template466, [
       (EN.Certificate.SharedKeys.v29318, maskMove626), (EN.Certificate.SharedKeys.v29631,
       maskMove1308)]⟩,
     ⟨(blockIndex 84), (blockIndex 84), mark84, mark84, template467, [
       (EN.Certificate.SharedKeys.v18968, maskMove297), (EN.Certificate.SharedKeys.v22892,
       maskMove950)]⟩,
     ⟨(blockIndex 84), (blockIndex 85), mark84, mark85, template467, [
       (EN.Certificate.SharedKeys.v18963, maskMove297), (EN.Certificate.SharedKeys.v22886,
       maskMove950)]⟩,
     ⟨(blockIndex 84), (blockIndex 86), mark84, mark86, template467, [
       (EN.Certificate.SharedKeys.v18969, maskMove297), (EN.Certificate.SharedKeys.v22893,
       maskMove950)]⟩,
     ⟨(blockIndex 84), (blockIndex 87), mark84, mark87, template467, [
       (EN.Certificate.SharedKeys.v18971, maskMove297), (EN.Certificate.SharedKeys.v22895,
       maskMove950)]⟩,
     ⟨(blockIndex 84), (blockIndex 88), mark84, mark88, template467, [
       (EN.Certificate.SharedKeys.v18970, maskMove298), (EN.Certificate.SharedKeys.v22894,
       maskMove951)]⟩,
     ⟨(blockIndex 84), (blockIndex 89), mark84, mark89, template467, [
       (EN.Certificate.SharedKeys.v18972, maskMove298), (EN.Certificate.SharedKeys.v22897,
       maskMove951)]⟩,
     ⟨(blockIndex 84), (blockIndex 90), mark84, mark90, template468, [
       (EN.Certificate.SharedKeys.v19115, maskMove299), (EN.Certificate.SharedKeys.v22974,
       maskMove952)]⟩,
     ⟨(blockIndex 84), (blockIndex 91), mark84, mark91, template468, [
       (EN.Certificate.SharedKeys.v19100, maskMove299), (EN.Certificate.SharedKeys.v22966,
       maskMove952)]⟩,
     ⟨(blockIndex 84), (blockIndex 92), mark84, mark92, template468, [
       (EN.Certificate.SharedKeys.v19116, maskMove299), (EN.Certificate.SharedKeys.v22975,
       maskMove952)]⟩,
     ⟨(blockIndex 84), (blockIndex 93), mark84, mark93, template468, [
       (EN.Certificate.SharedKeys.v19108, maskMove299), (EN.Certificate.SharedKeys.v22957,
       maskMove952)]⟩,
     ⟨(blockIndex 84), (blockIndex 94), mark84, mark94, template468, [
       (EN.Certificate.SharedKeys.v19119, maskMove299), (EN.Certificate.SharedKeys.v22978,
       maskMove952)]⟩] (by checked_rfl)

end Representatives10432

namespace Representatives10464


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 95), mark84, mark95, template468, [
      (EN.Certificate.SharedKeys.v19117, maskMove299), (EN.Certificate.SharedKeys.v22976,
      maskMove952)]⟩,
     ⟨(blockIndex 84), (blockIndex 96), mark84, mark96, template468, [
       (EN.Certificate.SharedKeys.v19120, maskMove299), (EN.Certificate.SharedKeys.v22980,
       maskMove952)]⟩,
     ⟨(blockIndex 84), (blockIndex 97), mark84, mark97, template469, [
       (EN.Certificate.SharedKeys.v26070, maskMove302), (EN.Certificate.SharedKeys.v26983,
       maskMove955)]⟩,
     ⟨(blockIndex 84), (blockIndex 98), mark84, mark98, template469, [
       (EN.Certificate.SharedKeys.v26062, maskMove302), (EN.Certificate.SharedKeys.v26984,
       maskMove956)]⟩,
     ⟨(blockIndex 84), (blockIndex 99), mark84, mark99, template469, [
       (EN.Certificate.SharedKeys.v26071, maskMove302), (EN.Certificate.SharedKeys.v26985,
       maskMove955)]⟩,
     ⟨(blockIndex 84), (blockIndex 100), mark84, mark100, template469, [
       (EN.Certificate.SharedKeys.v26074, maskMove302), (EN.Certificate.SharedKeys.v26992,
       maskMove955)]⟩,
     ⟨(blockIndex 84), (blockIndex 101), mark84, mark101, template469, [
       (EN.Certificate.SharedKeys.v26076, maskMove302), (EN.Certificate.SharedKeys.v26988,
       maskMove955)]⟩,
     ⟨(blockIndex 84), (blockIndex 102), mark84, mark102, template469, [
       (EN.Certificate.SharedKeys.v26072, maskMove302), (EN.Certificate.SharedKeys.v26987,
       maskMove955)]⟩,
     ⟨(blockIndex 84), (blockIndex 103), mark84, mark103, template469, [
       (EN.Certificate.SharedKeys.v26075, maskMove302), (EN.Certificate.SharedKeys.v26989,
       maskMove955)]⟩,
     ⟨(blockIndex 84), (blockIndex 104), mark84, mark104, template470, [
       (EN.Certificate.SharedKeys.v26180, maskMove305), (EN.Certificate.SharedKeys.v27021,
       maskMove958)]⟩,
     ⟨(blockIndex 84), (blockIndex 105), mark84, mark105, template470, [
       (EN.Certificate.SharedKeys.v26172, maskMove305), (EN.Certificate.SharedKeys.v27022,
       maskMove959)]⟩,
     ⟨(blockIndex 84), (blockIndex 106), mark84, mark106, template470, [
       (EN.Certificate.SharedKeys.v26181, maskMove305), (EN.Certificate.SharedKeys.v27023,
       maskMove958)]⟩,
     ⟨(blockIndex 84), (blockIndex 107), mark84, mark107, template470, [
       (EN.Certificate.SharedKeys.v26163, maskMove305), (EN.Certificate.SharedKeys.v27015,
       maskMove958)]⟩,
     ⟨(blockIndex 84), (blockIndex 108), mark84, mark108, template470, [
       (EN.Certificate.SharedKeys.v26184, maskMove305), (EN.Certificate.SharedKeys.v27030,
       maskMove958)]⟩,
     ⟨(blockIndex 84), (blockIndex 109), mark84, mark109, template470, [
       (EN.Certificate.SharedKeys.v26186, maskMove305), (EN.Certificate.SharedKeys.v27026,
       maskMove958)]⟩,
     ⟨(blockIndex 84), (blockIndex 110), mark84, mark110, template470, [
       (EN.Certificate.SharedKeys.v26182, maskMove305), (EN.Certificate.SharedKeys.v27025,
       maskMove958)]⟩,
     ⟨(blockIndex 84), (blockIndex 111), mark84, mark111, template470, [
       (EN.Certificate.SharedKeys.v26185, maskMove305), (EN.Certificate.SharedKeys.v27027,
       maskMove958)]⟩,
     ⟨(blockIndex 84), (blockIndex 140), mark84, mark140, template471, [
       (EN.Certificate.SharedKeys.v24864, maskMove438), (EN.Certificate.SharedKeys.v27290,
       maskMove1071)]⟩,
     ⟨(blockIndex 84), (blockIndex 141), mark84, mark141, template471, [
       (EN.Certificate.SharedKeys.v24858, maskMove437), (EN.Certificate.SharedKeys.v27291,
       maskMove1072)]⟩,
     ⟨(blockIndex 84), (blockIndex 142), mark84, mark142, template471, [
       (EN.Certificate.SharedKeys.v24858, maskMove438), (EN.Certificate.SharedKeys.v27291,
       maskMove1073)]⟩,
     ⟨(blockIndex 84), (blockIndex 143), mark84, mark143, template471, [
       (EN.Certificate.SharedKeys.v24865, maskMove438), (EN.Certificate.SharedKeys.v27295,
       maskMove1071)]⟩,
     ⟨(blockIndex 84), (blockIndex 144), mark84, mark144, template471, [
       (EN.Certificate.SharedKeys.v24861, maskMove439), (EN.Certificate.SharedKeys.v27293,
       maskMove1071)]⟩,
     ⟨(blockIndex 84), (blockIndex 145), mark84, mark145, template471, [
       (EN.Certificate.SharedKeys.v24866, maskMove437), (EN.Certificate.SharedKeys.v27294,
       maskMove1071)]⟩,
     ⟨(blockIndex 84), (blockIndex 146), mark84, mark146, template472, [
       (EN.Certificate.SharedKeys.v24910, maskMove441), (EN.Certificate.SharedKeys.v27309,
       maskMove1076)]⟩,
     ⟨(blockIndex 84), (blockIndex 147), mark84, mark147, template472, [
       (EN.Certificate.SharedKeys.v24897, maskMove441), (EN.Certificate.SharedKeys.v27310,
       maskMove1077)]⟩,
     ⟨(blockIndex 84), (blockIndex 148), mark84, mark148, template472, [
       (EN.Certificate.SharedKeys.v24904, maskMove441), (EN.Certificate.SharedKeys.v27311,
       maskMove1076)]⟩,
     ⟨(blockIndex 84), (blockIndex 149), mark84, mark149, template472, [
       (EN.Certificate.SharedKeys.v24889, maskMove441), (EN.Certificate.SharedKeys.v27303,
       maskMove1076)]⟩,
     ⟨(blockIndex 84), (blockIndex 150), mark84, mark150, template472, [
       (EN.Certificate.SharedKeys.v24913, maskMove441), (EN.Certificate.SharedKeys.v27317,
       maskMove1076)]⟩,
     ⟨(blockIndex 84), (blockIndex 151), mark84, mark151, template472, [
       (EN.Certificate.SharedKeys.v24911, maskMove441), (EN.Certificate.SharedKeys.v27313,
       maskMove1076)]⟩,
     ⟨(blockIndex 84), (blockIndex 152), mark84, mark152, template472, [
       (EN.Certificate.SharedKeys.v24914, maskMove441), (EN.Certificate.SharedKeys.v27314,
       maskMove1076)]⟩,
     ⟨(blockIndex 84), (blockIndex 153), mark84, mark153, template473, [
       (EN.Certificate.SharedKeys.v28433, maskMove444), (EN.Certificate.SharedKeys.v29082,
       maskMove1080)]⟩,
     ⟨(blockIndex 84), (blockIndex 154), mark84, mark154, template473, [
       (EN.Certificate.SharedKeys.v28434, maskMove444), (EN.Certificate.SharedKeys.v29083,
       maskMove1080)]⟩] (by checked_rfl)

end Representatives10464

end EN.Certificate.ReplayFlagActions.Block313
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock313.B0003 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives10496


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 155), mark84, mark155, template473, [
      (EN.Certificate.SharedKeys.v28435, maskMove444), (EN.Certificate.SharedKeys.v29084,
      maskMove1080)]⟩,
     ⟨(blockIndex 84), (blockIndex 156), mark84, mark156, template473, [
       (EN.Certificate.SharedKeys.v28441, maskMove444), (EN.Certificate.SharedKeys.v29091,
       maskMove1080)]⟩,
     ⟨(blockIndex 84), (blockIndex 157), mark84, mark157, template473, [
       (EN.Certificate.SharedKeys.v28437, maskMove444), (EN.Certificate.SharedKeys.v29087,
       maskMove1080)]⟩,
     ⟨(blockIndex 84), (blockIndex 158), mark84, mark158, template473, [
       (EN.Certificate.SharedKeys.v28436, maskMove444), (EN.Certificate.SharedKeys.v29086,
       maskMove1080)]⟩,
     ⟨(blockIndex 84), (blockIndex 159), mark84, mark159, template473, [
       (EN.Certificate.SharedKeys.v28438, maskMove444), (EN.Certificate.SharedKeys.v29088,
       maskMove1080)]⟩,
     ⟨(blockIndex 84), (blockIndex 160), mark84, mark160, template474, [
       (EN.Certificate.SharedKeys.v28488, maskMove446), (EN.Certificate.SharedKeys.v29148,
       maskMove1082)]⟩,
     ⟨(blockIndex 84), (blockIndex 161), mark84, mark161, template474, [
       (EN.Certificate.SharedKeys.v28489, maskMove446), (EN.Certificate.SharedKeys.v29149,
       maskMove1082)]⟩,
     ⟨(blockIndex 84), (blockIndex 162), mark84, mark162, template474, [
       (EN.Certificate.SharedKeys.v28490, maskMove446), (EN.Certificate.SharedKeys.v29150,
       maskMove1082)]⟩,
     ⟨(blockIndex 84), (blockIndex 163), mark84, mark163, template474, [
       (EN.Certificate.SharedKeys.v28479, maskMove446), (EN.Certificate.SharedKeys.v29138,
       maskMove1082)]⟩,
     ⟨(blockIndex 84), (blockIndex 164), mark84, mark164, template474, [
       (EN.Certificate.SharedKeys.v28496, maskMove446), (EN.Certificate.SharedKeys.v29157,
       maskMove1082)]⟩,
     ⟨(blockIndex 84), (blockIndex 165), mark84, mark165, template474, [
       (EN.Certificate.SharedKeys.v28492, maskMove446), (EN.Certificate.SharedKeys.v29153,
       maskMove1082)]⟩,
     ⟨(blockIndex 84), (blockIndex 166), mark84, mark166, template474, [
       (EN.Certificate.SharedKeys.v28491, maskMove446), (EN.Certificate.SharedKeys.v29152,
       maskMove1082)]⟩,
     ⟨(blockIndex 84), (blockIndex 167), mark84, mark167, template474, [
       (EN.Certificate.SharedKeys.v28493, maskMove446), (EN.Certificate.SharedKeys.v29154,
       maskMove1082)]⟩,
     ⟨(blockIndex 84), (blockIndex 168), mark84, mark168, template475, [
       (EN.Certificate.SharedKeys.v27456, maskMove578), (EN.Certificate.SharedKeys.v28442,
       maskMove1263)]⟩,
     ⟨(blockIndex 84), (blockIndex 169), mark84, mark169, template475, [
       (EN.Certificate.SharedKeys.v27446, maskMove578), (EN.Certificate.SharedKeys.v28434,
       maskMove1263)]⟩,
     ⟨(blockIndex 84), (blockIndex 170), mark84, mark170, template475, [
       (EN.Certificate.SharedKeys.v27450, maskMove578), (EN.Certificate.SharedKeys.v28443,
       maskMove1263)]⟩,
     ⟨(blockIndex 84), (blockIndex 171), mark84, mark171, template475, [
       (EN.Certificate.SharedKeys.v27458, maskMove578), (EN.Certificate.SharedKeys.v28448,
       maskMove1263)]⟩,
     ⟨(blockIndex 84), (blockIndex 172), mark84, mark172, template475, [
       (EN.Certificate.SharedKeys.v27455, maskMove579), (EN.Certificate.SharedKeys.v28445,
       maskMove1263)]⟩,
     ⟨(blockIndex 84), (blockIndex 173), mark84, mark173, template475, [
       (EN.Certificate.SharedKeys.v27459, maskMove578), (EN.Certificate.SharedKeys.v28446,
       maskMove1263)]⟩,
     ⟨(blockIndex 84), (blockIndex 174), mark84, mark174, template476, [
       (EN.Certificate.SharedKeys.v27534, maskMove582), (EN.Certificate.SharedKeys.v28497,
       maskMove1265)]⟩,
     ⟨(blockIndex 84), (blockIndex 175), mark84, mark175, template476, [
       (EN.Certificate.SharedKeys.v27521, maskMove582), (EN.Certificate.SharedKeys.v28489,
       maskMove1265)]⟩,
     ⟨(blockIndex 84), (blockIndex 176), mark84, mark176, template476, [
       (EN.Certificate.SharedKeys.v27528, maskMove582), (EN.Certificate.SharedKeys.v28498,
       maskMove1265)]⟩,
     ⟨(blockIndex 84), (blockIndex 177), mark84, mark177, template476, [
       (EN.Certificate.SharedKeys.v27513, maskMove582), (EN.Certificate.SharedKeys.v28480,
       maskMove1265)]⟩,
     ⟨(blockIndex 84), (blockIndex 178), mark84, mark178, template476, [
       (EN.Certificate.SharedKeys.v27536, maskMove582), (EN.Certificate.SharedKeys.v28503,
       maskMove1265)]⟩,
     ⟨(blockIndex 84), (blockIndex 179), mark84, mark179, template476, [
       (EN.Certificate.SharedKeys.v27537, maskMove582), (EN.Certificate.SharedKeys.v28500,
       maskMove1265)]⟩,
     ⟨(blockIndex 84), (blockIndex 180), mark84, mark180, template476, [
       (EN.Certificate.SharedKeys.v27538, maskMove582), (EN.Certificate.SharedKeys.v28501,
       maskMove1265)]⟩,
     ⟨(blockIndex 84), (blockIndex 181), mark84, mark181, template477, [
       (EN.Certificate.SharedKeys.v29660, maskMove589), (EN.Certificate.SharedKeys.v29733,
       maskMove1271)]⟩,
     ⟨(blockIndex 84), (blockIndex 182), mark84, mark182, template477, [
       (EN.Certificate.SharedKeys.v29661, maskMove590), (EN.Certificate.SharedKeys.v29734,
       maskMove1271)]⟩,
     ⟨(blockIndex 84), (blockIndex 183), mark84, mark183, template477, [
       (EN.Certificate.SharedKeys.v29662, maskMove589), (EN.Certificate.SharedKeys.v29735,
       maskMove1271)]⟩,
     ⟨(blockIndex 84), (blockIndex 184), mark84, mark184, template477, [
       (EN.Certificate.SharedKeys.v29668, maskMove589), (EN.Certificate.SharedKeys.v29738,
       maskMove1271)]⟩,
     ⟨(blockIndex 84), (blockIndex 185), mark84, mark185, template477, [
       (EN.Certificate.SharedKeys.v29663, maskMove589), (EN.Certificate.SharedKeys.v29712,
       maskMove1271)]⟩,
     ⟨(blockIndex 84), (blockIndex 186), mark84, mark186, template477, [
       (EN.Certificate.SharedKeys.v29664, maskMove589), (EN.Certificate.SharedKeys.v29720,
       maskMove1271)]⟩] (by checked_rfl)

end Representatives10496

namespace Representatives10528


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 187), mark84, mark187, template477, [
      (EN.Certificate.SharedKeys.v29665, maskMove589), (EN.Certificate.SharedKeys.v29727,
      maskMove1271)]⟩,
     ⟨(blockIndex 84), (blockIndex 188), mark84, mark188, template478, [
       (EN.Certificate.SharedKeys.v29682, maskMove594), (EN.Certificate.SharedKeys.v29799,
       maskMove1274)]⟩,
     ⟨(blockIndex 84), (blockIndex 189), mark84, mark189, template478, [
       (EN.Certificate.SharedKeys.v29683, maskMove595), (EN.Certificate.SharedKeys.v29800,
       maskMove1274)]⟩,
     ⟨(blockIndex 84), (blockIndex 190), mark84, mark190, template478, [
       (EN.Certificate.SharedKeys.v29684, maskMove594), (EN.Certificate.SharedKeys.v29801,
       maskMove1274)]⟩,
     ⟨(blockIndex 84), (blockIndex 191), mark84, mark191, template478, [
       (EN.Certificate.SharedKeys.v29678, maskMove594), (EN.Certificate.SharedKeys.v29759,
       maskMove1274)]⟩,
     ⟨(blockIndex 84), (blockIndex 192), mark84, mark192, template478, [
       (EN.Certificate.SharedKeys.v29690, maskMove594), (EN.Certificate.SharedKeys.v29804,
       maskMove1274)]⟩,
     ⟨(blockIndex 84), (blockIndex 193), mark84, mark193, template478, [
       (EN.Certificate.SharedKeys.v29685, maskMove594), (EN.Certificate.SharedKeys.v29778,
       maskMove1274)]⟩,
     ⟨(blockIndex 84), (blockIndex 194), mark84, mark194, template478, [
       (EN.Certificate.SharedKeys.v29686, maskMove594), (EN.Certificate.SharedKeys.v29786,
       maskMove1274)]⟩,
     ⟨(blockIndex 84), (blockIndex 195), mark84, mark195, template478, [
       (EN.Certificate.SharedKeys.v29687, maskMove594), (EN.Certificate.SharedKeys.v29793,
       maskMove1274)]⟩,
     ⟨(blockIndex 84), (blockIndex 196), mark84, mark196, template479, [
       (EN.Certificate.SharedKeys.v27773, maskMove627), (EN.Certificate.SharedKeys.v29092,
       maskMove1309)]⟩,
     ⟨(blockIndex 84), (blockIndex 197), mark84, mark197, template479, [
       (EN.Certificate.SharedKeys.v27759, maskMove627), (EN.Certificate.SharedKeys.v29083,
       maskMove1309)]⟩,
     ⟨(blockIndex 84), (blockIndex 198), mark84, mark198, template479, [
       (EN.Certificate.SharedKeys.v27767, maskMove627), (EN.Certificate.SharedKeys.v29093,
       maskMove1309)]⟩,
     ⟨(blockIndex 84), (blockIndex 199), mark84, mark199, template479, [
       (EN.Certificate.SharedKeys.v27774, maskMove627), (EN.Certificate.SharedKeys.v29099,
       maskMove1309)]⟩,
     ⟨(blockIndex 84), (blockIndex 200), mark84, mark200, template479, [
       (EN.Certificate.SharedKeys.v27762, maskMove628), (EN.Certificate.SharedKeys.v29094,
       maskMove1309)]⟩,
     ⟨(blockIndex 84), (blockIndex 201), mark84, mark201, template479, [
       (EN.Certificate.SharedKeys.v27775, maskMove627), (EN.Certificate.SharedKeys.v29096,
       maskMove1309)]⟩,
     ⟨(blockIndex 84), (blockIndex 202), mark84, mark202, template479, [
       (EN.Certificate.SharedKeys.v27776, maskMove627), (EN.Certificate.SharedKeys.v29097,
       maskMove1309)]⟩,
     ⟨(blockIndex 84), (blockIndex 203), mark84, mark203, template480, [
       (EN.Certificate.SharedKeys.v27840, maskMove631), (EN.Certificate.SharedKeys.v29158,
       maskMove1311)]⟩,
     ⟨(blockIndex 84), (blockIndex 204), mark84, mark204, template480, [
       (EN.Certificate.SharedKeys.v27825, maskMove631), (EN.Certificate.SharedKeys.v29149,
       maskMove1311)]⟩,
     ⟨(blockIndex 84), (blockIndex 205), mark84, mark205, template480, [
       (EN.Certificate.SharedKeys.v27833, maskMove631), (EN.Certificate.SharedKeys.v29159,
       maskMove1311)]⟩,
     ⟨(blockIndex 84), (blockIndex 206), mark84, mark206, template480, [
       (EN.Certificate.SharedKeys.v27816, maskMove631), (EN.Certificate.SharedKeys.v29139,
       maskMove1311)]⟩,
     ⟨(blockIndex 84), (blockIndex 207), mark84, mark207, template480, [
       (EN.Certificate.SharedKeys.v27843, maskMove631), (EN.Certificate.SharedKeys.v29165,
       maskMove1311)]⟩,
     ⟨(blockIndex 84), (blockIndex 208), mark84, mark208, template480, [
       (EN.Certificate.SharedKeys.v27841, maskMove631), (EN.Certificate.SharedKeys.v29160,
       maskMove1311)]⟩,
     ⟨(blockIndex 84), (blockIndex 209), mark84, mark209, template480, [
       (EN.Certificate.SharedKeys.v27844, maskMove631), (EN.Certificate.SharedKeys.v29162,
       maskMove1311)]⟩,
     ⟨(blockIndex 84), (blockIndex 210), mark84, mark210, template480, [
       (EN.Certificate.SharedKeys.v27845, maskMove631), (EN.Certificate.SharedKeys.v29163,
       maskMove1311)]⟩,
     ⟨(blockIndex 84), (blockIndex 211), mark84, mark211, template481, [
       (EN.Certificate.SharedKeys.v29739, maskMove639), (EN.Certificate.SharedKeys.v29845,
       maskMove1319)]⟩,
     ⟨(blockIndex 84), (blockIndex 212), mark84, mark212, template481, [
       (EN.Certificate.SharedKeys.v29734, maskMove639), (EN.Certificate.SharedKeys.v29846,
       maskMove1320)]⟩,
     ⟨(blockIndex 84), (blockIndex 213), mark84, mark213, template481, [
       (EN.Certificate.SharedKeys.v29740, maskMove639), (EN.Certificate.SharedKeys.v29847,
       maskMove1319)]⟩,
     ⟨(blockIndex 84), (blockIndex 214), mark84, mark214, template481, [
       (EN.Certificate.SharedKeys.v29742, maskMove639), (EN.Certificate.SharedKeys.v29850,
       maskMove1319)]⟩,
     ⟨(blockIndex 84), (blockIndex 215), mark84, mark215, template481, [
       (EN.Certificate.SharedKeys.v29721, maskMove639), (EN.Certificate.SharedKeys.v29834,
       maskMove1319)]⟩,
     ⟨(blockIndex 84), (blockIndex 216), mark84, mark216, template481, [
       (EN.Certificate.SharedKeys.v29704, maskMove639), (EN.Certificate.SharedKeys.v29826,
       maskMove1320)]⟩,
     ⟨(blockIndex 84), (blockIndex 217), mark84, mark217, template481, [
       (EN.Certificate.SharedKeys.v29713, maskMove639), (EN.Certificate.SharedKeys.v29835,
       maskMove1320)]⟩,
     ⟨(blockIndex 84), (blockIndex 218), mark84, mark218, template481, [
       (EN.Certificate.SharedKeys.v29728, maskMove639), (EN.Certificate.SharedKeys.v29841,
       maskMove1319)]⟩] (by checked_rfl)

end Representatives10528

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives10560


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 219), mark84, mark219, template482, [
      (EN.Certificate.SharedKeys.v29805, maskMove642), (EN.Certificate.SharedKeys.v29891,
      maskMove1322)]⟩,
     ⟨(blockIndex 84), (blockIndex 220), mark84, mark220, template482, [
       (EN.Certificate.SharedKeys.v29800, maskMove642), (EN.Certificate.SharedKeys.v29892,
       maskMove1323)]⟩,
     ⟨(blockIndex 84), (blockIndex 221), mark84, mark221, template482, [
       (EN.Certificate.SharedKeys.v29806, maskMove642), (EN.Certificate.SharedKeys.v29893,
       maskMove1322)]⟩,
     ⟨(blockIndex 84), (blockIndex 222), mark84, mark222, template482, [
       (EN.Certificate.SharedKeys.v29760, maskMove642), (EN.Certificate.SharedKeys.v29862,
       maskMove1322)]⟩,
     ⟨(blockIndex 84), (blockIndex 223), mark84, mark223, template482, [
       (EN.Certificate.SharedKeys.v29808, maskMove642), (EN.Certificate.SharedKeys.v29896,
       maskMove1322)]⟩,
     ⟨(blockIndex 84), (blockIndex 224), mark84, mark224, template482, [
       (EN.Certificate.SharedKeys.v29787, maskMove642), (EN.Certificate.SharedKeys.v29880,
       maskMove1322)]⟩,
     ⟨(blockIndex 84), (blockIndex 225), mark84, mark225, template482, [
       (EN.Certificate.SharedKeys.v29770, maskMove642), (EN.Certificate.SharedKeys.v29872,
       maskMove1323)]⟩,
     ⟨(blockIndex 84), (blockIndex 226), mark84, mark226, template482, [
       (EN.Certificate.SharedKeys.v29779, maskMove642), (EN.Certificate.SharedKeys.v29881,
       maskMove1323)]⟩,
     ⟨(blockIndex 84), (blockIndex 227), mark84, mark227, template482, [
       (EN.Certificate.SharedKeys.v29794, maskMove642), (EN.Certificate.SharedKeys.v29887,
       maskMove1322)]⟩,
     ⟨(blockIndex 85), (blockIndex 85), mark85, mark85, template467, [
       (EN.Certificate.SharedKeys.v18962, maskMove297), (EN.Certificate.SharedKeys.v22885,
       maskMove950)]⟩,
     ⟨(blockIndex 85), (blockIndex 86), mark85, mark86, template467, [
       (EN.Certificate.SharedKeys.v18964, maskMove297), (EN.Certificate.SharedKeys.v22887,
       maskMove950)]⟩,
     ⟨(blockIndex 85), (blockIndex 87), mark85, mark87, template467, [
       (EN.Certificate.SharedKeys.v18966, maskMove297), (EN.Certificate.SharedKeys.v22889,
       maskMove950)]⟩,
     ⟨(blockIndex 85), (blockIndex 88), mark85, mark88, template467, [
       (EN.Certificate.SharedKeys.v18965, maskMove298), (EN.Certificate.SharedKeys.v22888,
       maskMove951)]⟩,
     ⟨(blockIndex 85), (blockIndex 89), mark85, mark89, template467, [
       (EN.Certificate.SharedKeys.v18967, maskMove298), (EN.Certificate.SharedKeys.v22891,
       maskMove951)]⟩,
     ⟨(blockIndex 85), (blockIndex 90), mark85, mark90, template468, [
       (EN.Certificate.SharedKeys.v19100, maskMove299), (EN.Certificate.SharedKeys.v22966,
       maskMove952)]⟩,
     ⟨(blockIndex 85), (blockIndex 91), mark85, mark91, template468, [
       (EN.Certificate.SharedKeys.v19098, maskMove299), (EN.Certificate.SharedKeys.v22965,
       maskMove952)]⟩,
     ⟨(blockIndex 85), (blockIndex 92), mark85, mark92, template468, [
       (EN.Certificate.SharedKeys.v19101, maskMove299), (EN.Certificate.SharedKeys.v22967,
       maskMove952)]⟩,
     ⟨(blockIndex 85), (blockIndex 93), mark85, mark93, template468, [
       (EN.Certificate.SharedKeys.v19099, maskMove299), (EN.Certificate.SharedKeys.v22956,
       maskMove952)]⟩,
     ⟨(blockIndex 85), (blockIndex 94), mark85, mark94, template468, [
       (EN.Certificate.SharedKeys.v19104, maskMove299), (EN.Certificate.SharedKeys.v22970,
       maskMove952)]⟩,
     ⟨(blockIndex 85), (blockIndex 95), mark85, mark95, template468, [
       (EN.Certificate.SharedKeys.v19102, maskMove299), (EN.Certificate.SharedKeys.v22968,
       maskMove952)]⟩,
     ⟨(blockIndex 85), (blockIndex 96), mark85, mark96, template468, [
       (EN.Certificate.SharedKeys.v19105, maskMove299), (EN.Certificate.SharedKeys.v22972,
       maskMove952)]⟩,
     ⟨(blockIndex 85), (blockIndex 97), mark85, mark97, template469, [
       (EN.Certificate.SharedKeys.v26062, maskMove302), (EN.Certificate.SharedKeys.v26984,
       maskMove956)]⟩,
     ⟨(blockIndex 85), (blockIndex 98), mark85, mark98, template469, [
       (EN.Certificate.SharedKeys.v26061, maskMove302), (EN.Certificate.SharedKeys.v26983,
       maskMove956)]⟩,
     ⟨(blockIndex 85), (blockIndex 99), mark85, mark99, template469, [
       (EN.Certificate.SharedKeys.v26063, maskMove302), (EN.Certificate.SharedKeys.v26985,
       maskMove956)]⟩,
     ⟨(blockIndex 85), (blockIndex 100), mark85, mark100, template469, [
       (EN.Certificate.SharedKeys.v26066, maskMove302), (EN.Certificate.SharedKeys.v26991,
       maskMove956)]⟩,
     ⟨(blockIndex 85), (blockIndex 101), mark85, mark101, template469, [
       (EN.Certificate.SharedKeys.v26068, maskMove302), (EN.Certificate.SharedKeys.v26989,
       maskMove956)]⟩,
     ⟨(blockIndex 85), (blockIndex 102), mark85, mark102, template469, [
       (EN.Certificate.SharedKeys.v26064, maskMove302), (EN.Certificate.SharedKeys.v26986,
       maskMove956)]⟩,
     ⟨(blockIndex 85), (blockIndex 103), mark85, mark103, template469, [
       (EN.Certificate.SharedKeys.v26067, maskMove302), (EN.Certificate.SharedKeys.v26988,
       maskMove956)]⟩,
     ⟨(blockIndex 85), (blockIndex 104), mark85, mark104, template470, [
       (EN.Certificate.SharedKeys.v26172, maskMove305), (EN.Certificate.SharedKeys.v27022,
       maskMove959)]⟩,
     ⟨(blockIndex 85), (blockIndex 105), mark85, mark105, template470, [
       (EN.Certificate.SharedKeys.v26171, maskMove305), (EN.Certificate.SharedKeys.v27021,
       maskMove959)]⟩,
     ⟨(blockIndex 85), (blockIndex 106), mark85, mark106, template470, [
       (EN.Certificate.SharedKeys.v26173, maskMove305), (EN.Certificate.SharedKeys.v27023,
       maskMove959)]⟩,
     ⟨(blockIndex 85), (blockIndex 107), mark85, mark107, template470, [
       (EN.Certificate.SharedKeys.v26162, maskMove305), (EN.Certificate.SharedKeys.v27015,
       maskMove959)]⟩] (by checked_rfl)

end Representatives10560

namespace Representatives10592


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 108), mark85, mark108, template470, [
      (EN.Certificate.SharedKeys.v26176, maskMove305), (EN.Certificate.SharedKeys.v27029,
      maskMove959)]⟩,
     ⟨(blockIndex 85), (blockIndex 109), mark85, mark109, template470, [
       (EN.Certificate.SharedKeys.v26178, maskMove305), (EN.Certificate.SharedKeys.v27027,
       maskMove959)]⟩,
     ⟨(blockIndex 85), (blockIndex 110), mark85, mark110, template470, [
       (EN.Certificate.SharedKeys.v26174, maskMove305), (EN.Certificate.SharedKeys.v27024,
       maskMove959)]⟩,
     ⟨(blockIndex 85), (blockIndex 111), mark85, mark111, template470, [
       (EN.Certificate.SharedKeys.v26177, maskMove305), (EN.Certificate.SharedKeys.v27026,
       maskMove959)]⟩,
     ⟨(blockIndex 85), (blockIndex 141), mark85, mark141, template471, [
       (EN.Certificate.SharedKeys.v24856, maskMove437), (EN.Certificate.SharedKeys.v27290,
       maskMove1074)]⟩,
     ⟨(blockIndex 85), (blockIndex 142), mark85, mark142, template471, [
       (EN.Certificate.SharedKeys.v24857, maskMove438), (EN.Certificate.SharedKeys.v27291,
       maskMove1075)]⟩,
     ⟨(blockIndex 85), (blockIndex 143), mark85, mark143, template471, [
       (EN.Certificate.SharedKeys.v24861, maskMove437), (EN.Certificate.SharedKeys.v27294,
       maskMove1074)]⟩,
     ⟨(blockIndex 85), (blockIndex 144), mark85, mark144, template471, [
       (EN.Certificate.SharedKeys.v24859, maskMove437), (EN.Certificate.SharedKeys.v27292,
       maskMove1074)]⟩,
     ⟨(blockIndex 85), (blockIndex 145), mark85, mark145, template471, [
       (EN.Certificate.SharedKeys.v24862, maskMove437), (EN.Certificate.SharedKeys.v27294,
       maskMove1072)]⟩,
     ⟨(blockIndex 85), (blockIndex 146), mark85, mark146, template472, [
       (EN.Certificate.SharedKeys.v24897, maskMove441), (EN.Certificate.SharedKeys.v27310,
       maskMove1077)]⟩,
     ⟨(blockIndex 85), (blockIndex 147), mark85, mark147, template472, [
       (EN.Certificate.SharedKeys.v24895, maskMove441), (EN.Certificate.SharedKeys.v27309,
       maskMove1077)]⟩,
     ⟨(blockIndex 85), (blockIndex 148), mark85, mark148, template472, [
       (EN.Certificate.SharedKeys.v24896, maskMove441), (EN.Certificate.SharedKeys.v27311,
       maskMove1077)]⟩,
     ⟨(blockIndex 85), (blockIndex 149), mark85, mark149, template472, [
       (EN.Certificate.SharedKeys.v24887, maskMove441), (EN.Certificate.SharedKeys.v27303,
       maskMove1077)]⟩,
     ⟨(blockIndex 85), (blockIndex 150), mark85, mark150, template472, [
       (EN.Certificate.SharedKeys.v24900, maskMove441), (EN.Certificate.SharedKeys.v27316,
       maskMove1077)]⟩,
     ⟨(blockIndex 85), (blockIndex 151), mark85, mark151, template472, [
       (EN.Certificate.SharedKeys.v24898, maskMove441), (EN.Certificate.SharedKeys.v27312,
       maskMove1077)]⟩,
     ⟨(blockIndex 85), (blockIndex 152), mark85, mark152, template472, [
       (EN.Certificate.SharedKeys.v24901, maskMove441), (EN.Certificate.SharedKeys.v27314,
       maskMove1077)]⟩,
     ⟨(blockIndex 85), (blockIndex 153), mark85, mark153, template473, [
       (EN.Certificate.SharedKeys.v28434, maskMove444), (EN.Certificate.SharedKeys.v29083,
       maskMove1080)]⟩,
     ⟨(blockIndex 85), (blockIndex 154), mark85, mark154, template473, [
       (EN.Certificate.SharedKeys.v28442, maskMove444), (EN.Certificate.SharedKeys.v29092,
       maskMove1080)]⟩,
     ⟨(blockIndex 85), (blockIndex 155), mark85, mark155, template473, [
       (EN.Certificate.SharedKeys.v28443, maskMove444), (EN.Certificate.SharedKeys.v29093,
       maskMove1080)]⟩,
     ⟨(blockIndex 85), (blockIndex 156), mark85, mark156, template473, [
       (EN.Certificate.SharedKeys.v28449, maskMove444), (EN.Certificate.SharedKeys.v29100,
       maskMove1080)]⟩,
     ⟨(blockIndex 85), (blockIndex 157), mark85, mark157, template473, [
       (EN.Certificate.SharedKeys.v28445, maskMove444), (EN.Certificate.SharedKeys.v29096,
       maskMove1080)]⟩,
     ⟨(blockIndex 85), (blockIndex 158), mark85, mark158, template473, [
       (EN.Certificate.SharedKeys.v28444, maskMove444), (EN.Certificate.SharedKeys.v29095,
       maskMove1080)]⟩,
     ⟨(blockIndex 85), (blockIndex 159), mark85, mark159, template473, [
       (EN.Certificate.SharedKeys.v28446, maskMove444), (EN.Certificate.SharedKeys.v29097,
       maskMove1080)]⟩,
     ⟨(blockIndex 85), (blockIndex 160), mark85, mark160, template474, [
       (EN.Certificate.SharedKeys.v28489, maskMove446), (EN.Certificate.SharedKeys.v29149,
       maskMove1082)]⟩,
     ⟨(blockIndex 85), (blockIndex 161), mark85, mark161, template474, [
       (EN.Certificate.SharedKeys.v28497, maskMove446), (EN.Certificate.SharedKeys.v29158,
       maskMove1082)]⟩,
     ⟨(blockIndex 85), (blockIndex 162), mark85, mark162, template474, [
       (EN.Certificate.SharedKeys.v28498, maskMove446), (EN.Certificate.SharedKeys.v29159,
       maskMove1082)]⟩,
     ⟨(blockIndex 85), (blockIndex 163), mark85, mark163, template474, [
       (EN.Certificate.SharedKeys.v28480, maskMove446), (EN.Certificate.SharedKeys.v29139,
       maskMove1082)]⟩,
     ⟨(blockIndex 85), (blockIndex 164), mark85, mark164, template474, [
       (EN.Certificate.SharedKeys.v28504, maskMove446), (EN.Certificate.SharedKeys.v29166,
       maskMove1082)]⟩,
     ⟨(blockIndex 85), (blockIndex 165), mark85, mark165, template474, [
       (EN.Certificate.SharedKeys.v28500, maskMove446), (EN.Certificate.SharedKeys.v29162,
       maskMove1082)]⟩,
     ⟨(blockIndex 85), (blockIndex 166), mark85, mark166, template474, [
       (EN.Certificate.SharedKeys.v28499, maskMove446), (EN.Certificate.SharedKeys.v29161,
       maskMove1082)]⟩,
     ⟨(blockIndex 85), (blockIndex 167), mark85, mark167, template474, [
       (EN.Certificate.SharedKeys.v28501, maskMove446), (EN.Certificate.SharedKeys.v29163,
       maskMove1082)]⟩,
     ⟨(blockIndex 85), (blockIndex 168), mark85, mark168, template475, [
       (EN.Certificate.SharedKeys.v27446, maskMove578), (EN.Certificate.SharedKeys.v28434,
       maskMove1263)]⟩] (by checked_rfl)

end Representatives10592

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives10624


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 169), mark85, mark169, template475, [
      (EN.Certificate.SharedKeys.v27444, maskMove579), (EN.Certificate.SharedKeys.v28433,
      maskMove1263)]⟩,
     ⟨(blockIndex 85), (blockIndex 170), mark85, mark170, template475, [
       (EN.Certificate.SharedKeys.v27445, maskMove578), (EN.Certificate.SharedKeys.v28435,
       maskMove1263)]⟩,
     ⟨(blockIndex 85), (blockIndex 171), mark85, mark171, template475, [
       (EN.Certificate.SharedKeys.v27447, maskMove579), (EN.Certificate.SharedKeys.v28440,
       maskMove1263)]⟩,
     ⟨(blockIndex 85), (blockIndex 172), mark85, mark172, template475, [
       (EN.Certificate.SharedKeys.v27445, maskMove579), (EN.Certificate.SharedKeys.v28437,
       maskMove1263)]⟩,
     ⟨(blockIndex 85), (blockIndex 173), mark85, mark173, template475, [
       (EN.Certificate.SharedKeys.v27448, maskMove579), (EN.Certificate.SharedKeys.v28438,
       maskMove1263)]⟩,
     ⟨(blockIndex 85), (blockIndex 174), mark85, mark174, template476, [
       (EN.Certificate.SharedKeys.v27521, maskMove582), (EN.Certificate.SharedKeys.v28489,
       maskMove1265)]⟩,
     ⟨(blockIndex 85), (blockIndex 175), mark85, mark175, template476, [
       (EN.Certificate.SharedKeys.v27519, maskMove582), (EN.Certificate.SharedKeys.v28488,
       maskMove1265)]⟩,
     ⟨(blockIndex 85), (blockIndex 176), mark85, mark176, template476, [
       (EN.Certificate.SharedKeys.v27520, maskMove582), (EN.Certificate.SharedKeys.v28490,
       maskMove1265)]⟩,
     ⟨(blockIndex 85), (blockIndex 177), mark85, mark177, template476, [
       (EN.Certificate.SharedKeys.v27511, maskMove582), (EN.Certificate.SharedKeys.v28479,
       maskMove1265)]⟩,
     ⟨(blockIndex 85), (blockIndex 178), mark85, mark178, template476, [
       (EN.Certificate.SharedKeys.v27523, maskMove582), (EN.Certificate.SharedKeys.v28495,
       maskMove1265)]⟩,
     ⟨(blockIndex 85), (blockIndex 179), mark85, mark179, template476, [
       (EN.Certificate.SharedKeys.v27524, maskMove582), (EN.Certificate.SharedKeys.v28492,
       maskMove1265)]⟩,
     ⟨(blockIndex 85), (blockIndex 180), mark85, mark180, template476, [
       (EN.Certificate.SharedKeys.v27525, maskMove582), (EN.Certificate.SharedKeys.v28493,
       maskMove1265)]⟩,
     ⟨(blockIndex 85), (blockIndex 181), mark85, mark181, template477, [
       (EN.Certificate.SharedKeys.v29661, maskMove590), (EN.Certificate.SharedKeys.v29734,
       maskMove1271)]⟩,
     ⟨(blockIndex 85), (blockIndex 182), mark85, mark182, template477, [
       (EN.Certificate.SharedKeys.v29660, maskMove590), (EN.Certificate.SharedKeys.v29739,
       maskMove1271)]⟩,
     ⟨(blockIndex 85), (blockIndex 183), mark85, mark183, template477, [
       (EN.Certificate.SharedKeys.v29662, maskMove590), (EN.Certificate.SharedKeys.v29740,
       maskMove1271)]⟩,
     ⟨(blockIndex 85), (blockIndex 184), mark85, mark184, template477, [
       (EN.Certificate.SharedKeys.v29667, maskMove590), (EN.Certificate.SharedKeys.v29743,
       maskMove1271)]⟩,
     ⟨(blockIndex 85), (blockIndex 185), mark85, mark185, template477, [
       (EN.Certificate.SharedKeys.v29664, maskMove590), (EN.Certificate.SharedKeys.v29713,
       maskMove1271)]⟩,
     ⟨(blockIndex 85), (blockIndex 186), mark85, mark186, template477, [
       (EN.Certificate.SharedKeys.v29663, maskMove590), (EN.Certificate.SharedKeys.v29721,
       maskMove1271)]⟩,
     ⟨(blockIndex 85), (blockIndex 187), mark85, mark187, template477, [
       (EN.Certificate.SharedKeys.v29665, maskMove590), (EN.Certificate.SharedKeys.v29728,
       maskMove1271)]⟩,
     ⟨(blockIndex 85), (blockIndex 188), mark85, mark188, template478, [
       (EN.Certificate.SharedKeys.v29683, maskMove595), (EN.Certificate.SharedKeys.v29800,
       maskMove1274)]⟩,
     ⟨(blockIndex 85), (blockIndex 189), mark85, mark189, template478, [
       (EN.Certificate.SharedKeys.v29682, maskMove595), (EN.Certificate.SharedKeys.v29805,
       maskMove1274)]⟩,
     ⟨(blockIndex 85), (blockIndex 190), mark85, mark190, template478, [
       (EN.Certificate.SharedKeys.v29684, maskMove595), (EN.Certificate.SharedKeys.v29806,
       maskMove1274)]⟩,
     ⟨(blockIndex 85), (blockIndex 191), mark85, mark191, template478, [
       (EN.Certificate.SharedKeys.v29678, maskMove595), (EN.Certificate.SharedKeys.v29760,
       maskMove1274)]⟩,
     ⟨(blockIndex 85), (blockIndex 192), mark85, mark192, template478, [
       (EN.Certificate.SharedKeys.v29689, maskMove595), (EN.Certificate.SharedKeys.v29809,
       maskMove1274)]⟩,
     ⟨(blockIndex 85), (blockIndex 193), mark85, mark193, template478, [
       (EN.Certificate.SharedKeys.v29686, maskMove595), (EN.Certificate.SharedKeys.v29779,
       maskMove1274)]⟩,
     ⟨(blockIndex 85), (blockIndex 194), mark85, mark194, template478, [
       (EN.Certificate.SharedKeys.v29685, maskMove595), (EN.Certificate.SharedKeys.v29787,
       maskMove1274)]⟩,
     ⟨(blockIndex 85), (blockIndex 195), mark85, mark195, template478, [
       (EN.Certificate.SharedKeys.v29687, maskMove595), (EN.Certificate.SharedKeys.v29794,
       maskMove1274)]⟩,
     ⟨(blockIndex 85), (blockIndex 196), mark85, mark196, template479, [
       (EN.Certificate.SharedKeys.v27759, maskMove627), (EN.Certificate.SharedKeys.v29083,
       maskMove1309)]⟩,
     ⟨(blockIndex 85), (blockIndex 197), mark85, mark197, template479, [
       (EN.Certificate.SharedKeys.v27757, maskMove627), (EN.Certificate.SharedKeys.v29082,
       maskMove1309)]⟩,
     ⟨(blockIndex 85), (blockIndex 198), mark85, mark198, template479, [
       (EN.Certificate.SharedKeys.v27758, maskMove627), (EN.Certificate.SharedKeys.v29084,
       maskMove1309)]⟩,
     ⟨(blockIndex 85), (blockIndex 199), mark85, mark199, template479, [
       (EN.Certificate.SharedKeys.v27762, maskMove627), (EN.Certificate.SharedKeys.v29090,
       maskMove1309)]⟩,
     ⟨(blockIndex 85), (blockIndex 200), mark85, mark200, template479, [
       (EN.Certificate.SharedKeys.v27760, maskMove627), (EN.Certificate.SharedKeys.v29085,
       maskMove1309)]⟩] (by checked_rfl)

end Representatives10624

namespace Representatives10656


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 201), mark85, mark201, template479, [
      (EN.Certificate.SharedKeys.v27763, maskMove627), (EN.Certificate.SharedKeys.v29087,
      maskMove1309)]⟩,
     ⟨(blockIndex 85), (blockIndex 202), mark85, mark202, template479, [
       (EN.Certificate.SharedKeys.v27764, maskMove627), (EN.Certificate.SharedKeys.v29088,
       maskMove1309)]⟩,
     ⟨(blockIndex 85), (blockIndex 203), mark85, mark203, template480, [
       (EN.Certificate.SharedKeys.v27825, maskMove631), (EN.Certificate.SharedKeys.v29149,
       maskMove1311)]⟩,
     ⟨(blockIndex 85), (blockIndex 204), mark85, mark204, template480, [
       (EN.Certificate.SharedKeys.v27823, maskMove631), (EN.Certificate.SharedKeys.v29148,
       maskMove1311)]⟩,
     ⟨(blockIndex 85), (blockIndex 205), mark85, mark205, template480, [
       (EN.Certificate.SharedKeys.v27824, maskMove631), (EN.Certificate.SharedKeys.v29150,
       maskMove1311)]⟩,
     ⟨(blockIndex 85), (blockIndex 206), mark85, mark206, template480, [
       (EN.Certificate.SharedKeys.v27814, maskMove631), (EN.Certificate.SharedKeys.v29138,
       maskMove1311)]⟩,
     ⟨(blockIndex 85), (blockIndex 207), mark85, mark207, template480, [
       (EN.Certificate.SharedKeys.v27828, maskMove631), (EN.Certificate.SharedKeys.v29156,
       maskMove1311)]⟩,
     ⟨(blockIndex 85), (blockIndex 208), mark85, mark208, template480, [
       (EN.Certificate.SharedKeys.v27826, maskMove631), (EN.Certificate.SharedKeys.v29151,
       maskMove1311)]⟩,
     ⟨(blockIndex 85), (blockIndex 209), mark85, mark209, template480, [
       (EN.Certificate.SharedKeys.v27829, maskMove631), (EN.Certificate.SharedKeys.v29153,
       maskMove1311)]⟩,
     ⟨(blockIndex 85), (blockIndex 210), mark85, mark210, template480, [
       (EN.Certificate.SharedKeys.v27830, maskMove631), (EN.Certificate.SharedKeys.v29154,
       maskMove1311)]⟩,
     ⟨(blockIndex 85), (blockIndex 211), mark85, mark211, template481, [
       (EN.Certificate.SharedKeys.v29734, maskMove639), (EN.Certificate.SharedKeys.v29846,
       maskMove1320)]⟩,
     ⟨(blockIndex 85), (blockIndex 212), mark85, mark212, template481, [
       (EN.Certificate.SharedKeys.v29733, maskMove639), (EN.Certificate.SharedKeys.v29845,
       maskMove1320)]⟩,
     ⟨(blockIndex 85), (blockIndex 213), mark85, mark213, template481, [
       (EN.Certificate.SharedKeys.v29735, maskMove639), (EN.Certificate.SharedKeys.v29847,
       maskMove1320)]⟩,
     ⟨(blockIndex 85), (blockIndex 214), mark85, mark214, template481, [
       (EN.Certificate.SharedKeys.v29737, maskMove639), (EN.Certificate.SharedKeys.v29849,
       maskMove1320)]⟩,
     ⟨(blockIndex 85), (blockIndex 215), mark85, mark215, template481, [
       (EN.Certificate.SharedKeys.v29720, maskMove639), (EN.Certificate.SharedKeys.v29835,
       maskMove1319)]⟩,
     ⟨(blockIndex 85), (blockIndex 216), mark85, mark216, template481, [
       (EN.Certificate.SharedKeys.v29703, maskMove639), (EN.Certificate.SharedKeys.v29825,
       maskMove1320)]⟩,
     ⟨(blockIndex 85), (blockIndex 217), mark85, mark217, template481, [
       (EN.Certificate.SharedKeys.v29712, maskMove639), (EN.Certificate.SharedKeys.v29834,
       maskMove1320)]⟩,
     ⟨(blockIndex 85), (blockIndex 218), mark85, mark218, template481, [
       (EN.Certificate.SharedKeys.v29727, maskMove639), (EN.Certificate.SharedKeys.v29841,
       maskMove1320)]⟩,
     ⟨(blockIndex 85), (blockIndex 219), mark85, mark219, template482, [
       (EN.Certificate.SharedKeys.v29800, maskMove642), (EN.Certificate.SharedKeys.v29892,
       maskMove1323)]⟩,
     ⟨(blockIndex 85), (blockIndex 220), mark85, mark220, template482, [
       (EN.Certificate.SharedKeys.v29799, maskMove642), (EN.Certificate.SharedKeys.v29891,
       maskMove1323)]⟩,
     ⟨(blockIndex 85), (blockIndex 221), mark85, mark221, template482, [
       (EN.Certificate.SharedKeys.v29801, maskMove642), (EN.Certificate.SharedKeys.v29893,
       maskMove1323)]⟩,
     ⟨(blockIndex 85), (blockIndex 222), mark85, mark222, template482, [
       (EN.Certificate.SharedKeys.v29759, maskMove642), (EN.Certificate.SharedKeys.v29862,
       maskMove1323)]⟩,
     ⟨(blockIndex 85), (blockIndex 223), mark85, mark223, template482, [
       (EN.Certificate.SharedKeys.v29803, maskMove642), (EN.Certificate.SharedKeys.v29895,
       maskMove1323)]⟩,
     ⟨(blockIndex 85), (blockIndex 224), mark85, mark224, template482, [
       (EN.Certificate.SharedKeys.v29786, maskMove642), (EN.Certificate.SharedKeys.v29881,
       maskMove1322)]⟩,
     ⟨(blockIndex 85), (blockIndex 225), mark85, mark225, template482, [
       (EN.Certificate.SharedKeys.v29769, maskMove642), (EN.Certificate.SharedKeys.v29871,
       maskMove1323)]⟩,
     ⟨(blockIndex 85), (blockIndex 226), mark85, mark226, template482, [
       (EN.Certificate.SharedKeys.v29778, maskMove642), (EN.Certificate.SharedKeys.v29880,
       maskMove1323)]⟩,
     ⟨(blockIndex 85), (blockIndex 227), mark85, mark227, template482, [
       (EN.Certificate.SharedKeys.v29793, maskMove642), (EN.Certificate.SharedKeys.v29887,
       maskMove1323)]⟩,
     ⟨(blockIndex 86), (blockIndex 86), mark86, mark86, template467, [
       (EN.Certificate.SharedKeys.v18973, maskMove297), (EN.Certificate.SharedKeys.v22898,
       maskMove950)]⟩,
     ⟨(blockIndex 86), (blockIndex 87), mark86, mark87, template467, [
       (EN.Certificate.SharedKeys.v18975, maskMove297), (EN.Certificate.SharedKeys.v22900,
       maskMove950)]⟩,
     ⟨(blockIndex 86), (blockIndex 88), mark86, mark88, template467, [
       (EN.Certificate.SharedKeys.v18974, maskMove298), (EN.Certificate.SharedKeys.v22899,
       maskMove951)]⟩,
     ⟨(blockIndex 86), (blockIndex 89), mark86, mark89, template467, [
       (EN.Certificate.SharedKeys.v18976, maskMove298), (EN.Certificate.SharedKeys.v22902,
       maskMove951)]⟩,
     ⟨(blockIndex 86), (blockIndex 90), mark86, mark90, template468, [
       (EN.Certificate.SharedKeys.v19116, maskMove299), (EN.Certificate.SharedKeys.v22975,
       maskMove952)]⟩] (by checked_rfl)

end Representatives10656

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives10688


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 91), mark86, mark91, template468, [
      (EN.Certificate.SharedKeys.v19101, maskMove299), (EN.Certificate.SharedKeys.v22967,
      maskMove952)]⟩,
     ⟨(blockIndex 86), (blockIndex 92), mark86, mark92, template468, [
       (EN.Certificate.SharedKeys.v19122, maskMove299), (EN.Certificate.SharedKeys.v22982,
       maskMove952)]⟩,
     ⟨(blockIndex 86), (blockIndex 93), mark86, mark93, template468, [
       (EN.Certificate.SharedKeys.v19109, maskMove299), (EN.Certificate.SharedKeys.v22958,
       maskMove952)]⟩,
     ⟨(blockIndex 86), (blockIndex 94), mark86, mark94, template468, [
       (EN.Certificate.SharedKeys.v19125, maskMove299), (EN.Certificate.SharedKeys.v22985,
       maskMove952)]⟩,
     ⟨(blockIndex 86), (blockIndex 95), mark86, mark95, template468, [
       (EN.Certificate.SharedKeys.v19123, maskMove299), (EN.Certificate.SharedKeys.v22983,
       maskMove952)]⟩,
     ⟨(blockIndex 86), (blockIndex 96), mark86, mark96, template468, [
       (EN.Certificate.SharedKeys.v19126, maskMove299), (EN.Certificate.SharedKeys.v22987,
       maskMove952)]⟩,
     ⟨(blockIndex 86), (blockIndex 97), mark86, mark97, template469, [
       (EN.Certificate.SharedKeys.v26071, maskMove302), (EN.Certificate.SharedKeys.v26985,
       maskMove955)]⟩,
     ⟨(blockIndex 86), (blockIndex 98), mark86, mark98, template469, [
       (EN.Certificate.SharedKeys.v26063, maskMove302), (EN.Certificate.SharedKeys.v26985,
       maskMove956)]⟩,
     ⟨(blockIndex 86), (blockIndex 99), mark86, mark99, template469, [
       (EN.Certificate.SharedKeys.v26078, maskMove302), (EN.Certificate.SharedKeys.v26993,
       maskMove956)]⟩,
     ⟨(blockIndex 86), (blockIndex 100), mark86, mark100, template469, [
       (EN.Certificate.SharedKeys.v26081, maskMove302), (EN.Certificate.SharedKeys.v26997,
       maskMove956)]⟩,
     ⟨(blockIndex 86), (blockIndex 101), mark86, mark101, template469, [
       (EN.Certificate.SharedKeys.v26083, maskMove302), (EN.Certificate.SharedKeys.v26995,
       maskMove955)]⟩,
     ⟨(blockIndex 86), (blockIndex 102), mark86, mark102, template469, [
       (EN.Certificate.SharedKeys.v26079, maskMove302), (EN.Certificate.SharedKeys.v26994,
       maskMove956)]⟩,
     ⟨(blockIndex 86), (blockIndex 103), mark86, mark103, template469, [
       (EN.Certificate.SharedKeys.v26082, maskMove302), (EN.Certificate.SharedKeys.v26995,
       maskMove956)]⟩,
     ⟨(blockIndex 86), (blockIndex 104), mark86, mark104, template470, [
       (EN.Certificate.SharedKeys.v26181, maskMove305), (EN.Certificate.SharedKeys.v27023,
       maskMove958)]⟩,
     ⟨(blockIndex 86), (blockIndex 105), mark86, mark105, template470, [
       (EN.Certificate.SharedKeys.v26173, maskMove305), (EN.Certificate.SharedKeys.v27023,
       maskMove959)]⟩,
     ⟨(blockIndex 86), (blockIndex 106), mark86, mark106, template470, [
       (EN.Certificate.SharedKeys.v26188, maskMove305), (EN.Certificate.SharedKeys.v27031,
       maskMove959)]⟩,
     ⟨(blockIndex 86), (blockIndex 107), mark86, mark107, template470, [
       (EN.Certificate.SharedKeys.v26164, maskMove305), (EN.Certificate.SharedKeys.v27016,
       maskMove959)]⟩,
     ⟨(blockIndex 86), (blockIndex 108), mark86, mark108, template470, [
       (EN.Certificate.SharedKeys.v26191, maskMove305), (EN.Certificate.SharedKeys.v27035,
       maskMove959)]⟩,
     ⟨(blockIndex 86), (blockIndex 109), mark86, mark109, template470, [
       (EN.Certificate.SharedKeys.v26193, maskMove305), (EN.Certificate.SharedKeys.v27033,
       maskMove958)]⟩,
     ⟨(blockIndex 86), (blockIndex 110), mark86, mark110, template470, [
       (EN.Certificate.SharedKeys.v26189, maskMove305), (EN.Certificate.SharedKeys.v27032,
       maskMove959)]⟩,
     ⟨(blockIndex 86), (blockIndex 111), mark86, mark111, template470, [
       (EN.Certificate.SharedKeys.v26192, maskMove305), (EN.Certificate.SharedKeys.v27033,
       maskMove959)]⟩,
     ⟨(blockIndex 86), (blockIndex 141), mark86, mark141, template471, [
       (EN.Certificate.SharedKeys.v24857, maskMove438), (EN.Certificate.SharedKeys.v27291,
       maskMove1075)]⟩,
     ⟨(blockIndex 86), (blockIndex 143), mark86, mark143, template471, [
       (EN.Certificate.SharedKeys.v24861, maskMove438), (EN.Certificate.SharedKeys.v27294,
       maskMove1075)]⟩,
     ⟨(blockIndex 86), (blockIndex 144), mark86, mark144, template471, [
       (EN.Certificate.SharedKeys.v24860, maskMove438), (EN.Certificate.SharedKeys.v27293,
       maskMove1075)]⟩,
     ⟨(blockIndex 86), (blockIndex 145), mark86, mark145, template471, [
       (EN.Certificate.SharedKeys.v24863, maskMove438), (EN.Certificate.SharedKeys.v27295,
       maskMove1075)]⟩,
     ⟨(blockIndex 86), (blockIndex 146), mark86, mark146, template472, [
       (EN.Certificate.SharedKeys.v24904, maskMove441), (EN.Certificate.SharedKeys.v27311,
       maskMove1076)]⟩,
     ⟨(blockIndex 86), (blockIndex 147), mark86, mark147, template472, [
       (EN.Certificate.SharedKeys.v24896, maskMove441), (EN.Certificate.SharedKeys.v27311,
       maskMove1077)]⟩,
     ⟨(blockIndex 86), (blockIndex 148), mark86, mark148, template472, [
       (EN.Certificate.SharedKeys.v24903, maskMove441), (EN.Certificate.SharedKeys.v27318,
       maskMove1077)]⟩,
     ⟨(blockIndex 86), (blockIndex 149), mark86, mark149, template472, [
       (EN.Certificate.SharedKeys.v24888, maskMove441), (EN.Certificate.SharedKeys.v27304,
       maskMove1077)]⟩,
     ⟨(blockIndex 86), (blockIndex 150), mark86, mark150, template472, [
       (EN.Certificate.SharedKeys.v24907, maskMove441), (EN.Certificate.SharedKeys.v27322,
       maskMove1077)]⟩,
     ⟨(blockIndex 86), (blockIndex 151), mark86, mark151, template472, [
       (EN.Certificate.SharedKeys.v24905, maskMove441), (EN.Certificate.SharedKeys.v27319,
       maskMove1077)]⟩,
     ⟨(blockIndex 86), (blockIndex 152), mark86, mark152, template472, [
       (EN.Certificate.SharedKeys.v24908, maskMove441), (EN.Certificate.SharedKeys.v27320,
       maskMove1077)]⟩] (by checked_rfl)

end Representatives10688

namespace Representatives10720


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 153), mark86, mark153, template473, [
      (EN.Certificate.SharedKeys.v28435, maskMove444), (EN.Certificate.SharedKeys.v29084,
      maskMove1080)]⟩,
     ⟨(blockIndex 86), (blockIndex 154), mark86, mark154, template473, [
       (EN.Certificate.SharedKeys.v28443, maskMove444), (EN.Certificate.SharedKeys.v29093,
       maskMove1080)]⟩,
     ⟨(blockIndex 86), (blockIndex 155), mark86, mark155, template473, [
       (EN.Certificate.SharedKeys.v28450, maskMove444), (EN.Certificate.SharedKeys.v29101,
       maskMove1080)]⟩,
     ⟨(blockIndex 86), (blockIndex 156), mark86, mark156, template473, [
       (EN.Certificate.SharedKeys.v28456, maskMove444), (EN.Certificate.SharedKeys.v29108,
       maskMove1080)]⟩,
     ⟨(blockIndex 86), (blockIndex 157), mark86, mark157, template473, [
       (EN.Certificate.SharedKeys.v28452, maskMove444), (EN.Certificate.SharedKeys.v29104,
       maskMove1080)]⟩,
     ⟨(blockIndex 86), (blockIndex 158), mark86, mark158, template473, [
       (EN.Certificate.SharedKeys.v28451, maskMove444), (EN.Certificate.SharedKeys.v29103,
       maskMove1080)]⟩,
     ⟨(blockIndex 86), (blockIndex 159), mark86, mark159, template473, [
       (EN.Certificate.SharedKeys.v28453, maskMove444), (EN.Certificate.SharedKeys.v29105,
       maskMove1080)]⟩,
     ⟨(blockIndex 86), (blockIndex 160), mark86, mark160, template474, [
       (EN.Certificate.SharedKeys.v28490, maskMove446), (EN.Certificate.SharedKeys.v29150,
       maskMove1082)]⟩,
     ⟨(blockIndex 86), (blockIndex 161), mark86, mark161, template474, [
       (EN.Certificate.SharedKeys.v28498, maskMove446), (EN.Certificate.SharedKeys.v29159,
       maskMove1082)]⟩,
     ⟨(blockIndex 86), (blockIndex 162), mark86, mark162, template474, [
       (EN.Certificate.SharedKeys.v28505, maskMove446), (EN.Certificate.SharedKeys.v29167,
       maskMove1082)]⟩,
     ⟨(blockIndex 86), (blockIndex 163), mark86, mark163, template474, [
       (EN.Certificate.SharedKeys.v28481, maskMove446), (EN.Certificate.SharedKeys.v29140,
       maskMove1082)]⟩,
     ⟨(blockIndex 86), (blockIndex 164), mark86, mark164, template474, [
       (EN.Certificate.SharedKeys.v28511, maskMove446), (EN.Certificate.SharedKeys.v29174,
       maskMove1082)]⟩,
     ⟨(blockIndex 86), (blockIndex 165), mark86, mark165, template474, [
       (EN.Certificate.SharedKeys.v28507, maskMove446), (EN.Certificate.SharedKeys.v29170,
       maskMove1082)]⟩,
     ⟨(blockIndex 86), (blockIndex 166), mark86, mark166, template474, [
       (EN.Certificate.SharedKeys.v28506, maskMove446), (EN.Certificate.SharedKeys.v29169,
       maskMove1082)]⟩,
     ⟨(blockIndex 86), (blockIndex 167), mark86, mark167, template474, [
       (EN.Certificate.SharedKeys.v28508, maskMove446), (EN.Certificate.SharedKeys.v29171,
       maskMove1082)]⟩,
     ⟨(blockIndex 86), (blockIndex 168), mark86, mark168, template475, [
       (EN.Certificate.SharedKeys.v27450, maskMove578), (EN.Certificate.SharedKeys.v28443,
       maskMove1263)]⟩,
     ⟨(blockIndex 86), (blockIndex 169), mark86, mark169, template475, [
       (EN.Certificate.SharedKeys.v27445, maskMove578), (EN.Certificate.SharedKeys.v28435,
       maskMove1263)]⟩,
     ⟨(blockIndex 86), (blockIndex 170), mark86, mark170, template475, [
       (EN.Certificate.SharedKeys.v27449, maskMove578), (EN.Certificate.SharedKeys.v28450,
       maskMove1263)]⟩,
     ⟨(blockIndex 86), (blockIndex 171), mark86, mark171, template475, [
       (EN.Certificate.SharedKeys.v27452, maskMove578), (EN.Certificate.SharedKeys.v28455,
       maskMove1263)]⟩,
     ⟨(blockIndex 86), (blockIndex 172), mark86, mark172, template475, [
       (EN.Certificate.SharedKeys.v27453, maskMove579), (EN.Certificate.SharedKeys.v28452,
       maskMove1263)]⟩,
     ⟨(blockIndex 86), (blockIndex 173), mark86, mark173, template475, [
       (EN.Certificate.SharedKeys.v27454, maskMove578), (EN.Certificate.SharedKeys.v28453,
       maskMove1263)]⟩,
     ⟨(blockIndex 86), (blockIndex 174), mark86, mark174, template476, [
       (EN.Certificate.SharedKeys.v27528, maskMove582), (EN.Certificate.SharedKeys.v28498,
       maskMove1265)]⟩,
     ⟨(blockIndex 86), (blockIndex 175), mark86, mark175, template476, [
       (EN.Certificate.SharedKeys.v27520, maskMove582), (EN.Certificate.SharedKeys.v28490,
       maskMove1265)]⟩,
     ⟨(blockIndex 86), (blockIndex 176), mark86, mark176, template476, [
       (EN.Certificate.SharedKeys.v27527, maskMove582), (EN.Certificate.SharedKeys.v28505,
       maskMove1265)]⟩,
     ⟨(blockIndex 86), (blockIndex 177), mark86, mark177, template476, [
       (EN.Certificate.SharedKeys.v27512, maskMove582), (EN.Certificate.SharedKeys.v28481,
       maskMove1265)]⟩,
     ⟨(blockIndex 86), (blockIndex 178), mark86, mark178, template476, [
       (EN.Certificate.SharedKeys.v27530, maskMove582), (EN.Certificate.SharedKeys.v28510,
       maskMove1265)]⟩,
     ⟨(blockIndex 86), (blockIndex 179), mark86, mark179, template476, [
       (EN.Certificate.SharedKeys.v27531, maskMove582), (EN.Certificate.SharedKeys.v28507,
       maskMove1265)]⟩,
     ⟨(blockIndex 86), (blockIndex 180), mark86, mark180, template476, [
       (EN.Certificate.SharedKeys.v27532, maskMove582), (EN.Certificate.SharedKeys.v28508,
       maskMove1265)]⟩,
     ⟨(blockIndex 86), (blockIndex 181), mark86, mark181, template477, [
       (EN.Certificate.SharedKeys.v29662, maskMove589), (EN.Certificate.SharedKeys.v29735,
       maskMove1271)]⟩,
     ⟨(blockIndex 86), (blockIndex 182), mark86, mark182, template477, [
       (EN.Certificate.SharedKeys.v29662, maskMove590), (EN.Certificate.SharedKeys.v29740,
       maskMove1271)]⟩,
     ⟨(blockIndex 86), (blockIndex 183), mark86, mark183, template477, [
       (EN.Certificate.SharedKeys.v29669, maskMove590), (EN.Certificate.SharedKeys.v29744,
       maskMove1271)]⟩,
     ⟨(blockIndex 86), (blockIndex 184), mark86, mark184, template477, [
       (EN.Certificate.SharedKeys.v29672, maskMove590), (EN.Certificate.SharedKeys.v29747,
       maskMove1271)]⟩] (by checked_rfl)

end Representatives10720

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives10752


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 185), mark86, mark185, template477, [
      (EN.Certificate.SharedKeys.v29665, maskMove591), (EN.Certificate.SharedKeys.v29714,
      maskMove1271)]⟩,
     ⟨(blockIndex 86), (blockIndex 186), mark86, mark186, template477, [
       (EN.Certificate.SharedKeys.v29665, maskMove592), (EN.Certificate.SharedKeys.v29722,
       maskMove1271)]⟩,
     ⟨(blockIndex 86), (blockIndex 187), mark86, mark187, template477, [
       (EN.Certificate.SharedKeys.v29670, maskMove590), (EN.Certificate.SharedKeys.v29729,
       maskMove1271)]⟩,
     ⟨(blockIndex 86), (blockIndex 188), mark86, mark188, template478, [
       (EN.Certificate.SharedKeys.v29684, maskMove594), (EN.Certificate.SharedKeys.v29801,
       maskMove1274)]⟩,
     ⟨(blockIndex 86), (blockIndex 189), mark86, mark189, template478, [
       (EN.Certificate.SharedKeys.v29684, maskMove595), (EN.Certificate.SharedKeys.v29806,
       maskMove1274)]⟩,
     ⟨(blockIndex 86), (blockIndex 190), mark86, mark190, template478, [
       (EN.Certificate.SharedKeys.v29691, maskMove595), (EN.Certificate.SharedKeys.v29810,
       maskMove1274)]⟩,
     ⟨(blockIndex 86), (blockIndex 191), mark86, mark191, template478, [
       (EN.Certificate.SharedKeys.v29679, maskMove595), (EN.Certificate.SharedKeys.v29761,
       maskMove1274)]⟩,
     ⟨(blockIndex 86), (blockIndex 192), mark86, mark192, template478, [
       (EN.Certificate.SharedKeys.v29694, maskMove595), (EN.Certificate.SharedKeys.v29813,
       maskMove1274)]⟩,
     ⟨(blockIndex 86), (blockIndex 193), mark86, mark193, template478, [
       (EN.Certificate.SharedKeys.v29687, maskMove596), (EN.Certificate.SharedKeys.v29780,
       maskMove1274)]⟩,
     ⟨(blockIndex 86), (blockIndex 194), mark86, mark194, template478, [
       (EN.Certificate.SharedKeys.v29687, maskMove597), (EN.Certificate.SharedKeys.v29788,
       maskMove1274)]⟩,
     ⟨(blockIndex 86), (blockIndex 195), mark86, mark195, template478, [
       (EN.Certificate.SharedKeys.v29692, maskMove595), (EN.Certificate.SharedKeys.v29795,
       maskMove1274)]⟩,
     ⟨(blockIndex 86), (blockIndex 196), mark86, mark196, template479, [
       (EN.Certificate.SharedKeys.v27767, maskMove627), (EN.Certificate.SharedKeys.v29093,
       maskMove1309)]⟩,
     ⟨(blockIndex 86), (blockIndex 197), mark86, mark197, template479, [
       (EN.Certificate.SharedKeys.v27758, maskMove627), (EN.Certificate.SharedKeys.v29084,
       maskMove1309)]⟩,
     ⟨(blockIndex 86), (blockIndex 198), mark86, mark198, template479, [
       (EN.Certificate.SharedKeys.v27766, maskMove627), (EN.Certificate.SharedKeys.v29101,
       maskMove1309)]⟩,
     ⟨(blockIndex 86), (blockIndex 199), mark86, mark199, template479, [
       (EN.Certificate.SharedKeys.v27769, maskMove627), (EN.Certificate.SharedKeys.v29107,
       maskMove1309)]⟩,
     ⟨(blockIndex 86), (blockIndex 200), mark86, mark200, template479, [
       (EN.Certificate.SharedKeys.v27761, maskMove628), (EN.Certificate.SharedKeys.v29102,
       maskMove1309)]⟩,
     ⟨(blockIndex 86), (blockIndex 201), mark86, mark201, template479, [
       (EN.Certificate.SharedKeys.v27770, maskMove627), (EN.Certificate.SharedKeys.v29104,
       maskMove1309)]⟩,
     ⟨(blockIndex 86), (blockIndex 202), mark86, mark202, template479, [
       (EN.Certificate.SharedKeys.v27771, maskMove627), (EN.Certificate.SharedKeys.v29105,
       maskMove1309)]⟩,
     ⟨(blockIndex 86), (blockIndex 203), mark86, mark203, template480, [
       (EN.Certificate.SharedKeys.v27833, maskMove631), (EN.Certificate.SharedKeys.v29159,
       maskMove1311)]⟩,
     ⟨(blockIndex 86), (blockIndex 204), mark86, mark204, template480, [
       (EN.Certificate.SharedKeys.v27824, maskMove631), (EN.Certificate.SharedKeys.v29150,
       maskMove1311)]⟩,
     ⟨(blockIndex 86), (blockIndex 205), mark86, mark205, template480, [
       (EN.Certificate.SharedKeys.v27832, maskMove631), (EN.Certificate.SharedKeys.v29167,
       maskMove1311)]⟩,
     ⟨(blockIndex 86), (blockIndex 206), mark86, mark206, template480, [
       (EN.Certificate.SharedKeys.v27815, maskMove631), (EN.Certificate.SharedKeys.v29140,
       maskMove1311)]⟩,
     ⟨(blockIndex 86), (blockIndex 207), mark86, mark207, template480, [
       (EN.Certificate.SharedKeys.v27836, maskMove631), (EN.Certificate.SharedKeys.v29173,
       maskMove1311)]⟩,
     ⟨(blockIndex 86), (blockIndex 208), mark86, mark208, template480, [
       (EN.Certificate.SharedKeys.v27834, maskMove631), (EN.Certificate.SharedKeys.v29168,
       maskMove1311)]⟩,
     ⟨(blockIndex 86), (blockIndex 209), mark86, mark209, template480, [
       (EN.Certificate.SharedKeys.v27837, maskMove631), (EN.Certificate.SharedKeys.v29170,
       maskMove1311)]⟩,
     ⟨(blockIndex 86), (blockIndex 210), mark86, mark210, template480, [
       (EN.Certificate.SharedKeys.v27838, maskMove631), (EN.Certificate.SharedKeys.v29171,
       maskMove1311)]⟩,
     ⟨(blockIndex 86), (blockIndex 211), mark86, mark211, template481, [
       (EN.Certificate.SharedKeys.v29740, maskMove639), (EN.Certificate.SharedKeys.v29847,
       maskMove1319)]⟩,
     ⟨(blockIndex 86), (blockIndex 212), mark86, mark212, template481, [
       (EN.Certificate.SharedKeys.v29735, maskMove639), (EN.Certificate.SharedKeys.v29847,
       maskMove1320)]⟩,
     ⟨(blockIndex 86), (blockIndex 213), mark86, mark213, template481, [
       (EN.Certificate.SharedKeys.v29744, maskMove639), (EN.Certificate.SharedKeys.v29851,
       maskMove1320)]⟩,
     ⟨(blockIndex 86), (blockIndex 214), mark86, mark214, template481, [
       (EN.Certificate.SharedKeys.v29746, maskMove639), (EN.Certificate.SharedKeys.v29853,
       maskMove1320)]⟩,
     ⟨(blockIndex 86), (blockIndex 215), mark86, mark215, template481, [
       (EN.Certificate.SharedKeys.v29722, maskMove639), (EN.Certificate.SharedKeys.v29836,
       maskMove1319)]⟩,
     ⟨(blockIndex 86), (blockIndex 216), mark86, mark216, template481, [
       (EN.Certificate.SharedKeys.v29705, maskMove639), (EN.Certificate.SharedKeys.v29827,
       maskMove1320)]⟩] (by checked_rfl)

end Representatives10752

namespace Representatives10784


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 217), mark86, mark217, template481, [
      (EN.Certificate.SharedKeys.v29714, maskMove639), (EN.Certificate.SharedKeys.v29836,
      maskMove1320)]⟩,
     ⟨(blockIndex 86), (blockIndex 218), mark86, mark218, template481, [
       (EN.Certificate.SharedKeys.v29729, maskMove639), (EN.Certificate.SharedKeys.v29842,
       maskMove1320)]⟩,
     ⟨(blockIndex 86), (blockIndex 219), mark86, mark219, template482, [
       (EN.Certificate.SharedKeys.v29806, maskMove642), (EN.Certificate.SharedKeys.v29893,
       maskMove1322)]⟩,
     ⟨(blockIndex 86), (blockIndex 220), mark86, mark220, template482, [
       (EN.Certificate.SharedKeys.v29801, maskMove642), (EN.Certificate.SharedKeys.v29893,
       maskMove1323)]⟩,
     ⟨(blockIndex 86), (blockIndex 221), mark86, mark221, template482, [
       (EN.Certificate.SharedKeys.v29810, maskMove642), (EN.Certificate.SharedKeys.v29897,
       maskMove1323)]⟩,
     ⟨(blockIndex 86), (blockIndex 222), mark86, mark222, template482, [
       (EN.Certificate.SharedKeys.v29761, maskMove642), (EN.Certificate.SharedKeys.v29863,
       maskMove1323)]⟩,
     ⟨(blockIndex 86), (blockIndex 223), mark86, mark223, template482, [
       (EN.Certificate.SharedKeys.v29812, maskMove642), (EN.Certificate.SharedKeys.v29899,
       maskMove1323)]⟩,
     ⟨(blockIndex 86), (blockIndex 224), mark86, mark224, template482, [
       (EN.Certificate.SharedKeys.v29788, maskMove642), (EN.Certificate.SharedKeys.v29882,
       maskMove1322)]⟩,
     ⟨(blockIndex 86), (blockIndex 225), mark86, mark225, template482, [
       (EN.Certificate.SharedKeys.v29771, maskMove642), (EN.Certificate.SharedKeys.v29873,
       maskMove1323)]⟩,
     ⟨(blockIndex 86), (blockIndex 226), mark86, mark226, template482, [
       (EN.Certificate.SharedKeys.v29780, maskMove642), (EN.Certificate.SharedKeys.v29882,
       maskMove1323)]⟩,
     ⟨(blockIndex 86), (blockIndex 227), mark86, mark227, template482, [
       (EN.Certificate.SharedKeys.v29795, maskMove642), (EN.Certificate.SharedKeys.v29888,
       maskMove1323)]⟩,
     ⟨(blockIndex 87), (blockIndex 87), mark87, mark87, template467, [
       (EN.Certificate.SharedKeys.v18982, maskMove297), (EN.Certificate.SharedKeys.v22909,
       maskMove950)]⟩,
     ⟨(blockIndex 87), (blockIndex 88), mark87, mark88, template467, [
       (EN.Certificate.SharedKeys.v18979, maskMove298), (EN.Certificate.SharedKeys.v22905,
       maskMove951)]⟩,
     ⟨(blockIndex 87), (blockIndex 89), mark87, mark89, template467, [
       (EN.Certificate.SharedKeys.v18983, maskMove298), (EN.Certificate.SharedKeys.v22911,
       maskMove951)]⟩,
     ⟨(blockIndex 87), (blockIndex 90), mark87, mark90, template468, [
       (EN.Certificate.SharedKeys.v19119, maskMove299), (EN.Certificate.SharedKeys.v22978,
       maskMove952)]⟩,
     ⟨(blockIndex 87), (blockIndex 91), mark87, mark91, template468, [
       (EN.Certificate.SharedKeys.v19104, maskMove299), (EN.Certificate.SharedKeys.v22970,
       maskMove952)]⟩,
     ⟨(blockIndex 87), (blockIndex 92), mark87, mark92, template468, [
       (EN.Certificate.SharedKeys.v19125, maskMove299), (EN.Certificate.SharedKeys.v22985,
       maskMove952)]⟩,
     ⟨(blockIndex 87), (blockIndex 93), mark87, mark93, template468, [
       (EN.Certificate.SharedKeys.v19112, maskMove299), (EN.Certificate.SharedKeys.v22961,
       maskMove952)]⟩,
     ⟨(blockIndex 87), (blockIndex 94), mark87, mark94, template468, [
       (EN.Certificate.SharedKeys.v19137, maskMove299), (EN.Certificate.SharedKeys.v23000,
       maskMove952)]⟩,
     ⟨(blockIndex 87), (blockIndex 95), mark87, mark95, template468, [
       (EN.Certificate.SharedKeys.v19130, maskMove299), (EN.Certificate.SharedKeys.v22991,
       maskMove952)]⟩,
     ⟨(blockIndex 87), (blockIndex 96), mark87, mark96, template468, [
       (EN.Certificate.SharedKeys.v19138, maskMove299), (EN.Certificate.SharedKeys.v23002,
       maskMove952)]⟩,
     ⟨(blockIndex 87), (blockIndex 97), mark87, mark97, template469, [
       (EN.Certificate.SharedKeys.v26074, maskMove302), (EN.Certificate.SharedKeys.v26992,
       maskMove955)]⟩,
     ⟨(blockIndex 87), (blockIndex 98), mark87, mark98, template469, [
       (EN.Certificate.SharedKeys.v26066, maskMove302), (EN.Certificate.SharedKeys.v26991,
       maskMove956)]⟩,
     ⟨(blockIndex 87), (blockIndex 99), mark87, mark99, template469, [
       (EN.Certificate.SharedKeys.v26081, maskMove302), (EN.Certificate.SharedKeys.v26997,
       maskMove956)]⟩,
     ⟨(blockIndex 87), (blockIndex 100), mark87, mark100, template469, [
       (EN.Certificate.SharedKeys.v26096, maskMove302), (EN.Certificate.SharedKeys.v27012,
       maskMove956)]⟩,
     ⟨(blockIndex 87), (blockIndex 101), mark87, mark101, template469, [
       (EN.Certificate.SharedKeys.v26098, maskMove302), (EN.Certificate.SharedKeys.v27009,
       maskMove955)]⟩,
     ⟨(blockIndex 87), (blockIndex 102), mark87, mark102, template469, [
       (EN.Certificate.SharedKeys.v26087, maskMove302), (EN.Certificate.SharedKeys.v27003,
       maskMove956)]⟩,
     ⟨(blockIndex 87), (blockIndex 103), mark87, mark103, template469, [
       (EN.Certificate.SharedKeys.v26097, maskMove302), (EN.Certificate.SharedKeys.v27008,
       maskMove956)]⟩,
     ⟨(blockIndex 87), (blockIndex 104), mark87, mark104, template470, [
       (EN.Certificate.SharedKeys.v26184, maskMove305), (EN.Certificate.SharedKeys.v27030,
       maskMove958)]⟩,
     ⟨(blockIndex 87), (blockIndex 105), mark87, mark105, template470, [
       (EN.Certificate.SharedKeys.v26176, maskMove305), (EN.Certificate.SharedKeys.v27029,
       maskMove959)]⟩,
     ⟨(blockIndex 87), (blockIndex 106), mark87, mark106, template470, [
       (EN.Certificate.SharedKeys.v26191, maskMove305), (EN.Certificate.SharedKeys.v27035,
       maskMove959)]⟩,
     ⟨(blockIndex 87), (blockIndex 107), mark87, mark107, template470, [
       (EN.Certificate.SharedKeys.v26167, maskMove305), (EN.Certificate.SharedKeys.v27020,
       maskMove959)]⟩] (by checked_rfl)

end Representatives10784

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives10816


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 87), (blockIndex 108), mark87, mark108, template470, [
      (EN.Certificate.SharedKeys.v26206, maskMove305), (EN.Certificate.SharedKeys.v27050,
      maskMove959)]⟩,
     ⟨(blockIndex 87), (blockIndex 109), mark87, mark109, template470, [
       (EN.Certificate.SharedKeys.v26208, maskMove305), (EN.Certificate.SharedKeys.v27047,
       maskMove958)]⟩,
     ⟨(blockIndex 87), (blockIndex 110), mark87, mark110, template470, [
       (EN.Certificate.SharedKeys.v26197, maskMove305), (EN.Certificate.SharedKeys.v27041,
       maskMove959)]⟩,
     ⟨(blockIndex 87), (blockIndex 111), mark87, mark111, template470, [
       (EN.Certificate.SharedKeys.v26207, maskMove305), (EN.Certificate.SharedKeys.v27046,
       maskMove959)]⟩,
     ⟨(blockIndex 87), (blockIndex 143), mark87, mark143, template471, [
       (EN.Certificate.SharedKeys.v24864, maskMove440), (EN.Certificate.SharedKeys.v27300,
       maskMove1075)]⟩,
     ⟨(blockIndex 87), (blockIndex 144), mark87, mark144, template471, [
       (EN.Certificate.SharedKeys.v24858, maskMove439), (EN.Certificate.SharedKeys.v27298,
       maskMove1074)]⟩,
     ⟨(blockIndex 87), (blockIndex 145), mark87, mark145, template471, [
       (EN.Certificate.SharedKeys.v24866, maskMove440), (EN.Certificate.SharedKeys.v27301,
       maskMove1074)]⟩,
     ⟨(blockIndex 87), (blockIndex 146), mark87, mark146, template472, [
       (EN.Certificate.SharedKeys.v24913, maskMove441), (EN.Certificate.SharedKeys.v27317,
       maskMove1076)]⟩,
     ⟨(blockIndex 87), (blockIndex 147), mark87, mark147, template472, [
       (EN.Certificate.SharedKeys.v24900, maskMove441), (EN.Certificate.SharedKeys.v27316,
       maskMove1077)]⟩,
     ⟨(blockIndex 87), (blockIndex 148), mark87, mark148, template472, [
       (EN.Certificate.SharedKeys.v24907, maskMove441), (EN.Certificate.SharedKeys.v27322,
       maskMove1077)]⟩,
     ⟨(blockIndex 87), (blockIndex 149), mark87, mark149, template472, [
       (EN.Certificate.SharedKeys.v24892, maskMove441), (EN.Certificate.SharedKeys.v27308,
       maskMove1077)]⟩,
     ⟨(blockIndex 87), (blockIndex 150), mark87, mark150, template472, [
       (EN.Certificate.SharedKeys.v24925, maskMove441), (EN.Certificate.SharedKeys.v27334,
       maskMove1077)]⟩,
     ⟨(blockIndex 87), (blockIndex 151), mark87, mark151, template472, [
       (EN.Certificate.SharedKeys.v24918, maskMove441), (EN.Certificate.SharedKeys.v27327,
       maskMove1077)]⟩,
     ⟨(blockIndex 87), (blockIndex 152), mark87, mark152, template472, [
       (EN.Certificate.SharedKeys.v24926, maskMove441), (EN.Certificate.SharedKeys.v27331,
       maskMove1077)]⟩,
     ⟨(blockIndex 87), (blockIndex 153), mark87, mark153, template473, [
       (EN.Certificate.SharedKeys.v28441, maskMove444), (EN.Certificate.SharedKeys.v29091,
       maskMove1080)]⟩,
     ⟨(blockIndex 87), (blockIndex 154), mark87, mark154, template473, [
       (EN.Certificate.SharedKeys.v28449, maskMove444), (EN.Certificate.SharedKeys.v29100,
       maskMove1080)]⟩,
     ⟨(blockIndex 87), (blockIndex 155), mark87, mark155, template473, [
       (EN.Certificate.SharedKeys.v28456, maskMove444), (EN.Certificate.SharedKeys.v29108,
       maskMove1080)]⟩,
     ⟨(blockIndex 87), (blockIndex 156), mark87, mark156, template473, [
       (EN.Certificate.SharedKeys.v28477, maskMove444), (EN.Certificate.SharedKeys.v29136,
       maskMove1080)]⟩,
     ⟨(blockIndex 87), (blockIndex 157), mark87, mark157, template473, [
       (EN.Certificate.SharedKeys.v28467, maskMove444), (EN.Certificate.SharedKeys.v29126,
       maskMove1080)]⟩,
     ⟨(blockIndex 87), (blockIndex 158), mark87, mark158, template473, [
       (EN.Certificate.SharedKeys.v28462, maskMove444), (EN.Certificate.SharedKeys.v29121,
       maskMove1080)]⟩,
     ⟨(blockIndex 87), (blockIndex 159), mark87, mark159, template473, [
       (EN.Certificate.SharedKeys.v28471, maskMove444), (EN.Certificate.SharedKeys.v29130,
       maskMove1080)]⟩,
     ⟨(blockIndex 87), (blockIndex 160), mark87, mark160, template474, [
       (EN.Certificate.SharedKeys.v28496, maskMove446), (EN.Certificate.SharedKeys.v29157,
       maskMove1082)]⟩,
     ⟨(blockIndex 87), (blockIndex 161), mark87, mark161, template474, [
       (EN.Certificate.SharedKeys.v28504, maskMove446), (EN.Certificate.SharedKeys.v29166,
       maskMove1082)]⟩,
     ⟨(blockIndex 87), (blockIndex 162), mark87, mark162, template474, [
       (EN.Certificate.SharedKeys.v28511, maskMove446), (EN.Certificate.SharedKeys.v29174,
       maskMove1082)]⟩,
     ⟨(blockIndex 87), (blockIndex 163), mark87, mark163, template474, [
       (EN.Certificate.SharedKeys.v28487, maskMove446), (EN.Certificate.SharedKeys.v29147,
       maskMove1082)]⟩,
     ⟨(blockIndex 87), (blockIndex 164), mark87, mark164, template474, [
       (EN.Certificate.SharedKeys.v28532, maskMove446), (EN.Certificate.SharedKeys.v29202,
       maskMove1082)]⟩,
     ⟨(blockIndex 87), (blockIndex 165), mark87, mark165, template474, [
       (EN.Certificate.SharedKeys.v28522, maskMove446), (EN.Certificate.SharedKeys.v29192,
       maskMove1082)]⟩,
     ⟨(blockIndex 87), (blockIndex 166), mark87, mark166, template474, [
       (EN.Certificate.SharedKeys.v28517, maskMove446), (EN.Certificate.SharedKeys.v29187,
       maskMove1082)]⟩,
     ⟨(blockIndex 87), (blockIndex 167), mark87, mark167, template474, [
       (EN.Certificate.SharedKeys.v28526, maskMove446), (EN.Certificate.SharedKeys.v29196,
       maskMove1082)]⟩,
     ⟨(blockIndex 87), (blockIndex 168), mark87, mark168, template475, [
       (EN.Certificate.SharedKeys.v27458, maskMove578), (EN.Certificate.SharedKeys.v28448,
       maskMove1263)]⟩,
     ⟨(blockIndex 87), (blockIndex 169), mark87, mark169, template475, [
       (EN.Certificate.SharedKeys.v27447, maskMove579), (EN.Certificate.SharedKeys.v28440,
       maskMove1263)]⟩,
     ⟨(blockIndex 87), (blockIndex 170), mark87, mark170, template475, [
       (EN.Certificate.SharedKeys.v27452, maskMove578), (EN.Certificate.SharedKeys.v28455,
       maskMove1263)]⟩] (by checked_rfl)

end Representatives10816

namespace Representatives10848


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 87), (blockIndex 171), mark87, mark171, template475, [
      (EN.Certificate.SharedKeys.v27461, maskMove579), (EN.Certificate.SharedKeys.v28475,
      maskMove1263)]⟩,
     ⟨(blockIndex 87), (blockIndex 172), mark87, mark172, template475, [
       (EN.Certificate.SharedKeys.v27451, maskMove579), (EN.Certificate.SharedKeys.v28466,
       maskMove1263)]⟩,
     ⟨(blockIndex 87), (blockIndex 173), mark87, mark173, template475, [
       (EN.Certificate.SharedKeys.v27463, maskMove579), (EN.Certificate.SharedKeys.v28470,
       maskMove1263)]⟩,
     ⟨(blockIndex 87), (blockIndex 174), mark87, mark174, template476, [
       (EN.Certificate.SharedKeys.v27536, maskMove582), (EN.Certificate.SharedKeys.v28503,
       maskMove1265)]⟩,
     ⟨(blockIndex 87), (blockIndex 175), mark87, mark175, template476, [
       (EN.Certificate.SharedKeys.v27523, maskMove582), (EN.Certificate.SharedKeys.v28495,
       maskMove1265)]⟩,
     ⟨(blockIndex 87), (blockIndex 176), mark87, mark176, template476, [
       (EN.Certificate.SharedKeys.v27530, maskMove582), (EN.Certificate.SharedKeys.v28510,
       maskMove1265)]⟩,
     ⟨(blockIndex 87), (blockIndex 177), mark87, mark177, template476, [
       (EN.Certificate.SharedKeys.v27515, maskMove582), (EN.Certificate.SharedKeys.v28486,
       maskMove1265)]⟩,
     ⟨(blockIndex 87), (blockIndex 178), mark87, mark178, template476, [
       (EN.Certificate.SharedKeys.v27545, maskMove582), (EN.Certificate.SharedKeys.v28530,
       maskMove1265)]⟩,
     ⟨(blockIndex 87), (blockIndex 179), mark87, mark179, template476, [
       (EN.Certificate.SharedKeys.v27546, maskMove582), (EN.Certificate.SharedKeys.v28521,
       maskMove1265)]⟩,
     ⟨(blockIndex 87), (blockIndex 180), mark87, mark180, template476, [
       (EN.Certificate.SharedKeys.v27547, maskMove582), (EN.Certificate.SharedKeys.v28525,
       maskMove1265)]⟩,
     ⟨(blockIndex 87), (blockIndex 181), mark87, mark181, template477, [
       (EN.Certificate.SharedKeys.v29668, maskMove589), (EN.Certificate.SharedKeys.v29738,
       maskMove1271)]⟩,
     ⟨(blockIndex 87), (blockIndex 182), mark87, mark182, template477, [
       (EN.Certificate.SharedKeys.v29667, maskMove590), (EN.Certificate.SharedKeys.v29743,
       maskMove1271)]⟩,
     ⟨(blockIndex 87), (blockIndex 183), mark87, mark183, template477, [
       (EN.Certificate.SharedKeys.v29672, maskMove590), (EN.Certificate.SharedKeys.v29747,
       maskMove1271)]⟩,
     ⟨(blockIndex 87), (blockIndex 184), mark87, mark184, template477, [
       (EN.Certificate.SharedKeys.v29675, maskMove590), (EN.Certificate.SharedKeys.v29753,
       maskMove1271)]⟩,
     ⟨(blockIndex 87), (blockIndex 185), mark87, mark185, template477, [
       (EN.Certificate.SharedKeys.v29668, maskMove591), (EN.Certificate.SharedKeys.v29717,
       maskMove1271)]⟩,
     ⟨(blockIndex 87), (blockIndex 186), mark87, mark186, template477, [
       (EN.Certificate.SharedKeys.v29667, maskMove592), (EN.Certificate.SharedKeys.v29725,
       maskMove1271)]⟩,
     ⟨(blockIndex 87), (blockIndex 187), mark87, mark187, template477, [
       (EN.Certificate.SharedKeys.v29672, maskMove592), (EN.Certificate.SharedKeys.v29732,
       maskMove1271)]⟩,
     ⟨(blockIndex 87), (blockIndex 188), mark87, mark188, template478, [
       (EN.Certificate.SharedKeys.v29690, maskMove594), (EN.Certificate.SharedKeys.v29804,
       maskMove1274)]⟩,
     ⟨(blockIndex 87), (blockIndex 189), mark87, mark189, template478, [
       (EN.Certificate.SharedKeys.v29689, maskMove595), (EN.Certificate.SharedKeys.v29809,
       maskMove1274)]⟩,
     ⟨(blockIndex 87), (blockIndex 190), mark87, mark190, template478, [
       (EN.Certificate.SharedKeys.v29694, maskMove595), (EN.Certificate.SharedKeys.v29813,
       maskMove1274)]⟩,
     ⟨(blockIndex 87), (blockIndex 191), mark87, mark191, template478, [
       (EN.Certificate.SharedKeys.v29681, maskMove595), (EN.Certificate.SharedKeys.v29764,
       maskMove1274)]⟩,
     ⟨(blockIndex 87), (blockIndex 192), mark87, mark192, template478, [
       (EN.Certificate.SharedKeys.v29697, maskMove595), (EN.Certificate.SharedKeys.v29819,
       maskMove1274)]⟩,
     ⟨(blockIndex 87), (blockIndex 193), mark87, mark193, template478, [
       (EN.Certificate.SharedKeys.v29690, maskMove596), (EN.Certificate.SharedKeys.v29783,
       maskMove1274)]⟩,
     ⟨(blockIndex 87), (blockIndex 194), mark87, mark194, template478, [
       (EN.Certificate.SharedKeys.v29689, maskMove597), (EN.Certificate.SharedKeys.v29791,
       maskMove1274)]⟩,
     ⟨(blockIndex 87), (blockIndex 195), mark87, mark195, template478, [
       (EN.Certificate.SharedKeys.v29694, maskMove597), (EN.Certificate.SharedKeys.v29798,
       maskMove1274)]⟩,
     ⟨(blockIndex 87), (blockIndex 196), mark87, mark196, template479, [
       (EN.Certificate.SharedKeys.v27774, maskMove627), (EN.Certificate.SharedKeys.v29099,
       maskMove1309)]⟩,
     ⟨(blockIndex 87), (blockIndex 197), mark87, mark197, template479, [
       (EN.Certificate.SharedKeys.v27762, maskMove627), (EN.Certificate.SharedKeys.v29090,
       maskMove1309)]⟩,
     ⟨(blockIndex 87), (blockIndex 198), mark87, mark198, template479, [
       (EN.Certificate.SharedKeys.v27769, maskMove627), (EN.Certificate.SharedKeys.v29107,
       maskMove1309)]⟩,
     ⟨(blockIndex 87), (blockIndex 199), mark87, mark199, template479, [
       (EN.Certificate.SharedKeys.v27773, maskMove628), (EN.Certificate.SharedKeys.v29134,
       maskMove1309)]⟩,
     ⟨(blockIndex 87), (blockIndex 200), mark87, mark200, template479, [
       (EN.Certificate.SharedKeys.v27759, maskMove628), (EN.Certificate.SharedKeys.v29114,
       maskMove1309)]⟩,
     ⟨(blockIndex 87), (blockIndex 201), mark87, mark201, template479, [
       (EN.Certificate.SharedKeys.v27775, maskMove628), (EN.Certificate.SharedKeys.v29125,
       maskMove1309)]⟩,
     ⟨(blockIndex 87), (blockIndex 202), mark87, mark202, template479, [
       (EN.Certificate.SharedKeys.v27777, maskMove628), (EN.Certificate.SharedKeys.v29129,
       maskMove1309)]⟩] (by checked_rfl)

end Representatives10848

end EN.Certificate.ReplayFlagActions.Block313
end
end
end
end
