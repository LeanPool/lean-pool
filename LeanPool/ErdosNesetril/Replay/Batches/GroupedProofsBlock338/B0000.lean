/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block338.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock338FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock338MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock338TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P028

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GroupedProofsBlock338.B0000 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives0000


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 0), mark0, mark0, template0, [
      (EN.Certificate.SharedKeys.v00579, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 1), mark0, mark1, template0, [
       (EN.Certificate.SharedKeys.v00638, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 2), mark0, mark2, template0, [
       (EN.Certificate.SharedKeys.v00544, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 3), mark0, mark3, template0, [
       (EN.Certificate.SharedKeys.v00611, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 4), mark0, mark4, template0, [
       (EN.Certificate.SharedKeys.v00659, maskMove3)]⟩,
     ⟨(blockIndex 0), (blockIndex 5), mark0, mark5, template1, [
       (EN.Certificate.SharedKeys.v00582, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 6), mark0, mark6, template2, [
       (EN.Certificate.SharedKeys.v02043, maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 7), mark0, mark7, template1, [
       (EN.Certificate.SharedKeys.v00641, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 8), mark0, mark8, template2, [
       (EN.Certificate.SharedKeys.v02060, maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 9), mark0, mark9, template2, [
       (EN.Certificate.SharedKeys.v02080, maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 10), mark0, mark10, template1, [
       (EN.Certificate.SharedKeys.v00547, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 11), mark0, mark11, template2, [
       (EN.Certificate.SharedKeys.v02101, maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 12), mark0, mark12, template1, [
       (EN.Certificate.SharedKeys.v00612, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 13), mark0, mark13, template2, [
       (EN.Certificate.SharedKeys.v02122, maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 14), mark0, mark14, template1, [
       (EN.Certificate.SharedKeys.v00660, maskMove3)]⟩,
     ⟨(blockIndex 0), (blockIndex 15), mark0, mark15, template2, [
       (EN.Certificate.SharedKeys.v02143, maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 16), mark0, mark16, template3, [
       (EN.Certificate.SharedKeys.v00598, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 17), mark0, mark17, template4, [
       (EN.Certificate.SharedKeys.v01526, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 18), mark0, mark18, template3, [
       (EN.Certificate.SharedKeys.v00647, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 19), mark0, mark19, template4, [
       (EN.Certificate.SharedKeys.v01584, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 20), mark0, mark20, template3, [
       (EN.Certificate.SharedKeys.v00563, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 21), mark0, mark21, template4, [
       (EN.Certificate.SharedKeys.v01468, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 22), mark0, mark22, template3, [
       (EN.Certificate.SharedKeys.v00624, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 23), mark0, mark23, template4, [
       (EN.Certificate.SharedKeys.v01544, maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 24), mark0, mark24, template4, [
       (EN.Certificate.SharedKeys.v01563, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 25), mark0, mark25, template3, [
       (EN.Certificate.SharedKeys.v00665, maskMove3)]⟩,
     ⟨(blockIndex 0), (blockIndex 26), mark0, mark26, template4, [
       (EN.Certificate.SharedKeys.v01605, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 27), mark0, mark27, template5, [
       (EN.Certificate.SharedKeys.v02795, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 28), mark0, mark28, template5, [
       (EN.Certificate.SharedKeys.v02871, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 29), mark0, mark29, template5, [
       (EN.Certificate.SharedKeys.v02892, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 30), mark0, mark30, template5, [
       (EN.Certificate.SharedKeys.v02810, maskMove9)]⟩,
     ⟨(blockIndex 0), (blockIndex 31), mark0, mark31, template5, [
       (EN.Certificate.SharedKeys.v02829, maskMove8)]⟩] (by checked_rfl)

/-- The checked representative for flag-pair orbit 0. -/
noncomputable def representative0 : VerifiedFlagAction.Representative block root flagsPresent :=
  representativesPart[0]' (by decide +kernel)

end Representatives0000

namespace Representatives0032


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 32), mark0, mark32, template5, [
      (EN.Certificate.SharedKeys.v02850, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 33), mark0, mark33, template5, [
       (EN.Certificate.SharedKeys.v02913, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 34), mark0, mark34, template6, [
       (EN.Certificate.SharedKeys.v00588, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 35), mark0, mark35, template7, [
       (EN.Certificate.SharedKeys.v01663, maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 36), mark0, mark36, template6, [
       (EN.Certificate.SharedKeys.v00647, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 37), mark0, mark37, template7, [
       (EN.Certificate.SharedKeys.v01584, maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 38), mark0, mark38, template6, [
       (EN.Certificate.SharedKeys.v00553, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 39), mark0, mark39, template7, [
       (EN.Certificate.SharedKeys.v01505, maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 40), mark0, mark40, template6, [
       (EN.Certificate.SharedKeys.v00617, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 41), mark0, mark41, template7, [
       (EN.Certificate.SharedKeys.v01681, maskMove11)]⟩,
     ⟨(blockIndex 0), (blockIndex 42), mark0, mark42, template6, [
       (EN.Certificate.SharedKeys.v00667, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 43), mark0, mark43, template7, [
       (EN.Certificate.SharedKeys.v01602, maskMove11)]⟩,
     ⟨(blockIndex 0), (blockIndex 44), mark0, mark44, template7, [
       (EN.Certificate.SharedKeys.v01642, maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 45), mark0, mark45, template8, [
       (EN.Certificate.SharedKeys.v03025, maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 46), mark0, mark46, template8, [
       (EN.Certificate.SharedKeys.v02871, maskMove12)]⟩,
     ⟨(blockIndex 0), (blockIndex 47), mark0, mark47, template8, [
       (EN.Certificate.SharedKeys.v03044, maskMove12)]⟩,
     ⟨(blockIndex 0), (blockIndex 48), mark0, mark48, template8, [
       (EN.Certificate.SharedKeys.v02867, maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 49), mark0, mark49, template8, [
       (EN.Certificate.SharedKeys.v03040, maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 50), mark0, mark50, template8, [
       (EN.Certificate.SharedKeys.v02968, maskMove12)]⟩,
     ⟨(blockIndex 0), (blockIndex 51), mark0, mark51, template8, [
       (EN.Certificate.SharedKeys.v02964, maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 52), mark0, mark52, template9, [
       (EN.Certificate.SharedKeys.v01779, maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 53), mark0, mark53, template9, [
       (EN.Certificate.SharedKeys.v01811, maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 54), mark0, mark54, template9, [
       (EN.Certificate.SharedKeys.v01763, maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 55), mark0, mark55, template9, [
       (EN.Certificate.SharedKeys.v01794, maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 56), mark0, mark56, template9, [
       (EN.Certificate.SharedKeys.v01794, maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 57), mark0, mark57, template9, [
       (EN.Certificate.SharedKeys.v01822, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 58), mark0, mark58, template9, [
       (EN.Certificate.SharedKeys.v01822, maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 59), mark0, mark59, template10, [
       (EN.Certificate.SharedKeys.v03341, maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 60), mark0, mark60, template10, [
       (EN.Certificate.SharedKeys.v03399, maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 61), mark0, mark61, template10, [
       (EN.Certificate.SharedKeys.v03449, maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 62), mark0, mark62, template10, [
       (EN.Certificate.SharedKeys.v03292, maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 63), mark0, mark63, template10, [
       (EN.Certificate.SharedKeys.v03378, maskMove26)]⟩] (by checked_rfl)

end Representatives0032

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives0064


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 64), mark0, mark64, template10, [
      (EN.Certificate.SharedKeys.v03359, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 65), mark0, mark65, template10, [
       (EN.Certificate.SharedKeys.v03428, maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 66), mark0, mark66, template10, [
       (EN.Certificate.SharedKeys.v03412, maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 67), mark0, mark67, template11, [
       (EN.Certificate.SharedKeys.v00580, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 68), mark0, mark68, template12, [
       (EN.Certificate.SharedKeys.v02242, maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 69), mark0, mark69, template11, [
       (EN.Certificate.SharedKeys.v00639, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 70), mark0, mark70, template12, [
       (EN.Certificate.SharedKeys.v02263, maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 71), mark0, mark71, template11, [
       (EN.Certificate.SharedKeys.v00545, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 72), mark0, mark72, template12, [
       (EN.Certificate.SharedKeys.v02221, maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 73), mark0, mark73, template11, [
       (EN.Certificate.SharedKeys.v00614, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 74), mark0, mark74, template12, [
       (EN.Certificate.SharedKeys.v02110, maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 75), mark0, mark75, template11, [
       (EN.Certificate.SharedKeys.v00662, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 76), mark0, mark76, template12, [
       (EN.Certificate.SharedKeys.v02131, maskMove31)]⟩,
     ⟨(blockIndex 0), (blockIndex 77), mark0, mark77, template12, [
       (EN.Certificate.SharedKeys.v02184, maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 78), mark0, mark78, template13, [
       (EN.Certificate.SharedKeys.v03104, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 79), mark0, mark79, template13, [
       (EN.Certificate.SharedKeys.v03121, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 80), mark0, mark80, template13, [
       (EN.Certificate.SharedKeys.v03141, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 81), mark0, mark81, template13, [
       (EN.Certificate.SharedKeys.v03212, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 82), mark0, mark82, template13, [
       (EN.Certificate.SharedKeys.v03157, maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 83), mark0, mark83, template13, [
       (EN.Certificate.SharedKeys.v03170, maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 84), mark0, mark84, template13, [
       (EN.Certificate.SharedKeys.v03191, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 85), mark0, mark85, template14, [
       (EN.Certificate.SharedKeys.v02927, maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 86), mark0, mark86, template14, [
       (EN.Certificate.SharedKeys.v03003, maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 87), mark0, mark87, template14, [
       (EN.Certificate.SharedKeys.v02841, maskMove37)]⟩,
     ⟨(blockIndex 0), (blockIndex 88), mark0, mark88, template14, [
       (EN.Certificate.SharedKeys.v02822, maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 89), mark0, mark89, template14, [
       (EN.Certificate.SharedKeys.v02946, maskMove37)]⟩,
     ⟨(blockIndex 0), (blockIndex 90), mark0, mark90, template14, [
       (EN.Certificate.SharedKeys.v02961, maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 91), mark0, mark91, template14, [
       (EN.Certificate.SharedKeys.v02982, maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 92), mark0, mark92, template15, [
       (EN.Certificate.SharedKeys.v03527, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 93), mark0, mark93, template15, [
       (EN.Certificate.SharedKeys.v03571, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 94), mark0, mark94, template15, [
       (EN.Certificate.SharedKeys.v03571, maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 95), mark0, mark95, template15, [
       (EN.Certificate.SharedKeys.v03551, maskMove42)]⟩] (by checked_rfl)

end Representatives0064

namespace Representatives0096


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 96), mark0, mark96, template15, [
      (EN.Certificate.SharedKeys.v03540, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 97), mark0, mark97, template15, [
       (EN.Certificate.SharedKeys.v03551, maskMove43)]⟩,
     ⟨(blockIndex 0), (blockIndex 98), mark0, mark98, template15, [
       (EN.Certificate.SharedKeys.v03592, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 99), mark0, mark99, template15, [
       (EN.Certificate.SharedKeys.v03592, maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 100), mark0, mark100, template16, [
       (EN.Certificate.SharedKeys.v03056, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 101), mark0, mark101, template16, [
       (EN.Certificate.SharedKeys.v03003, maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 102), mark0, mark102, template16, [
       (EN.Certificate.SharedKeys.v02883, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 103), mark0, mark103, template16, [
       (EN.Certificate.SharedKeys.v03035, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 104), mark0, mark104, template16, [
       (EN.Certificate.SharedKeys.v02906, maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 105), mark0, mark105, template16, [
       (EN.Certificate.SharedKeys.v02980, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 106), mark0, mark106, template16, [
       (EN.Certificate.SharedKeys.v03077, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 107), mark0, mark107, template17, [
       (EN.Certificate.SharedKeys.v03606, maskMove52)]⟩,
     ⟨(blockIndex 0), (blockIndex 108), mark0, mark108, template17, [
       (EN.Certificate.SharedKeys.v03571, maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 109), mark0, mark109, template17, [
       (EN.Certificate.SharedKeys.v03623, maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 110), mark0, mark110, template17, [
       (EN.Certificate.SharedKeys.v03564, maskMove52)]⟩,
     ⟨(blockIndex 0), (blockIndex 111), mark0, mark111, template17, [
       (EN.Certificate.SharedKeys.v03617, maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 112), mark0, mark112, template17, [
       (EN.Certificate.SharedKeys.v03588, maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 113), mark0, mark113, template17, [
       (EN.Certificate.SharedKeys.v03585, maskMove53)]⟩,
     ⟨(blockIndex 0), (blockIndex 114), mark0, mark114, template17, [
       (EN.Certificate.SharedKeys.v03633, maskMove55)]⟩,
     ⟨(blockIndex 0), (blockIndex 115), mark0, mark115, template18, [
       (EN.Certificate.SharedKeys.v03465, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 116), mark0, mark116, template18, [
       (EN.Certificate.SharedKeys.v03481, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 117), mark0, mark117, template18, [
       (EN.Certificate.SharedKeys.v03308, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 118), mark0, mark118, template18, [
       (EN.Certificate.SharedKeys.v03373, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 119), mark0, mark119, template18, [
       (EN.Certificate.SharedKeys.v03373, maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 120), mark0, mark120, template18, [
       (EN.Certificate.SharedKeys.v03423, maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 121), mark0, mark121, template18, [
       (EN.Certificate.SharedKeys.v03423, maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 122), mark0, mark122, template18, [
       (EN.Certificate.SharedKeys.v03493, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 123), mark0, mark123, template19, [
       (EN.Certificate.SharedKeys.v03705, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 124), mark0, mark124, template19, [
       (EN.Certificate.SharedKeys.v03733, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 125), mark0, mark125, template19, [
       (EN.Certificate.SharedKeys.v03733, maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 126), mark0, mark126, template19, [
       (EN.Certificate.SharedKeys.v03668, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 127), mark0, mark127, template19, [
       (EN.Certificate.SharedKeys.v03719, maskMove66)]⟩] (by checked_rfl)

end Representatives0096

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives0128


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 128), mark0, mark128, template19, [
      (EN.Certificate.SharedKeys.v03668, maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 129), mark0, mark129, template19, [
       (EN.Certificate.SharedKeys.v03747, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 130), mark0, mark130, template19, [
       (EN.Certificate.SharedKeys.v03689, maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 131), mark0, mark131, template19, [
       (EN.Certificate.SharedKeys.v03747, maskMove69)]⟩,
     ⟨(blockIndex 0), (blockIndex 132), mark0, mark132, template20, [
       (EN.Certificate.SharedKeys.v00579, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 133), mark0, mark133, template20, [
       (EN.Certificate.SharedKeys.v00638, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 134), mark0, mark134, template20, [
       (EN.Certificate.SharedKeys.v00544, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 135), mark0, mark135, template20, [
       (EN.Certificate.SharedKeys.v00611, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 136), mark0, mark136, template20, [
       (EN.Certificate.SharedKeys.v00659, maskMove3)]⟩,
     ⟨(blockIndex 2), (blockIndex 2), mark2, mark2, template0, [
       (EN.Certificate.SharedKeys.v00525, maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 3), mark2, mark3, template0, [
       (EN.Certificate.SharedKeys.v00541, maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 5), mark2, mark5, template1, [
       (EN.Certificate.SharedKeys.v00547, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 6), mark2, mark6, template2, [
       (EN.Certificate.SharedKeys.v02101, maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 9), mark2, mark9, template2, [
       (EN.Certificate.SharedKeys.v02176, maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 10), mark2, mark10, template1, [
       (EN.Certificate.SharedKeys.v00526, maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 11), mark2, mark11, template2, [
       (EN.Certificate.SharedKeys.v02213, maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 12), mark2, mark12, template1, [
       (EN.Certificate.SharedKeys.v00542, maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 13), mark2, mark13, template2, [
       (EN.Certificate.SharedKeys.v02233, maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 16), mark2, mark16, template3, [
       (EN.Certificate.SharedKeys.v00563, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 17), mark2, mark17, template4, [
       (EN.Certificate.SharedKeys.v01468, maskMove6)]⟩,
     ⟨(blockIndex 2), (blockIndex 18), mark2, mark18, template3, [
       (EN.Certificate.SharedKeys.v00553, maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 19), mark2, mark19, template4, [
       (EN.Certificate.SharedKeys.v01505, maskMove6)]⟩,
     ⟨(blockIndex 2), (blockIndex 20), mark2, mark20, template3, [
       (EN.Certificate.SharedKeys.v00531, maskMove3)]⟩,
     ⟨(blockIndex 2), (blockIndex 21), mark2, mark21, template4, [
       (EN.Certificate.SharedKeys.v01449, maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 22), mark2, mark22, template3, [
       (EN.Certificate.SharedKeys.v00561, maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 23), mark2, mark23, template4, [
       (EN.Certificate.SharedKeys.v01465, maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 24), mark2, mark24, template4, [
       (EN.Certificate.SharedKeys.v01486, maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 25), mark2, mark25, template3, [
       (EN.Certificate.SharedKeys.v00551, maskMove3)]⟩,
     ⟨(blockIndex 2), (blockIndex 26), mark2, mark26, template4, [
       (EN.Certificate.SharedKeys.v01502, maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 27), mark2, mark27, template5, [
       (EN.Certificate.SharedKeys.v02810, maskMove9)]⟩,
     ⟨(blockIndex 2), (blockIndex 28), mark2, mark28, template5, [
       (EN.Certificate.SharedKeys.v02867, maskMove9)]⟩,
     ⟨(blockIndex 2), (blockIndex 29), mark2, mark29, template5, [
       (EN.Certificate.SharedKeys.v02909, maskMove9)]⟩] (by checked_rfl)

end Representatives0128

namespace Representatives0160


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 30), mark2, mark30, template5, [
      (EN.Certificate.SharedKeys.v02791, maskMove9)]⟩,
     ⟨(blockIndex 2), (blockIndex 31), mark2, mark31, template5, [
       (EN.Certificate.SharedKeys.v02846, maskMove9)]⟩,
     ⟨(blockIndex 2), (blockIndex 32), mark2, mark32, template5, [
       (EN.Certificate.SharedKeys.v02825, maskMove9)]⟩,
     ⟨(blockIndex 2), (blockIndex 33), mark2, mark33, template5, [
       (EN.Certificate.SharedKeys.v02888, maskMove9)]⟩,
     ⟨(blockIndex 2), (blockIndex 52), mark2, mark52, template9, [
       (EN.Certificate.SharedKeys.v01763, maskMove14)]⟩,
     ⟨(blockIndex 2), (blockIndex 54), mark2, mark54, template9, [
       (EN.Certificate.SharedKeys.v01752, maskMove23)]⟩,
     ⟨(blockIndex 2), (blockIndex 55), mark2, mark55, template9, [
       (EN.Certificate.SharedKeys.v01760, maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 56), mark2, mark56, template9, [
       (EN.Certificate.SharedKeys.v01760, maskMove23)]⟩,
     ⟨(blockIndex 2), (blockIndex 59), mark2, mark59, template10, [
       (EN.Certificate.SharedKeys.v03292, maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 61), mark2, mark61, template10, [
       (EN.Certificate.SharedKeys.v03326, maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 62), mark2, mark62, template10, [
       (EN.Certificate.SharedKeys.v03277, maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 63), mark2, mark63, template10, [
       (EN.Certificate.SharedKeys.v03310, maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 64), mark2, mark64, template10, [
       (EN.Certificate.SharedKeys.v03289, maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 67), mark2, mark67, template11, [
       (EN.Certificate.SharedKeys.v00545, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 68), mark2, mark68, template12, [
       (EN.Certificate.SharedKeys.v02221, maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 71), mark2, mark71, template11, [
       (EN.Certificate.SharedKeys.v00528, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 72), mark2, mark72, template12, [
       (EN.Certificate.SharedKeys.v02205, maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 73), mark2, mark73, template11, [
       (EN.Certificate.SharedKeys.v00545, maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 74), mark2, mark74, template12, [
       (EN.Certificate.SharedKeys.v02089, maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 77), mark2, mark77, template12, [
       (EN.Certificate.SharedKeys.v02168, maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 78), mark2, mark78, template13, [
       (EN.Certificate.SharedKeys.v03212, maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 80), mark2, mark80, template13, [
       (EN.Certificate.SharedKeys.v03257, maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 81), mark2, mark81, template13, [
       (EN.Certificate.SharedKeys.v03269, maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 82), mark2, mark82, template13, [
       (EN.Certificate.SharedKeys.v03207, maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 84), mark2, mark84, template13, [
       (EN.Certificate.SharedKeys.v03253, maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 85), mark2, mark85, template14, [
       (EN.Certificate.SharedKeys.v02841, maskMove37)]⟩,
     ⟨(blockIndex 2), (blockIndex 86), mark2, mark86, template14, [
       (EN.Certificate.SharedKeys.v02883, maskMove37)]⟩,
     ⟨(blockIndex 2), (blockIndex 87), mark2, mark87, template14, [
       (EN.Certificate.SharedKeys.v02786, maskMove37)]⟩,
     ⟨(blockIndex 2), (blockIndex 88), mark2, mark88, template14, [
       (EN.Certificate.SharedKeys.v02807, maskMove37)]⟩,
     ⟨(blockIndex 2), (blockIndex 89), mark2, mark89, template14, [
       (EN.Certificate.SharedKeys.v02820, maskMove37)]⟩,
     ⟨(blockIndex 2), (blockIndex 90), mark2, mark90, template14, [
       (EN.Certificate.SharedKeys.v02862, maskMove37)]⟩,
     ⟨(blockIndex 2), (blockIndex 91), mark2, mark91, template14, [
       (EN.Certificate.SharedKeys.v02904, maskMove37)]⟩] (by checked_rfl)

end Representatives0160

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives0192


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 92), mark2, mark92, template15, [
      (EN.Certificate.SharedKeys.v03551, maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 93), mark2, mark93, template15, [
       (EN.Certificate.SharedKeys.v03564, maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 94), mark2, mark94, template15, [
       (EN.Certificate.SharedKeys.v03585, maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 95), mark2, mark95, template15, [
       (EN.Certificate.SharedKeys.v03521, maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 96), mark2, mark96, template15, [
       (EN.Certificate.SharedKeys.v03549, maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 97), mark2, mark97, template15, [
       (EN.Certificate.SharedKeys.v03537, maskMove45)]⟩,
     ⟨(blockIndex 2), (blockIndex 98), mark2, mark98, template15, [
       (EN.Certificate.SharedKeys.v03562, maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 99), mark2, mark99, template15, [
       (EN.Certificate.SharedKeys.v03583, maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 115), mark2, mark115, template18, [
       (EN.Certificate.SharedKeys.v03308, maskMove56)]⟩,
     ⟨(blockIndex 2), (blockIndex 117), mark2, mark117, template18, [
       (EN.Certificate.SharedKeys.v03275, maskMove56)]⟩,
     ⟨(blockIndex 2), (blockIndex 118), mark2, mark118, template18, [
       (EN.Certificate.SharedKeys.v03287, maskMove56)]⟩,
     ⟨(blockIndex 2), (blockIndex 119), mark2, mark119, template18, [
       (EN.Certificate.SharedKeys.v03287, maskMove57)]⟩,
     ⟨(blockIndex 2), (blockIndex 122), mark2, mark122, template18, [
       (EN.Certificate.SharedKeys.v03324, maskMove56)]⟩,
     ⟨(blockIndex 2), (blockIndex 123), mark2, mark123, template19, [
       (EN.Certificate.SharedKeys.v03668, maskMove60)]⟩,
     ⟨(blockIndex 2), (blockIndex 125), mark2, mark125, template19, [
       (EN.Certificate.SharedKeys.v03689, maskMove60)]⟩,
     ⟨(blockIndex 2), (blockIndex 126), mark2, mark126, template19, [
       (EN.Certificate.SharedKeys.v03642, maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 127), mark2, mark127, template19, [
       (EN.Certificate.SharedKeys.v03666, maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 128), mark2, mark128, template19, [
       (EN.Certificate.SharedKeys.v03654, maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 131), mark2, mark131, template19, [
       (EN.Certificate.SharedKeys.v03687, maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 132), mark2, mark132, template20, [
       (EN.Certificate.SharedKeys.v00544, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 134), mark2, mark134, template20, [
       (EN.Certificate.SharedKeys.v00525, maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 135), mark2, mark135, template20, [
       (EN.Certificate.SharedKeys.v00541, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 3), mark3, mark3, template0, [
       (EN.Certificate.SharedKeys.v00576, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 4), mark3, mark4, template0, [
       (EN.Certificate.SharedKeys.v00635, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 5), mark3, mark5, template1, [
       (EN.Certificate.SharedKeys.v00612, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 6), mark3, mark6, template2, [
       (EN.Certificate.SharedKeys.v02122, maskMove4)]⟩,
     ⟨(blockIndex 3), (blockIndex 7), mark3, mark7, template1, [
       (EN.Certificate.SharedKeys.v00660, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 8), mark3, mark8, template2, [
       (EN.Certificate.SharedKeys.v02143, maskMove5)]⟩,
     ⟨(blockIndex 3), (blockIndex 9), mark3, mark9, template2, [
       (EN.Certificate.SharedKeys.v02196, maskMove4)]⟩,
     ⟨(blockIndex 3), (blockIndex 10), mark3, mark10, template1, [
       (EN.Certificate.SharedKeys.v00542, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 11), mark3, mark11, template2, [
       (EN.Certificate.SharedKeys.v02233, maskMove4)]⟩,
     ⟨(blockIndex 3), (blockIndex 12), mark3, mark12, template1, [
       (EN.Certificate.SharedKeys.v00577, maskMove2)]⟩] (by checked_rfl)

end Representatives0192

namespace Representatives0224


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 13), mark3, mark13, template2, [
      (EN.Certificate.SharedKeys.v02254, maskMove4)]⟩,
     ⟨(blockIndex 3), (blockIndex 14), mark3, mark14, template1, [
       (EN.Certificate.SharedKeys.v00636, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 15), mark3, mark15, template2, [
       (EN.Certificate.SharedKeys.v02271, maskMove4)]⟩,
     ⟨(blockIndex 3), (blockIndex 16), mark3, mark16, template3, [
       (EN.Certificate.SharedKeys.v00624, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 17), mark3, mark17, template4, [
       (EN.Certificate.SharedKeys.v01544, maskMove7)]⟩,
     ⟨(blockIndex 3), (blockIndex 18), mark3, mark18, template3, [
       (EN.Certificate.SharedKeys.v00667, maskMove1)]⟩,
     ⟨(blockIndex 3), (blockIndex 19), mark3, mark19, template4, [
       (EN.Certificate.SharedKeys.v01602, maskMove7)]⟩,
     ⟨(blockIndex 3), (blockIndex 20), mark3, mark20, template3, [
       (EN.Certificate.SharedKeys.v00561, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 21), mark3, mark21, template4, [
       (EN.Certificate.SharedKeys.v01465, maskMove7)]⟩,
     ⟨(blockIndex 3), (blockIndex 22), mark3, mark22, template3, [
       (EN.Certificate.SharedKeys.v00596, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 23), mark3, mark23, template4, [
       (EN.Certificate.SharedKeys.v01523, maskMove7)]⟩,
     ⟨(blockIndex 3), (blockIndex 24), mark3, mark24, template4, [
       (EN.Certificate.SharedKeys.v01560, maskMove7)]⟩,
     ⟨(blockIndex 3), (blockIndex 25), mark3, mark25, template3, [
       (EN.Certificate.SharedKeys.v00645, maskMove3)]⟩,
     ⟨(blockIndex 3), (blockIndex 26), mark3, mark26, template4, [
       (EN.Certificate.SharedKeys.v01581, maskMove7)]⟩,
     ⟨(blockIndex 3), (blockIndex 27), mark3, mark27, template5, [
       (EN.Certificate.SharedKeys.v02829, maskMove8)]⟩,
     ⟨(blockIndex 3), (blockIndex 28), mark3, mark28, template5, [
       (EN.Certificate.SharedKeys.v02968, maskMove8)]⟩,
     ⟨(blockIndex 3), (blockIndex 29), mark3, mark29, template5, [
       (EN.Certificate.SharedKeys.v02989, maskMove8)]⟩,
     ⟨(blockIndex 3), (blockIndex 30), mark3, mark30, template5, [
       (EN.Certificate.SharedKeys.v02846, maskMove9)]⟩,
     ⟨(blockIndex 3), (blockIndex 31), mark3, mark31, template5, [
       (EN.Certificate.SharedKeys.v02934, maskMove8)]⟩,
     ⟨(blockIndex 3), (blockIndex 32), mark3, mark32, template5, [
       (EN.Certificate.SharedKeys.v02949, maskMove9)]⟩,
     ⟨(blockIndex 3), (blockIndex 33), mark3, mark33, template5, [
       (EN.Certificate.SharedKeys.v03010, maskMove8)]⟩,
     ⟨(blockIndex 3), (blockIndex 34), mark3, mark34, template6, [
       (EN.Certificate.SharedKeys.v00617, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 35), mark3, mark35, template7, [
       (EN.Certificate.SharedKeys.v01681, maskMove11)]⟩,
     ⟨(blockIndex 3), (blockIndex 36), mark3, mark36, template6, [
       (EN.Certificate.SharedKeys.v00665, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 37), mark3, mark37, template7, [
       (EN.Certificate.SharedKeys.v01605, maskMove10)]⟩,
     ⟨(blockIndex 3), (blockIndex 38), mark3, mark38, template6, [
       (EN.Certificate.SharedKeys.v00551, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 39), mark3, mark39, template7, [
       (EN.Certificate.SharedKeys.v01502, maskMove11)]⟩,
     ⟨(blockIndex 3), (blockIndex 40), mark3, mark40, template6, [
       (EN.Certificate.SharedKeys.v00586, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 41), mark3, mark41, template7, [
       (EN.Certificate.SharedKeys.v01660, maskMove11)]⟩,
     ⟨(blockIndex 3), (blockIndex 42), mark3, mark42, template6, [
       (EN.Certificate.SharedKeys.v00645, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 43), mark3, mark43, template7, [
       (EN.Certificate.SharedKeys.v01581, maskMove11)]⟩,
     ⟨(blockIndex 3), (blockIndex 44), mark3, mark44, template7, [
       (EN.Certificate.SharedKeys.v01639, maskMove11)]⟩] (by checked_rfl)

end Representatives0224

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives0256


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 45), mark3, mark45, template8, [
      (EN.Certificate.SharedKeys.v03040, maskMove13)]⟩,
     ⟨(blockIndex 3), (blockIndex 46), mark3, mark46, template8, [
       (EN.Certificate.SharedKeys.v02913, maskMove12)]⟩,
     ⟨(blockIndex 3), (blockIndex 47), mark3, mark47, template8, [
       (EN.Certificate.SharedKeys.v03080, maskMove13)]⟩,
     ⟨(blockIndex 3), (blockIndex 48), mark3, mark48, template8, [
       (EN.Certificate.SharedKeys.v02888, maskMove13)]⟩,
     ⟨(blockIndex 3), (blockIndex 49), mark3, mark49, template8, [
       (EN.Certificate.SharedKeys.v03061, maskMove13)]⟩,
     ⟨(blockIndex 3), (blockIndex 50), mark3, mark50, template8, [
       (EN.Certificate.SharedKeys.v03010, maskMove12)]⟩,
     ⟨(blockIndex 3), (blockIndex 51), mark3, mark51, template8, [
       (EN.Certificate.SharedKeys.v02985, maskMove13)]⟩,
     ⟨(blockIndex 3), (blockIndex 52), mark3, mark52, template9, [
       (EN.Certificate.SharedKeys.v01794, maskMove18)]⟩,
     ⟨(blockIndex 3), (blockIndex 53), mark3, mark53, template9, [
       (EN.Certificate.SharedKeys.v01822, maskMove18)]⟩,
     ⟨(blockIndex 3), (blockIndex 54), mark3, mark54, template9, [
       (EN.Certificate.SharedKeys.v01760, maskMove22)]⟩,
     ⟨(blockIndex 3), (blockIndex 55), mark3, mark55, template9, [
       (EN.Certificate.SharedKeys.v01776, maskMove22)]⟩,
     ⟨(blockIndex 3), (blockIndex 56), mark3, mark56, template9, [
       (EN.Certificate.SharedKeys.v01792, maskMove23)]⟩,
     ⟨(blockIndex 3), (blockIndex 57), mark3, mark57, template9, [
       (EN.Certificate.SharedKeys.v01808, maskMove22)]⟩,
     ⟨(blockIndex 3), (blockIndex 58), mark3, mark58, template9, [
       (EN.Certificate.SharedKeys.v01820, maskMove22)]⟩,
     ⟨(blockIndex 3), (blockIndex 59), mark3, mark59, template10, [
       (EN.Certificate.SharedKeys.v03378, maskMove26)]⟩,
     ⟨(blockIndex 3), (blockIndex 60), mark3, mark60, template10, [
       (EN.Certificate.SharedKeys.v03428, maskMove27)]⟩,
     ⟨(blockIndex 3), (blockIndex 61), mark3, mark61, template10, [
       (EN.Certificate.SharedKeys.v03495, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 62), mark3, mark62, template10, [
       (EN.Certificate.SharedKeys.v03310, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 63), mark3, mark63, template10, [
       (EN.Certificate.SharedKeys.v03467, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 64), mark3, mark64, template10, [
       (EN.Certificate.SharedKeys.v03375, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 65), mark3, mark65, template10, [
       (EN.Certificate.SharedKeys.v03483, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 66), mark3, mark66, template10, [
       (EN.Certificate.SharedKeys.v03425, maskMove29)]⟩,
     ⟨(blockIndex 3), (blockIndex 67), mark3, mark67, template11, [
       (EN.Certificate.SharedKeys.v00614, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 68), mark3, mark68, template12, [
       (EN.Certificate.SharedKeys.v02110, maskMove30)]⟩,
     ⟨(blockIndex 3), (blockIndex 69), mark3, mark69, template11, [
       (EN.Certificate.SharedKeys.v00662, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 70), mark3, mark70, template12, [
       (EN.Certificate.SharedKeys.v02131, maskMove30)]⟩,
     ⟨(blockIndex 3), (blockIndex 71), mark3, mark71, template11, [
       (EN.Certificate.SharedKeys.v00545, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 72), mark3, mark72, template12, [
       (EN.Certificate.SharedKeys.v02089, maskMove30)]⟩,
     ⟨(blockIndex 3), (blockIndex 73), mark3, mark73, template11, [
       (EN.Certificate.SharedKeys.v00580, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 74), mark3, mark74, template12, [
       (EN.Certificate.SharedKeys.v02031, maskMove30)]⟩,
     ⟨(blockIndex 3), (blockIndex 75), mark3, mark75, template11, [
       (EN.Certificate.SharedKeys.v00639, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 76), mark3, mark76, template12, [
       (EN.Certificate.SharedKeys.v02052, maskMove30)]⟩] (by checked_rfl)

end Representatives0256

namespace Representatives0288


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 77), mark3, mark77, template12, [
      (EN.Certificate.SharedKeys.v02068, maskMove30)]⟩,
     ⟨(blockIndex 3), (blockIndex 78), mark3, mark78, template13, [
       (EN.Certificate.SharedKeys.v03157, maskMove34)]⟩,
     ⟨(blockIndex 3), (blockIndex 79), mark3, mark79, template13, [
       (EN.Certificate.SharedKeys.v03170, maskMove34)]⟩,
     ⟨(blockIndex 3), (blockIndex 80), mark3, mark80, template13, [
       (EN.Certificate.SharedKeys.v03186, maskMove34)]⟩,
     ⟨(blockIndex 3), (blockIndex 81), mark3, mark81, template13, [
       (EN.Certificate.SharedKeys.v03207, maskMove34)]⟩,
     ⟨(blockIndex 3), (blockIndex 82), mark3, mark82, template13, [
       (EN.Certificate.SharedKeys.v03099, maskMove34)]⟩,
     ⟨(blockIndex 3), (blockIndex 83), mark3, mark83, template13, [
       (EN.Certificate.SharedKeys.v03117, maskMove34)]⟩,
     ⟨(blockIndex 3), (blockIndex 84), mark3, mark84, template13, [
       (EN.Certificate.SharedKeys.v03136, maskMove34)]⟩,
     ⟨(blockIndex 3), (blockIndex 85), mark3, mark85, template14, [
       (EN.Certificate.SharedKeys.v02822, maskMove36)]⟩,
     ⟨(blockIndex 3), (blockIndex 86), mark3, mark86, template14, [
       (EN.Certificate.SharedKeys.v02906, maskMove36)]⟩,
     ⟨(blockIndex 3), (blockIndex 87), mark3, mark87, template14, [
       (EN.Certificate.SharedKeys.v02807, maskMove37)]⟩,
     ⟨(blockIndex 3), (blockIndex 88), mark3, mark88, template14, [
       (EN.Certificate.SharedKeys.v02788, maskMove36)]⟩,
     ⟨(blockIndex 3), (blockIndex 89), mark3, mark89, template14, [
       (EN.Certificate.SharedKeys.v02843, maskMove36)]⟩,
     ⟨(blockIndex 3), (blockIndex 90), mark3, mark90, template14, [
       (EN.Certificate.SharedKeys.v02864, maskMove36)]⟩,
     ⟨(blockIndex 3), (blockIndex 91), mark3, mark91, template14, [
       (EN.Certificate.SharedKeys.v02885, maskMove36)]⟩,
     ⟨(blockIndex 3), (blockIndex 92), mark3, mark92, template15, [
       (EN.Certificate.SharedKeys.v03540, maskMove40)]⟩,
     ⟨(blockIndex 3), (blockIndex 93), mark3, mark93, template15, [
       (EN.Certificate.SharedKeys.v03588, maskMove40)]⟩,
     ⟨(blockIndex 3), (blockIndex 94), mark3, mark94, template15, [
       (EN.Certificate.SharedKeys.v03588, maskMove41)]⟩,
     ⟨(blockIndex 3), (blockIndex 95), mark3, mark95, template15, [
       (EN.Certificate.SharedKeys.v03549, maskMove44)]⟩,
     ⟨(blockIndex 3), (blockIndex 96), mark3, mark96, template15, [
       (EN.Certificate.SharedKeys.v03524, maskMove40)]⟩,
     ⟨(blockIndex 3), (blockIndex 97), mark3, mark97, template15, [
       (EN.Certificate.SharedKeys.v03549, maskMove45)]⟩,
     ⟨(blockIndex 3), (blockIndex 98), mark3, mark98, template15, [
       (EN.Certificate.SharedKeys.v03567, maskMove40)]⟩,
     ⟨(blockIndex 3), (blockIndex 99), mark3, mark99, template15, [
       (EN.Certificate.SharedKeys.v03567, maskMove41)]⟩,
     ⟨(blockIndex 3), (blockIndex 100), mark3, mark100, template16, [
       (EN.Certificate.SharedKeys.v03035, maskMove47)]⟩,
     ⟨(blockIndex 3), (blockIndex 101), mark3, mark101, template16, [
       (EN.Certificate.SharedKeys.v02961, maskMove46)]⟩,
     ⟨(blockIndex 3), (blockIndex 102), mark3, mark102, template16, [
       (EN.Certificate.SharedKeys.v02862, maskMove47)]⟩,
     ⟨(blockIndex 3), (blockIndex 103), mark3, mark103, template16, [
       (EN.Certificate.SharedKeys.v03022, maskMove47)]⟩,
     ⟨(blockIndex 3), (blockIndex 104), mark3, mark104, template16, [
       (EN.Certificate.SharedKeys.v02864, maskMove46)]⟩,
     ⟨(blockIndex 3), (blockIndex 105), mark3, mark105, template16, [
       (EN.Certificate.SharedKeys.v02959, maskMove47)]⟩,
     ⟨(blockIndex 3), (blockIndex 106), mark3, mark106, template16, [
       (EN.Certificate.SharedKeys.v03037, maskMove46)]⟩,
     ⟨(blockIndex 3), (blockIndex 107), mark3, mark107, template17, [
       (EN.Certificate.SharedKeys.v03617, maskMove54)]⟩,
     ⟨(blockIndex 3), (blockIndex 108), mark3, mark108, template17, [
       (EN.Certificate.SharedKeys.v03592, maskMove48)]⟩] (by checked_rfl)

end Representatives0288

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives0320


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 109), mark3, mark109, template17, [
      (EN.Certificate.SharedKeys.v03633, maskMove54)]⟩,
     ⟨(blockIndex 3), (blockIndex 110), mark3, mark110, template17, [
       (EN.Certificate.SharedKeys.v03562, maskMove54)]⟩,
     ⟨(blockIndex 3), (blockIndex 111), mark3, mark111, template17, [
       (EN.Certificate.SharedKeys.v03604, maskMove54)]⟩,
     ⟨(blockIndex 3), (blockIndex 112), mark3, mark112, template17, [
       (EN.Certificate.SharedKeys.v03567, maskMove50)]⟩,
     ⟨(blockIndex 3), (blockIndex 113), mark3, mark113, template17, [
       (EN.Certificate.SharedKeys.v03583, maskMove55)]⟩,
     ⟨(blockIndex 3), (blockIndex 114), mark3, mark114, template17, [
       (EN.Certificate.SharedKeys.v03620, maskMove50)]⟩,
     ⟨(blockIndex 3), (blockIndex 115), mark3, mark115, template18, [
       (EN.Certificate.SharedKeys.v03373, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 116), mark3, mark116, template18, [
       (EN.Certificate.SharedKeys.v03423, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 117), mark3, mark117, template18, [
       (EN.Certificate.SharedKeys.v03287, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 118), mark3, mark118, template18, [
       (EN.Certificate.SharedKeys.v03336, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 119), mark3, mark119, template18, [
       (EN.Certificate.SharedKeys.v03357, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 120), mark3, mark120, template18, [
       (EN.Certificate.SharedKeys.v03394, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 121), mark3, mark121, template18, [
       (EN.Certificate.SharedKeys.v03410, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 122), mark3, mark122, template18, [
       (EN.Certificate.SharedKeys.v03444, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 123), mark3, mark123, template19, [
       (EN.Certificate.SharedKeys.v03719, maskMove66)]⟩,
     ⟨(blockIndex 3), (blockIndex 124), mark3, mark124, template19, [
       (EN.Certificate.SharedKeys.v03747, maskMove66)]⟩,
     ⟨(blockIndex 3), (blockIndex 125), mark3, mark125, template19, [
       (EN.Certificate.SharedKeys.v03747, maskMove67)]⟩,
     ⟨(blockIndex 3), (blockIndex 126), mark3, mark126, template19, [
       (EN.Certificate.SharedKeys.v03666, maskMove66)]⟩,
     ⟨(blockIndex 3), (blockIndex 127), mark3, mark127, template19, [
       (EN.Certificate.SharedKeys.v03703, maskMove66)]⟩,
     ⟨(blockIndex 3), (blockIndex 128), mark3, mark128, template19, [
       (EN.Certificate.SharedKeys.v03666, maskMove67)]⟩,
     ⟨(blockIndex 3), (blockIndex 129), mark3, mark129, template19, [
       (EN.Certificate.SharedKeys.v03731, maskMove66)]⟩,
     ⟨(blockIndex 3), (blockIndex 130), mark3, mark130, template19, [
       (EN.Certificate.SharedKeys.v03687, maskMove71)]⟩,
     ⟨(blockIndex 3), (blockIndex 131), mark3, mark131, template19, [
       (EN.Certificate.SharedKeys.v03731, maskMove67)]⟩,
     ⟨(blockIndex 3), (blockIndex 132), mark3, mark132, template20, [
       (EN.Certificate.SharedKeys.v00611, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 133), mark3, mark133, template20, [
       (EN.Certificate.SharedKeys.v00659, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 134), mark3, mark134, template20, [
       (EN.Certificate.SharedKeys.v00541, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 135), mark3, mark135, template20, [
       (EN.Certificate.SharedKeys.v00576, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 136), mark3, mark136, template20, [
       (EN.Certificate.SharedKeys.v00635, maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 5), mark5, mark5, template21, [
       (EN.Certificate.SharedKeys.v00584, maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 6), mark5, mark6, template22, [
       (EN.Certificate.SharedKeys.v02048, maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 7), mark5, mark7, template21, [
       (EN.Certificate.SharedKeys.v00643, maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 8), mark5, mark8, template22, [
       (EN.Certificate.SharedKeys.v02064, maskMove4)]⟩] (by checked_rfl)

end Representatives0320

namespace Representatives0352


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 9), mark5, mark9, template22, [
      (EN.Certificate.SharedKeys.v02085, maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 10), mark5, mark10, template21, [
       (EN.Certificate.SharedKeys.v00549, maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 11), mark5, mark11, template22, [
       (EN.Certificate.SharedKeys.v02106, maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 12), mark5, mark12, template21, [
       (EN.Certificate.SharedKeys.v00613, maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 13), mark5, mark13, template22, [
       (EN.Certificate.SharedKeys.v02127, maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 14), mark5, mark14, template21, [
       (EN.Certificate.SharedKeys.v00661, maskMove3)]⟩,
     ⟨(blockIndex 5), (blockIndex 15), mark5, mark15, template22, [
       (EN.Certificate.SharedKeys.v02148, maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 16), mark5, mark16, template23, [
       (EN.Certificate.SharedKeys.v00600, maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 17), mark5, mark17, template24, [
       (EN.Certificate.SharedKeys.v01529, maskMove6)]⟩,
     ⟨(blockIndex 5), (blockIndex 18), mark5, mark18, template23, [
       (EN.Certificate.SharedKeys.v00649, maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 19), mark5, mark19, template24, [
       (EN.Certificate.SharedKeys.v01587, maskMove6)]⟩,
     ⟨(blockIndex 5), (blockIndex 20), mark5, mark20, template23, [
       (EN.Certificate.SharedKeys.v00565, maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 21), mark5, mark21, template24, [
       (EN.Certificate.SharedKeys.v01471, maskMove6)]⟩,
     ⟨(blockIndex 5), (blockIndex 22), mark5, mark22, template23, [
       (EN.Certificate.SharedKeys.v00625, maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 23), mark5, mark23, template24, [
       (EN.Certificate.SharedKeys.v01546, maskMove7)]⟩,
     ⟨(blockIndex 5), (blockIndex 24), mark5, mark24, template24, [
       (EN.Certificate.SharedKeys.v01566, maskMove6)]⟩,
     ⟨(blockIndex 5), (blockIndex 25), mark5, mark25, template23, [
       (EN.Certificate.SharedKeys.v00666, maskMove3)]⟩,
     ⟨(blockIndex 5), (blockIndex 26), mark5, mark26, template24, [
       (EN.Certificate.SharedKeys.v01608, maskMove6)]⟩,
     ⟨(blockIndex 5), (blockIndex 27), mark5, mark27, template25, [
       (EN.Certificate.SharedKeys.v02799, maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 28), mark5, mark28, template25, [
       (EN.Certificate.SharedKeys.v02875, maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 29), mark5, mark29, template25, [
       (EN.Certificate.SharedKeys.v02896, maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 30), mark5, mark30, template25, [
       (EN.Certificate.SharedKeys.v02813, maskMove9)]⟩,
     ⟨(blockIndex 5), (blockIndex 31), mark5, mark31, template25, [
       (EN.Certificate.SharedKeys.v02833, maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 32), mark5, mark32, template25, [
       (EN.Certificate.SharedKeys.v02854, maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 33), mark5, mark33, template25, [
       (EN.Certificate.SharedKeys.v02917, maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 34), mark5, mark34, template26, [
       (EN.Certificate.SharedKeys.v00590, maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 35), mark5, mark35, template27, [
       (EN.Certificate.SharedKeys.v01666, maskMove10)]⟩,
     ⟨(blockIndex 5), (blockIndex 36), mark5, mark36, template26, [
       (EN.Certificate.SharedKeys.v00649, maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 37), mark5, mark37, template27, [
       (EN.Certificate.SharedKeys.v01587, maskMove10)]⟩,
     ⟨(blockIndex 5), (blockIndex 38), mark5, mark38, template26, [
       (EN.Certificate.SharedKeys.v00555, maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 39), mark5, mark39, template27, [
       (EN.Certificate.SharedKeys.v01508, maskMove10)]⟩,
     ⟨(blockIndex 5), (blockIndex 40), mark5, mark40, template26, [
       (EN.Certificate.SharedKeys.v00618, maskMove2)]⟩] (by checked_rfl)

end Representatives0352

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives0384


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 41), mark5, mark41, template27, [
      (EN.Certificate.SharedKeys.v01683, maskMove11)]⟩,
     ⟨(blockIndex 5), (blockIndex 42), mark5, mark42, template26, [
       (EN.Certificate.SharedKeys.v00669, maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 43), mark5, mark43, template27, [
       (EN.Certificate.SharedKeys.v01604, maskMove11)]⟩,
     ⟨(blockIndex 5), (blockIndex 44), mark5, mark44, template27, [
       (EN.Certificate.SharedKeys.v01645, maskMove10)]⟩,
     ⟨(blockIndex 5), (blockIndex 45), mark5, mark45, template28, [
       (EN.Certificate.SharedKeys.v03028, maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 46), mark5, mark46, template28, [
       (EN.Certificate.SharedKeys.v02875, maskMove12)]⟩,
     ⟨(blockIndex 5), (blockIndex 47), mark5, mark47, template28, [
       (EN.Certificate.SharedKeys.v03048, maskMove12)]⟩,
     ⟨(blockIndex 5), (blockIndex 48), mark5, mark48, template28, [
       (EN.Certificate.SharedKeys.v02870, maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 49), mark5, mark49, template28, [
       (EN.Certificate.SharedKeys.v03043, maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 50), mark5, mark50, template28, [
       (EN.Certificate.SharedKeys.v02972, maskMove12)]⟩,
     ⟨(blockIndex 5), (blockIndex 51), mark5, mark51, template28, [
       (EN.Certificate.SharedKeys.v02967, maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 52), mark5, mark52, template29, [
       (EN.Certificate.SharedKeys.v01781, maskMove14)]⟩,
     ⟨(blockIndex 5), (blockIndex 53), mark5, mark53, template29, [
       (EN.Certificate.SharedKeys.v01813, maskMove14)]⟩,
     ⟨(blockIndex 5), (blockIndex 54), mark5, mark54, template29, [
       (EN.Certificate.SharedKeys.v01765, maskMove14)]⟩,
     ⟨(blockIndex 5), (blockIndex 55), mark5, mark55, template29, [
       (EN.Certificate.SharedKeys.v01796, maskMove18)]⟩,
     ⟨(blockIndex 5), (blockIndex 56), mark5, mark56, template29, [
       (EN.Certificate.SharedKeys.v01796, maskMove19)]⟩,
     ⟨(blockIndex 5), (blockIndex 57), mark5, mark57, template29, [
       (EN.Certificate.SharedKeys.v01824, maskMove20)]⟩,
     ⟨(blockIndex 5), (blockIndex 58), mark5, mark58, template29, [
       (EN.Certificate.SharedKeys.v01824, maskMove21)]⟩,
     ⟨(blockIndex 5), (blockIndex 59), mark5, mark59, template30, [
       (EN.Certificate.SharedKeys.v03344, maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 60), mark5, mark60, template30, [
       (EN.Certificate.SharedKeys.v03402, maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 61), mark5, mark61, template30, [
       (EN.Certificate.SharedKeys.v03452, maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 62), mark5, mark62, template30, [
       (EN.Certificate.SharedKeys.v03295, maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 63), mark5, mark63, template30, [
       (EN.Certificate.SharedKeys.v03381, maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 64), mark5, mark64, template30, [
       (EN.Certificate.SharedKeys.v03361, maskMove28)]⟩,
     ⟨(blockIndex 5), (blockIndex 65), mark5, mark65, template30, [
       (EN.Certificate.SharedKeys.v03431, maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 66), mark5, mark66, template30, [
       (EN.Certificate.SharedKeys.v03414, maskMove29)]⟩,
     ⟨(blockIndex 5), (blockIndex 67), mark5, mark67, template31, [
       (EN.Certificate.SharedKeys.v00583, maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 68), mark5, mark68, template32, [
       (EN.Certificate.SharedKeys.v02244, maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 69), mark5, mark69, template31, [
       (EN.Certificate.SharedKeys.v00642, maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 70), mark5, mark70, template32, [
       (EN.Certificate.SharedKeys.v02265, maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 71), mark5, mark71, template31, [
       (EN.Certificate.SharedKeys.v00548, maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 72), mark5, mark72, template32, [
       (EN.Certificate.SharedKeys.v02223, maskMove30)]⟩] (by checked_rfl)

end Representatives0384

namespace Representatives0416


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 73), mark5, mark73, template31, [
      (EN.Certificate.SharedKeys.v00615, maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 74), mark5, mark74, template32, [
       (EN.Certificate.SharedKeys.v02112, maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 75), mark5, mark75, template31, [
       (EN.Certificate.SharedKeys.v00663, maskMove3)]⟩,
     ⟨(blockIndex 5), (blockIndex 76), mark5, mark76, template32, [
       (EN.Certificate.SharedKeys.v02133, maskMove31)]⟩,
     ⟨(blockIndex 5), (blockIndex 77), mark5, mark77, template32, [
       (EN.Certificate.SharedKeys.v02186, maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 78), mark5, mark78, template33, [
       (EN.Certificate.SharedKeys.v03109, maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 79), mark5, mark79, template33, [
       (EN.Certificate.SharedKeys.v03125, maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 80), mark5, mark80, template33, [
       (EN.Certificate.SharedKeys.v03146, maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 81), mark5, mark81, template33, [
       (EN.Certificate.SharedKeys.v03217, maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 82), mark5, mark82, template33, [
       (EN.Certificate.SharedKeys.v03161, maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 83), mark5, mark83, template33, [
       (EN.Certificate.SharedKeys.v03174, maskMove35)]⟩,
     ⟨(blockIndex 5), (blockIndex 84), mark5, mark84, template33, [
       (EN.Certificate.SharedKeys.v03196, maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 85), mark5, mark85, template34, [
       (EN.Certificate.SharedKeys.v02929, maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 86), mark5, mark86, template34, [
       (EN.Certificate.SharedKeys.v03005, maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 87), mark5, mark87, template34, [
       (EN.Certificate.SharedKeys.v02842, maskMove37)]⟩,
     ⟨(blockIndex 5), (blockIndex 88), mark5, mark88, template34, [
       (EN.Certificate.SharedKeys.v02824, maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 89), mark5, mark89, template34, [
       (EN.Certificate.SharedKeys.v02947, maskMove37)]⟩,
     ⟨(blockIndex 5), (blockIndex 90), mark5, mark90, template34, [
       (EN.Certificate.SharedKeys.v02963, maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 91), mark5, mark91, template34, [
       (EN.Certificate.SharedKeys.v02984, maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 92), mark5, mark92, template35, [
       (EN.Certificate.SharedKeys.v03530, maskMove38)]⟩,
     ⟨(blockIndex 5), (blockIndex 93), mark5, mark93, template35, [
       (EN.Certificate.SharedKeys.v03575, maskMove38)]⟩,
     ⟨(blockIndex 5), (blockIndex 94), mark5, mark94, template35, [
       (EN.Certificate.SharedKeys.v03575, maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 95), mark5, mark95, template35, [
       (EN.Certificate.SharedKeys.v03553, maskMove42)]⟩,
     ⟨(blockIndex 5), (blockIndex 96), mark5, mark96, template35, [
       (EN.Certificate.SharedKeys.v03542, maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 97), mark5, mark97, template35, [
       (EN.Certificate.SharedKeys.v03553, maskMove43)]⟩,
     ⟨(blockIndex 5), (blockIndex 98), mark5, mark98, template35, [
       (EN.Certificate.SharedKeys.v03596, maskMove38)]⟩,
     ⟨(blockIndex 5), (blockIndex 99), mark5, mark99, template35, [
       (EN.Certificate.SharedKeys.v03596, maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 100), mark5, mark100, template36, [
       (EN.Certificate.SharedKeys.v03057, maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 101), mark5, mark101, template36, [
       (EN.Certificate.SharedKeys.v03005, maskMove46)]⟩,
     ⟨(blockIndex 5), (blockIndex 102), mark5, mark102, template36, [
       (EN.Certificate.SharedKeys.v02884, maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 103), mark5, mark103, template36, [
       (EN.Certificate.SharedKeys.v03036, maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 104), mark5, mark104, template36, [
       (EN.Certificate.SharedKeys.v02908, maskMove46)]⟩] (by checked_rfl)

end Representatives0416

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives0448


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 105), mark5, mark105, template36, [
      (EN.Certificate.SharedKeys.v02981, maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 106), mark5, mark106, template36, [
       (EN.Certificate.SharedKeys.v03078, maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 107), mark5, mark107, template37, [
       (EN.Certificate.SharedKeys.v03608, maskMove52)]⟩,
     ⟨(blockIndex 5), (blockIndex 108), mark5, mark108, template37, [
       (EN.Certificate.SharedKeys.v03575, maskMove48)]⟩,
     ⟨(blockIndex 5), (blockIndex 109), mark5, mark109, template37, [
       (EN.Certificate.SharedKeys.v03626, maskMove48)]⟩,
     ⟨(blockIndex 5), (blockIndex 110), mark5, mark110, template37, [
       (EN.Certificate.SharedKeys.v03566, maskMove52)]⟩,
     ⟨(blockIndex 5), (blockIndex 111), mark5, mark111, template37, [
       (EN.Certificate.SharedKeys.v03618, maskMove54)]⟩,
     ⟨(blockIndex 5), (blockIndex 112), mark5, mark112, template37, [
       (EN.Certificate.SharedKeys.v03591, maskMove50)]⟩,
     ⟨(blockIndex 5), (blockIndex 113), mark5, mark113, template37, [
       (EN.Certificate.SharedKeys.v03587, maskMove53)]⟩,
     ⟨(blockIndex 5), (blockIndex 114), mark5, mark114, template37, [
       (EN.Certificate.SharedKeys.v03634, maskMove55)]⟩,
     ⟨(blockIndex 5), (blockIndex 115), mark5, mark115, template38, [
       (EN.Certificate.SharedKeys.v03466, maskMove56)]⟩,
     ⟨(blockIndex 5), (blockIndex 116), mark5, mark116, template38, [
       (EN.Certificate.SharedKeys.v03482, maskMove56)]⟩,
     ⟨(blockIndex 5), (blockIndex 117), mark5, mark117, template38, [
       (EN.Certificate.SharedKeys.v03309, maskMove56)]⟩,
     ⟨(blockIndex 5), (blockIndex 118), mark5, mark118, template38, [
       (EN.Certificate.SharedKeys.v03374, maskMove56)]⟩,
     ⟨(blockIndex 5), (blockIndex 119), mark5, mark119, template38, [
       (EN.Certificate.SharedKeys.v03374, maskMove57)]⟩,
     ⟨(blockIndex 5), (blockIndex 120), mark5, mark120, template38, [
       (EN.Certificate.SharedKeys.v03424, maskMove58)]⟩,
     ⟨(blockIndex 5), (blockIndex 121), mark5, mark121, template38, [
       (EN.Certificate.SharedKeys.v03424, maskMove59)]⟩,
     ⟨(blockIndex 5), (blockIndex 122), mark5, mark122, template38, [
       (EN.Certificate.SharedKeys.v03494, maskMove56)]⟩,
     ⟨(blockIndex 5), (blockIndex 123), mark5, mark123, template39, [
       (EN.Certificate.SharedKeys.v03707, maskMove60)]⟩,
     ⟨(blockIndex 5), (blockIndex 124), mark5, mark124, template39, [
       (EN.Certificate.SharedKeys.v03735, maskMove60)]⟩,
     ⟨(blockIndex 5), (blockIndex 125), mark5, mark125, template39, [
       (EN.Certificate.SharedKeys.v03735, maskMove61)]⟩,
     ⟨(blockIndex 5), (blockIndex 126), mark5, mark126, template39, [
       (EN.Certificate.SharedKeys.v03670, maskMove60)]⟩,
     ⟨(blockIndex 5), (blockIndex 127), mark5, mark127, template39, [
       (EN.Certificate.SharedKeys.v03720, maskMove66)]⟩,
     ⟨(blockIndex 5), (blockIndex 128), mark5, mark128, template39, [
       (EN.Certificate.SharedKeys.v03670, maskMove61)]⟩,
     ⟨(blockIndex 5), (blockIndex 129), mark5, mark129, template39, [
       (EN.Certificate.SharedKeys.v03748, maskMove68)]⟩,
     ⟨(blockIndex 5), (blockIndex 130), mark5, mark130, template39, [
       (EN.Certificate.SharedKeys.v03691, maskMove65)]⟩,
     ⟨(blockIndex 5), (blockIndex 131), mark5, mark131, template39, [
       (EN.Certificate.SharedKeys.v03748, maskMove69)]⟩,
     ⟨(blockIndex 5), (blockIndex 132), mark5, mark132, template40, [
       (EN.Certificate.SharedKeys.v00582, maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 133), mark5, mark133, template40, [
       (EN.Certificate.SharedKeys.v00641, maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 134), mark5, mark134, template40, [
       (EN.Certificate.SharedKeys.v00547, maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 135), mark5, mark135, template40, [
       (EN.Certificate.SharedKeys.v00612, maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 136), mark5, mark136, template40, [
       (EN.Certificate.SharedKeys.v00660, maskMove3)]⟩] (by checked_rfl)

end Representatives0448

namespace Representatives0480


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 6), mark6, mark6, template41, [
      (EN.Certificate.SharedKeys.v04565, maskMove72), (EN.Certificate.SharedKeys.v12377,
      maskMove340)]⟩,
     ⟨(blockIndex 6), (blockIndex 8), mark6, mark8, template41, [
       (EN.Certificate.SharedKeys.v04570, maskMove72), (EN.Certificate.SharedKeys.v12382,
       maskMove340)]⟩,
     ⟨(blockIndex 6), (blockIndex 9), mark6, mark9, template41, [
       (EN.Certificate.SharedKeys.v04577, maskMove73), (EN.Certificate.SharedKeys.v12347,
       maskMove341)]⟩,
     ⟨(blockIndex 6), (blockIndex 10), mark6, mark10, template42, [
       (EN.Certificate.SharedKeys.v02106, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 11), mark6, mark11, template41, [
       (EN.Certificate.SharedKeys.v04583, maskMove72), (EN.Certificate.SharedKeys.v12394,
       maskMove340)]⟩,
     ⟨(blockIndex 6), (blockIndex 12), mark6, mark12, template42, [
       (EN.Certificate.SharedKeys.v02127, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 13), mark6, mark13, template41, [
       (EN.Certificate.SharedKeys.v04589, maskMove72), (EN.Certificate.SharedKeys.v12400,
       maskMove340)]⟩,
     ⟨(blockIndex 6), (blockIndex 14), mark6, mark14, template42, [
       (EN.Certificate.SharedKeys.v02148, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 15), mark6, mark15, template41, [
       (EN.Certificate.SharedKeys.v04595, maskMove72), (EN.Certificate.SharedKeys.v12406,
       maskMove340)]⟩,
     ⟨(blockIndex 6), (blockIndex 16), mark6, mark16, template43, [
       (EN.Certificate.SharedKeys.v02047, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 17), mark6, mark17, template44, [
       (EN.Certificate.SharedKeys.v05218, maskMove74), (EN.Certificate.SharedKeys.v09858,
       maskMove342)]⟩,
     ⟨(blockIndex 6), (blockIndex 18), mark6, mark18, template43, [
       (EN.Certificate.SharedKeys.v02063, maskMove5)]⟩,
     ⟨(blockIndex 6), (blockIndex 19), mark6, mark19, template44, [
       (EN.Certificate.SharedKeys.v05246, maskMove74), (EN.Certificate.SharedKeys.v09879,
       maskMove342)]⟩,
     ⟨(blockIndex 6), (blockIndex 20), mark6, mark20, template43, [
       (EN.Certificate.SharedKeys.v02105, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 21), mark6, mark21, template44, [
       (EN.Certificate.SharedKeys.v05225, maskMove74), (EN.Certificate.SharedKeys.v09809,
       maskMove342)]⟩,
     ⟨(blockIndex 6), (blockIndex 22), mark6, mark22, template43, [
       (EN.Certificate.SharedKeys.v02126, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 23), mark6, mark23, template44, [
       (EN.Certificate.SharedKeys.v05232, maskMove74), (EN.Certificate.SharedKeys.v09872,
       maskMove342)]⟩,
     ⟨(blockIndex 6), (blockIndex 24), mark6, mark24, template44, [
       (EN.Certificate.SharedKeys.v05239, maskMove74), (EN.Certificate.SharedKeys.v09865,
       maskMove342)]⟩,
     ⟨(blockIndex 6), (blockIndex 25), mark6, mark25, template43, [
       (EN.Certificate.SharedKeys.v02147, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 26), mark6, mark26, template44, [
       (EN.Certificate.SharedKeys.v05260, maskMove74), (EN.Certificate.SharedKeys.v09886,
       maskMove342)]⟩,
     ⟨(blockIndex 6), (blockIndex 27), mark6, mark27, template45, [
       (EN.Certificate.SharedKeys.v06409, maskMove75), (EN.Certificate.SharedKeys.v12649,
       maskMove344)]⟩,
     ⟨(blockIndex 6), (blockIndex 28), mark6, mark28, template45, [
       (EN.Certificate.SharedKeys.v06416, maskMove75), (EN.Certificate.SharedKeys.v12656,
       maskMove343)]⟩,
     ⟨(blockIndex 6), (blockIndex 29), mark6, mark29, template45, [
       (EN.Certificate.SharedKeys.v06423, maskMove75), (EN.Certificate.SharedKeys.v12599,
       maskMove343)]⟩,
     ⟨(blockIndex 6), (blockIndex 30), mark6, mark30, template45, [
       (EN.Certificate.SharedKeys.v06437, maskMove75), (EN.Certificate.SharedKeys.v12597,
       maskMove344)]⟩,
     ⟨(blockIndex 6), (blockIndex 31), mark6, mark31, template45, [
       (EN.Certificate.SharedKeys.v06444, maskMove75), (EN.Certificate.SharedKeys.v12661,
       maskMove344)]⟩,
     ⟨(blockIndex 6), (blockIndex 32), mark6, mark32, template45, [
       (EN.Certificate.SharedKeys.v06451, maskMove75), (EN.Certificate.SharedKeys.v12654,
       maskMove344)]⟩,
     ⟨(blockIndex 6), (blockIndex 33), mark6, mark33, template45, [
       (EN.Certificate.SharedKeys.v06458, maskMove75), (EN.Certificate.SharedKeys.v12668,
       maskMove344)]⟩,
     ⟨(blockIndex 6), (blockIndex 34), mark6, mark34, template46, [
       (EN.Certificate.SharedKeys.v02046, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 35), mark6, mark35, template47, [
       (EN.Certificate.SharedKeys.v05372, maskMove84), (EN.Certificate.SharedKeys.v09984,
       maskMove353)]⟩,
     ⟨(blockIndex 6), (blockIndex 36), mark6, mark36, template46, [
       (EN.Certificate.SharedKeys.v02063, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 37), mark6, mark37, template47, [
       (EN.Certificate.SharedKeys.v05246, maskMove84), (EN.Certificate.SharedKeys.v09879,
       maskMove353)]⟩,
     ⟨(blockIndex 6), (blockIndex 38), mark6, mark38, template46, [
       (EN.Certificate.SharedKeys.v02104, maskMove4)]⟩] (by checked_rfl)

end Representatives0480

end EN.Certificate.ReplayFlagActions.Block338
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives0512


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 39), mark6, mark39, template47, [
      (EN.Certificate.SharedKeys.v05288, maskMove84), (EN.Certificate.SharedKeys.v09830,
      maskMove353)]⟩,
     ⟨(blockIndex 6), (blockIndex 40), mark6, mark40, template46, [
       (EN.Certificate.SharedKeys.v02125, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 41), mark6, mark41, template47, [
       (EN.Certificate.SharedKeys.v05386, maskMove84), (EN.Certificate.SharedKeys.v09991,
       maskMove353)]⟩,
     ⟨(blockIndex 6), (blockIndex 42), mark6, mark42, template46, [
       (EN.Certificate.SharedKeys.v02146, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 43), mark6, mark43, template47, [
       (EN.Certificate.SharedKeys.v05323, maskMove84), (EN.Certificate.SharedKeys.v09956,
       maskMove353)]⟩,
     ⟨(blockIndex 6), (blockIndex 44), mark6, mark44, template47, [
       (EN.Certificate.SharedKeys.v05351, maskMove84), (EN.Certificate.SharedKeys.v09921,
       maskMove353)]⟩,
     ⟨(blockIndex 6), (blockIndex 45), mark6, mark45, template48, [
       (EN.Certificate.SharedKeys.v06465, maskMove85), (EN.Certificate.SharedKeys.v12677,
       maskMove354)]⟩,
     ⟨(blockIndex 6), (blockIndex 46), mark6, mark46, template48, [
       (EN.Certificate.SharedKeys.v06416, maskMove85), (EN.Certificate.SharedKeys.v12656,
       maskMove354)]⟩,
     ⟨(blockIndex 6), (blockIndex 47), mark6, mark47, template48, [
       (EN.Certificate.SharedKeys.v06472, maskMove85), (EN.Certificate.SharedKeys.v12606,
       maskMove354)]⟩,
     ⟨(blockIndex 6), (blockIndex 48), mark6, mark48, template48, [
       (EN.Certificate.SharedKeys.v06486, maskMove85), (EN.Certificate.SharedKeys.v12618,
       maskMove355)]⟩,
     ⟨(blockIndex 6), (blockIndex 49), mark6, mark49, template48, [
       (EN.Certificate.SharedKeys.v06507, maskMove85), (EN.Certificate.SharedKeys.v12709,
       maskMove354)]⟩,
     ⟨(blockIndex 6), (blockIndex 50), mark6, mark50, template48, [
       (EN.Certificate.SharedKeys.v06493, maskMove85), (EN.Certificate.SharedKeys.v12702,
       maskMove354)]⟩,
     ⟨(blockIndex 6), (blockIndex 51), mark6, mark51, template48, [
       (EN.Certificate.SharedKeys.v06500, maskMove85), (EN.Certificate.SharedKeys.v12688,
       maskMove355)]⟩,
     ⟨(blockIndex 6), (blockIndex 52), mark6, mark52, template49, [
       (EN.Certificate.SharedKeys.v07500, maskMove97), (EN.Certificate.SharedKeys.v10998,
       maskMove363)]⟩,
     ⟨(blockIndex 6), (blockIndex 53), mark6, mark53, template49, [
       (EN.Certificate.SharedKeys.v07513, maskMove97), (EN.Certificate.SharedKeys.v11018,
       maskMove363)]⟩,
     ⟨(blockIndex 6), (blockIndex 54), mark6, mark54, template49, [
       (EN.Certificate.SharedKeys.v07482, maskMove97), (EN.Certificate.SharedKeys.v10979,
       maskMove363)]⟩,
     ⟨(blockIndex 6), (blockIndex 55), mark6, mark55, template49, [
       (EN.Certificate.SharedKeys.v07507, maskMove97), (EN.Certificate.SharedKeys.v11011,
       maskMove363)]⟩,
     ⟨(blockIndex 6), (blockIndex 56), mark6, mark56, template49, [
       (EN.Certificate.SharedKeys.v07507, maskMove98), (EN.Certificate.SharedKeys.v11004,
       maskMove365)]⟩,
     ⟨(blockIndex 6), (blockIndex 57), mark6, mark57, template49, [
       (EN.Certificate.SharedKeys.v07519, maskMove97), (EN.Certificate.SharedKeys.v11029,
       maskMove363)]⟩,
     ⟨(blockIndex 6), (blockIndex 58), mark6, mark58, template49, [
       (EN.Certificate.SharedKeys.v07519, maskMove98), (EN.Certificate.SharedKeys.v11023,
       maskMove366)]⟩,
     ⟨(blockIndex 6), (blockIndex 59), mark6, mark59, template50, [
       (EN.Certificate.SharedKeys.v08914, maskMove100), (EN.Certificate.SharedKeys.v13419,
       maskMove369)]⟩,
     ⟨(blockIndex 6), (blockIndex 60), mark6, mark60, template50, [
       (EN.Certificate.SharedKeys.v08920, maskMove100), (EN.Certificate.SharedKeys.v13425,
       maskMove367)]⟩,
     ⟨(blockIndex 6), (blockIndex 61), mark6, mark61, template50, [
       (EN.Certificate.SharedKeys.v08927, maskMove100), (EN.Certificate.SharedKeys.v13400,
       maskMove367)]⟩,
     ⟨(blockIndex 6), (blockIndex 62), mark6, mark62, template50, [
       (EN.Certificate.SharedKeys.v08941, maskMove100), (EN.Certificate.SharedKeys.v13398,
       maskMove369)]⟩,
     ⟨(blockIndex 6), (blockIndex 63), mark6, mark63, template50, [
       (EN.Certificate.SharedKeys.v08955, maskMove100), (EN.Certificate.SharedKeys.v13430,
       maskMove369)]⟩,
     ⟨(blockIndex 6), (blockIndex 64), mark6, mark64, template50, [
       (EN.Certificate.SharedKeys.v08948, maskMove100), (EN.Certificate.SharedKeys.v13423,
       maskMove371)]⟩,
     ⟨(blockIndex 6), (blockIndex 65), mark6, mark65, template50, [
       (EN.Certificate.SharedKeys.v08969, maskMove100), (EN.Certificate.SharedKeys.v13440,
       maskMove369)]⟩,
     ⟨(blockIndex 6), (blockIndex 66), mark6, mark66, template50, [
       (EN.Certificate.SharedKeys.v08962, maskMove100), (EN.Certificate.SharedKeys.v13435,
       maskMove372)]⟩,
     ⟨(blockIndex 6), (blockIndex 67), mark6, mark67, template51, [
       (EN.Certificate.SharedKeys.v02045, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 68), mark6, mark68, template52, [
       (EN.Certificate.SharedKeys.v05827, maskMove134), (EN.Certificate.SharedKeys.v12752,
       maskMove400)]⟩,
     ⟨(blockIndex 6), (blockIndex 69), mark6, mark69, template51, [
       (EN.Certificate.SharedKeys.v02062, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 70), mark6, mark70, template52, [
       (EN.Certificate.SharedKeys.v05833, maskMove134), (EN.Certificate.SharedKeys.v12758,
       maskMove400)]⟩] (by checked_rfl)

end Representatives0512

namespace Representatives0544


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 71), mark6, mark71, template51, [
      (EN.Certificate.SharedKeys.v02103, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 72), mark6, mark72, template52, [
       (EN.Certificate.SharedKeys.v05863, maskMove134), (EN.Certificate.SharedKeys.v12795,
       maskMove400)]⟩,
     ⟨(blockIndex 6), (blockIndex 73), mark6, mark73, template51, [
       (EN.Certificate.SharedKeys.v02124, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 74), mark6, mark74, template52, [
       (EN.Certificate.SharedKeys.v05845, maskMove135), (EN.Certificate.SharedKeys.v12784,
       maskMove401)]⟩,
     ⟨(blockIndex 6), (blockIndex 75), mark6, mark75, template51, [
       (EN.Certificate.SharedKeys.v02145, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 76), mark6, mark76, template52, [
       (EN.Certificate.SharedKeys.v05849, maskMove136), (EN.Certificate.SharedKeys.v12788,
       maskMove402)]⟩,
     ⟨(blockIndex 6), (blockIndex 77), mark6, mark77, template52, [
       (EN.Certificate.SharedKeys.v05856, maskMove134), (EN.Certificate.SharedKeys.v12772,
       maskMove400)]⟩,
     ⟨(blockIndex 6), (blockIndex 78), mark6, mark78, template53, [
       (EN.Certificate.SharedKeys.v06661, maskMove137), (EN.Certificate.SharedKeys.v12880,
       maskMove403)]⟩,
     ⟨(blockIndex 6), (blockIndex 79), mark6, mark79, template53, [
       (EN.Certificate.SharedKeys.v06667, maskMove137), (EN.Certificate.SharedKeys.v12886,
       maskMove403)]⟩,
     ⟨(blockIndex 6), (blockIndex 80), mark6, mark80, template53, [
       (EN.Certificate.SharedKeys.v06674, maskMove137), (EN.Certificate.SharedKeys.v12842,
       maskMove403)]⟩,
     ⟨(blockIndex 6), (blockIndex 81), mark6, mark81, template53, [
       (EN.Certificate.SharedKeys.v06709, maskMove137), (EN.Certificate.SharedKeys.v12928,
       maskMove403)]⟩,
     ⟨(blockIndex 6), (blockIndex 82), mark6, mark82, template53, [
       (EN.Certificate.SharedKeys.v06688, maskMove137), (EN.Certificate.SharedKeys.v12914,
       maskMove403)]⟩,
     ⟨(blockIndex 6), (blockIndex 83), mark6, mark83, template53, [
       (EN.Certificate.SharedKeys.v06695, maskMove137), (EN.Certificate.SharedKeys.v12921,
       maskMove403)]⟩,
     ⟨(blockIndex 6), (blockIndex 84), mark6, mark84, template53, [
       (EN.Certificate.SharedKeys.v06702, maskMove137), (EN.Certificate.SharedKeys.v12900,
       maskMove403)]⟩,
     ⟨(blockIndex 6), (blockIndex 85), mark6, mark85, template54, [
       (EN.Certificate.SharedKeys.v08662, maskMove144), (EN.Certificate.SharedKeys.v13464,
       maskMove412)]⟩,
     ⟨(blockIndex 6), (blockIndex 86), mark6, mark86, template54, [
       (EN.Certificate.SharedKeys.v08669, maskMove144), (EN.Certificate.SharedKeys.v13471,
       maskMove412)]⟩,
     ⟨(blockIndex 6), (blockIndex 87), mark6, mark87, template54, [
       (EN.Certificate.SharedKeys.v08690, maskMove144), (EN.Certificate.SharedKeys.v13511,
       maskMove412)]⟩,
     ⟨(blockIndex 6), (blockIndex 88), mark6, mark88, template54, [
       (EN.Certificate.SharedKeys.v08683, maskMove144), (EN.Certificate.SharedKeys.v13504,
       maskMove412)]⟩,
     ⟨(blockIndex 6), (blockIndex 89), mark6, mark89, template54, [
       (EN.Certificate.SharedKeys.v08697, maskMove144), (EN.Certificate.SharedKeys.v13483,
       maskMove413)]⟩,
     ⟨(blockIndex 6), (blockIndex 90), mark6, mark90, template54, [
       (EN.Certificate.SharedKeys.v08704, maskMove144), (EN.Certificate.SharedKeys.v13518,
       maskMove412)]⟩,
     ⟨(blockIndex 6), (blockIndex 91), mark6, mark91, template54, [
       (EN.Certificate.SharedKeys.v08711, maskMove144), (EN.Certificate.SharedKeys.v13490,
       maskMove412)]⟩,
     ⟨(blockIndex 6), (blockIndex 92), mark6, mark92, template55, [
       (EN.Certificate.SharedKeys.v09183, maskMove145), (EN.Certificate.SharedKeys.v13667,
       maskMove414)]⟩,
     ⟨(blockIndex 6), (blockIndex 93), mark6, mark93, template55, [
       (EN.Certificate.SharedKeys.v09190, maskMove145), (EN.Certificate.SharedKeys.v13674,
       maskMove414)]⟩,
     ⟨(blockIndex 6), (blockIndex 94), mark6, mark94, template55, [
       (EN.Certificate.SharedKeys.v09190, maskMove146), (EN.Certificate.SharedKeys.v13634,
       maskMove414)]⟩,
     ⟨(blockIndex 6), (blockIndex 95), mark6, mark95, template55, [
       (EN.Certificate.SharedKeys.v09209, maskMove145), (EN.Certificate.SharedKeys.v13714,
       maskMove414)]⟩,
     ⟨(blockIndex 6), (blockIndex 96), mark6, mark96, template55, [
       (EN.Certificate.SharedKeys.v09202, maskMove145), (EN.Certificate.SharedKeys.v13707,
       maskMove414)]⟩,
     ⟨(blockIndex 6), (blockIndex 97), mark6, mark97, template55, [
       (EN.Certificate.SharedKeys.v09209, maskMove146), (EN.Certificate.SharedKeys.v13686,
       maskMove415)]⟩,
     ⟨(blockIndex 6), (blockIndex 98), mark6, mark98, template55, [
       (EN.Certificate.SharedKeys.v09216, maskMove145), (EN.Certificate.SharedKeys.v13721,
       maskMove414)]⟩,
     ⟨(blockIndex 6), (blockIndex 99), mark6, mark99, template55, [
       (EN.Certificate.SharedKeys.v09216, maskMove146), (EN.Certificate.SharedKeys.v13693,
       maskMove414)]⟩,
     ⟨(blockIndex 6), (blockIndex 100), mark6, mark100, template56, [
       (EN.Certificate.SharedKeys.v08718, maskMove183), (EN.Certificate.SharedKeys.v13525,
       maskMove466)]⟩,
     ⟨(blockIndex 6), (blockIndex 101), mark6, mark101, template56, [
       (EN.Certificate.SharedKeys.v08669, maskMove183), (EN.Certificate.SharedKeys.v13471,
       maskMove466)]⟩,
     ⟨(blockIndex 6), (blockIndex 102), mark6, mark102, template56, [
       (EN.Certificate.SharedKeys.v08739, maskMove183), (EN.Certificate.SharedKeys.v13558,
       maskMove466)]⟩] (by checked_rfl)

end Representatives0544

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives0576


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 103), mark6, mark103, template56, [
      (EN.Certificate.SharedKeys.v08753, maskMove183), (EN.Certificate.SharedKeys.v13565,
      maskMove466)]⟩,
     ⟨(blockIndex 6), (blockIndex 104), mark6, mark104, template56, [
       (EN.Certificate.SharedKeys.v08732, maskMove183), (EN.Certificate.SharedKeys.v13551,
       maskMove466)]⟩,
     ⟨(blockIndex 6), (blockIndex 105), mark6, mark105, template56, [
       (EN.Certificate.SharedKeys.v08746, maskMove183), (EN.Certificate.SharedKeys.v13489,
       maskMove467)]⟩,
     ⟨(blockIndex 6), (blockIndex 106), mark6, mark106, template56, [
       (EN.Certificate.SharedKeys.v08760, maskMove183), (EN.Certificate.SharedKeys.v13537,
       maskMove467)]⟩,
     ⟨(blockIndex 6), (blockIndex 107), mark6, mark107, template57, [
       (EN.Certificate.SharedKeys.v09223, maskMove184), (EN.Certificate.SharedKeys.v13728,
       maskMove468)]⟩,
     ⟨(blockIndex 6), (blockIndex 108), mark6, mark108, template57, [
       (EN.Certificate.SharedKeys.v09190, maskMove184), (EN.Certificate.SharedKeys.v13674,
       maskMove468)]⟩,
     ⟨(blockIndex 6), (blockIndex 109), mark6, mark109, template57, [
       (EN.Certificate.SharedKeys.v09229, maskMove184), (EN.Certificate.SharedKeys.v13641,
       maskMove468)]⟩,
     ⟨(blockIndex 6), (blockIndex 110), mark6, mark110, template57, [
       (EN.Certificate.SharedKeys.v09250, maskMove184), (EN.Certificate.SharedKeys.v13761,
       maskMove468)]⟩,
     ⟨(blockIndex 6), (blockIndex 111), mark6, mark111, template57, [
       (EN.Certificate.SharedKeys.v09264, maskMove184), (EN.Certificate.SharedKeys.v13768,
       maskMove468)]⟩,
     ⟨(blockIndex 6), (blockIndex 112), mark6, mark112, template57, [
       (EN.Certificate.SharedKeys.v09243, maskMove184), (EN.Certificate.SharedKeys.v13754,
       maskMove468)]⟩,
     ⟨(blockIndex 6), (blockIndex 113), mark6, mark113, template57, [
       (EN.Certificate.SharedKeys.v09257, maskMove184), (EN.Certificate.SharedKeys.v13692,
       maskMove469)]⟩,
     ⟨(blockIndex 6), (blockIndex 114), mark6, mark114, template57, [
       (EN.Certificate.SharedKeys.v09271, maskMove184), (EN.Certificate.SharedKeys.v13740,
       maskMove469)]⟩,
     ⟨(blockIndex 6), (blockIndex 115), mark6, mark115, template58, [
       (EN.Certificate.SharedKeys.v12024, maskMove193), (EN.Certificate.SharedKeys.v13970,
       maskMove481)]⟩,
     ⟨(blockIndex 6), (blockIndex 116), mark6, mark116, template58, [
       (EN.Certificate.SharedKeys.v12029, maskMove193), (EN.Certificate.SharedKeys.v13976,
       maskMove481)]⟩,
     ⟨(blockIndex 6), (blockIndex 117), mark6, mark117, template58, [
       (EN.Certificate.SharedKeys.v12041, maskMove193), (EN.Certificate.SharedKeys.v13990,
       maskMove481)]⟩,
     ⟨(blockIndex 6), (blockIndex 118), mark6, mark118, template58, [
       (EN.Certificate.SharedKeys.v12048, maskMove193), (EN.Certificate.SharedKeys.v13997,
       maskMove481)]⟩,
     ⟨(blockIndex 6), (blockIndex 119), mark6, mark119, template58, [
       (EN.Certificate.SharedKeys.v12048, maskMove194), (EN.Certificate.SharedKeys.v13858,
       maskMove481)]⟩,
     ⟨(blockIndex 6), (blockIndex 120), mark6, mark120, template58, [
       (EN.Certificate.SharedKeys.v12055, maskMove193), (EN.Certificate.SharedKeys.v14004,
       maskMove481)]⟩,
     ⟨(blockIndex 6), (blockIndex 121), mark6, mark121, template58, [
       (EN.Certificate.SharedKeys.v12055, maskMove194), (EN.Certificate.SharedKeys.v13865,
       maskMove482)]⟩,
     ⟨(blockIndex 6), (blockIndex 122), mark6, mark122, template58, [
       (EN.Certificate.SharedKeys.v12061, maskMove193), (EN.Certificate.SharedKeys.v13912,
       maskMove481)]⟩,
     ⟨(blockIndex 6), (blockIndex 123), mark6, mark123, template59, [
       (EN.Certificate.SharedKeys.v12142, maskMove196), (EN.Certificate.SharedKeys.v14246,
       maskMove483)]⟩,
     ⟨(blockIndex 6), (blockIndex 124), mark6, mark124, template59, [
       (EN.Certificate.SharedKeys.v12148, maskMove196), (EN.Certificate.SharedKeys.v14252,
       maskMove483)]⟩,
     ⟨(blockIndex 6), (blockIndex 125), mark6, mark125, template59, [
       (EN.Certificate.SharedKeys.v12148, maskMove197), (EN.Certificate.SharedKeys.v14081,
       maskMove483)]⟩,
     ⟨(blockIndex 6), (blockIndex 126), mark6, mark126, template59, [
       (EN.Certificate.SharedKeys.v12161, maskMove196), (EN.Certificate.SharedKeys.v14266,
       maskMove483)]⟩,
     ⟨(blockIndex 6), (blockIndex 127), mark6, mark127, template59, [
       (EN.Certificate.SharedKeys.v12167, maskMove196), (EN.Certificate.SharedKeys.v14273,
       maskMove483)]⟩,
     ⟨(blockIndex 6), (blockIndex 128), mark6, mark128, template59, [
       (EN.Certificate.SharedKeys.v12161, maskMove197), (EN.Certificate.SharedKeys.v14134,
       maskMove483)]⟩,
     ⟨(blockIndex 6), (blockIndex 129), mark6, mark129, template59, [
       (EN.Certificate.SharedKeys.v12180, maskMove196), (EN.Certificate.SharedKeys.v14280,
       maskMove483)]⟩,
     ⟨(blockIndex 6), (blockIndex 130), mark6, mark130, template59, [
       (EN.Certificate.SharedKeys.v12173, maskMove196), (EN.Certificate.SharedKeys.v14141,
       maskMove484)]⟩,
     ⟨(blockIndex 6), (blockIndex 131), mark6, mark131, template59, [
       (EN.Certificate.SharedKeys.v12180, maskMove197), (EN.Certificate.SharedKeys.v14188,
       maskMove483)]⟩,
     ⟨(blockIndex 6), (blockIndex 132), mark6, mark132, template60, [
       (EN.Certificate.SharedKeys.v02043, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 133), mark6, mark133, template60, [
       (EN.Certificate.SharedKeys.v02060, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 134), mark6, mark134, template60, [
       (EN.Certificate.SharedKeys.v02101, maskMove4)]⟩] (by checked_rfl)

end Representatives0576

namespace Representatives0608


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 135), mark6, mark135, template60, [
      (EN.Certificate.SharedKeys.v02122, maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 136), mark6, mark136, template60, [
       (EN.Certificate.SharedKeys.v02143, maskMove4)]⟩,
     ⟨(blockIndex 9), (blockIndex 9), mark9, mark9, template41, [
       (EN.Certificate.SharedKeys.v04606, maskMove72), (EN.Certificate.SharedKeys.v12352,
       maskMove340)]⟩,
     ⟨(blockIndex 9), (blockIndex 10), mark9, mark10, template42, [
       (EN.Certificate.SharedKeys.v02180, maskMove4)]⟩,
     ⟨(blockIndex 9), (blockIndex 11), mark9, mark11, template41, [
       (EN.Certificate.SharedKeys.v04612, maskMove72), (EN.Certificate.SharedKeys.v12364,
       maskMove340)]⟩,
     ⟨(blockIndex 9), (blockIndex 12), mark9, mark12, template42, [
       (EN.Certificate.SharedKeys.v02201, maskMove4)]⟩,
     ⟨(blockIndex 9), (blockIndex 13), mark9, mark13, template41, [
       (EN.Certificate.SharedKeys.v04619, maskMove72), (EN.Certificate.SharedKeys.v12371,
       maskMove340)]⟩,
     ⟨(blockIndex 9), (blockIndex 16), mark9, mark16, template43, [
       (EN.Certificate.SharedKeys.v02084, maskMove4)]⟩,
     ⟨(blockIndex 9), (blockIndex 17), mark9, mark17, template44, [
       (EN.Certificate.SharedKeys.v05253, maskMove74), (EN.Certificate.SharedKeys.v09893,
       maskMove342)]⟩,
     ⟨(blockIndex 9), (blockIndex 18), mark9, mark18, template43, [
       (EN.Certificate.SharedKeys.v02083, maskMove5)]⟩,
     ⟨(blockIndex 9), (blockIndex 19), mark9, mark19, template44, [
       (EN.Certificate.SharedKeys.v05379, maskMove74), (EN.Certificate.SharedKeys.v09998,
       maskMove342)]⟩,
     ⟨(blockIndex 9), (blockIndex 20), mark9, mark20, template43, [
       (EN.Certificate.SharedKeys.v02179, maskMove5)]⟩,
     ⟨(blockIndex 9), (blockIndex 21), mark9, mark21, template44, [
       (EN.Certificate.SharedKeys.v05295, maskMove74), (EN.Certificate.SharedKeys.v09844,
       maskMove342)]⟩,
     ⟨(blockIndex 9), (blockIndex 22), mark9, mark22, template43, [
       (EN.Certificate.SharedKeys.v02200, maskMove4)]⟩,
     ⟨(blockIndex 9), (blockIndex 23), mark9, mark23, template44, [
       (EN.Certificate.SharedKeys.v05330, maskMove74), (EN.Certificate.SharedKeys.v09970,
       maskMove342)]⟩,
     ⟨(blockIndex 9), (blockIndex 24), mark9, mark24, template44, [
       (EN.Certificate.SharedKeys.v05358, maskMove74), (EN.Certificate.SharedKeys.v09935,
       maskMove342)]⟩,
     ⟨(blockIndex 9), (blockIndex 25), mark9, mark25, template43, [
       (EN.Certificate.SharedKeys.v02199, maskMove5)]⟩,
     ⟨(blockIndex 9), (blockIndex 26), mark9, mark26, template44, [
       (EN.Certificate.SharedKeys.v05400, maskMove74), (EN.Certificate.SharedKeys.v10019,
       maskMove342)]⟩,
     ⟨(blockIndex 9), (blockIndex 27), mark9, mark27, template45, [
       (EN.Certificate.SharedKeys.v06430, maskMove75), (EN.Certificate.SharedKeys.v12663,
       maskMove343)]⟩,
     ⟨(blockIndex 9), (blockIndex 28), mark9, mark28, template45, [
       (EN.Certificate.SharedKeys.v06479, maskMove75), (EN.Certificate.SharedKeys.v12684,
       maskMove343)]⟩,
     ⟨(blockIndex 9), (blockIndex 29), mark9, mark29, template45, [
       (EN.Certificate.SharedKeys.v06521, maskMove75), (EN.Certificate.SharedKeys.v12613,
       maskMove343)]⟩,
     ⟨(blockIndex 9), (blockIndex 30), mark9, mark30, template45, [
       (EN.Certificate.SharedKeys.v06563, maskMove75), (EN.Certificate.SharedKeys.v12636,
       maskMove344)]⟩,
     ⟨(blockIndex 9), (blockIndex 31), mark9, mark31, template45, [
       (EN.Certificate.SharedKeys.v06570, maskMove75), (EN.Certificate.SharedKeys.v12727,
       maskMove344)]⟩,
     ⟨(blockIndex 9), (blockIndex 32), mark9, mark32, template45, [
       (EN.Certificate.SharedKeys.v06577, maskMove75), (EN.Certificate.SharedKeys.v12700,
       maskMove344)]⟩,
     ⟨(blockIndex 9), (blockIndex 33), mark9, mark33, template45, [
       (EN.Certificate.SharedKeys.v06584, maskMove75), (EN.Certificate.SharedKeys.v12734,
       maskMove343)]⟩,
     ⟨(blockIndex 9), (blockIndex 52), mark9, mark52, template49, [
       (EN.Certificate.SharedKeys.v07525, maskMove97), (EN.Certificate.SharedKeys.v11036,
       maskMove363)]⟩,
     ⟨(blockIndex 9), (blockIndex 54), mark9, mark54, template49, [
       (EN.Certificate.SharedKeys.v07495, maskMove97), (EN.Certificate.SharedKeys.v10992,
       maskMove363)]⟩,
     ⟨(blockIndex 9), (blockIndex 55), mark9, mark55, template49, [
       (EN.Certificate.SharedKeys.v07556, maskMove97), (EN.Certificate.SharedKeys.v11061,
       maskMove363)]⟩,
     ⟨(blockIndex 9), (blockIndex 56), mark9, mark56, template49, [
       (EN.Certificate.SharedKeys.v07556, maskMove98), (EN.Certificate.SharedKeys.v11042,
       maskMove365)]⟩,
     ⟨(blockIndex 9), (blockIndex 59), mark9, mark59, template50, [
       (EN.Certificate.SharedKeys.v08934, maskMove100), (EN.Certificate.SharedKeys.v13432,
       maskMove367)]⟩,
     ⟨(blockIndex 9), (blockIndex 61), mark9, mark61, template50, [
       (EN.Certificate.SharedKeys.v08981, maskMove100), (EN.Certificate.SharedKeys.v13406,
       maskMove367)]⟩,
     ⟨(blockIndex 9), (blockIndex 62), mark9, mark62, template50, [
       (EN.Certificate.SharedKeys.v09013, maskMove100), (EN.Certificate.SharedKeys.v13414,
       maskMove369)]⟩] (by checked_rfl)

end Representatives0608

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives0640


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 63), mark9, mark63, template50, [
      (EN.Certificate.SharedKeys.v09027, maskMove100), (EN.Certificate.SharedKeys.v13457,
      maskMove369)]⟩,
     ⟨(blockIndex 9), (blockIndex 64), mark9, mark64, template50, [
       (EN.Certificate.SharedKeys.v09020, maskMove100), (EN.Certificate.SharedKeys.v13441,
       maskMove368)]⟩,
     ⟨(blockIndex 9), (blockIndex 67), mark9, mark67, template51, [
       (EN.Certificate.SharedKeys.v02082, maskMove4)]⟩,
     ⟨(blockIndex 9), (blockIndex 68), mark9, mark68, template52, [
       (EN.Certificate.SharedKeys.v05840, maskMove134), (EN.Certificate.SharedKeys.v12765,
       maskMove400)]⟩,
     ⟨(blockIndex 9), (blockIndex 71), mark9, mark71, template51, [
       (EN.Certificate.SharedKeys.v02178, maskMove4)]⟩,
     ⟨(blockIndex 9), (blockIndex 72), mark9, mark72, template52, [
       (EN.Certificate.SharedKeys.v05879, maskMove134), (EN.Certificate.SharedKeys.v12817,
       maskMove400)]⟩,
     ⟨(blockIndex 9), (blockIndex 73), mark9, mark73, template51, [
       (EN.Certificate.SharedKeys.v02198, maskMove4)]⟩,
     ⟨(blockIndex 9), (blockIndex 74), mark9, mark74, template52, [
       (EN.Certificate.SharedKeys.v05855, maskMove135), (EN.Certificate.SharedKeys.v12770,
       maskMove401)]⟩,
     ⟨(blockIndex 9), (blockIndex 77), mark9, mark77, template52, [
       (EN.Certificate.SharedKeys.v05873, maskMove135), (EN.Certificate.SharedKeys.v12805,
       maskMove401)]⟩,
     ⟨(blockIndex 9), (blockIndex 78), mark9, mark78, template53, [
       (EN.Certificate.SharedKeys.v06681, maskMove137), (EN.Certificate.SharedKeys.v12893,
       maskMove403)]⟩,
     ⟨(blockIndex 9), (blockIndex 80), mark9, mark80, template53, [
       (EN.Certificate.SharedKeys.v06721, maskMove137), (EN.Certificate.SharedKeys.v12848,
       maskMove403)]⟩,
     ⟨(blockIndex 9), (blockIndex 81), mark9, mark81, template53, [
       (EN.Certificate.SharedKeys.v06765, maskMove137), (EN.Certificate.SharedKeys.v12959,
       maskMove403)]⟩,
     ⟨(blockIndex 9), (blockIndex 82), mark9, mark82, template53, [
       (EN.Certificate.SharedKeys.v06753, maskMove137), (EN.Certificate.SharedKeys.v12953,
       maskMove403)]⟩,
     ⟨(blockIndex 9), (blockIndex 84), mark9, mark84, template53, [
       (EN.Certificate.SharedKeys.v06759, maskMove137), (EN.Certificate.SharedKeys.v12940,
       maskMove403)]⟩,
     ⟨(blockIndex 9), (blockIndex 85), mark9, mark85, template54, [
       (EN.Certificate.SharedKeys.v08676, maskMove144), (EN.Certificate.SharedKeys.v13478,
       maskMove412)]⟩,
     ⟨(blockIndex 9), (blockIndex 86), mark9, mark86, template54, [
       (EN.Certificate.SharedKeys.v08725, maskMove144), (EN.Certificate.SharedKeys.v13532,
       maskMove412)]⟩,
     ⟨(blockIndex 9), (blockIndex 87), mark9, mark87, template54, [
       (EN.Certificate.SharedKeys.v08781, maskMove144), (EN.Certificate.SharedKeys.v13591,
       maskMove412)]⟩,
     ⟨(blockIndex 9), (blockIndex 88), mark9, mark88, template54, [
       (EN.Certificate.SharedKeys.v08774, maskMove144), (EN.Certificate.SharedKeys.v13584,
       maskMove412)]⟩,
     ⟨(blockIndex 9), (blockIndex 89), mark9, mark89, template54, [
       (EN.Certificate.SharedKeys.v08788, maskMove144), (EN.Certificate.SharedKeys.v13496,
       maskMove413)]⟩,
     ⟨(blockIndex 9), (blockIndex 90), mark9, mark90, template54, [
       (EN.Certificate.SharedKeys.v08795, maskMove144), (EN.Certificate.SharedKeys.v13598,
       maskMove412)]⟩,
     ⟨(blockIndex 9), (blockIndex 91), mark9, mark91, template54, [
       (EN.Certificate.SharedKeys.v08802, maskMove144), (EN.Certificate.SharedKeys.v13543,
       maskMove413)]⟩,
     ⟨(blockIndex 9), (blockIndex 92), mark9, mark92, template55, [
       (EN.Certificate.SharedKeys.v09196, maskMove145), (EN.Certificate.SharedKeys.v13681,
       maskMove414)]⟩,
     ⟨(blockIndex 9), (blockIndex 93), mark9, mark93, template55, [
       (EN.Certificate.SharedKeys.v09236, maskMove145), (EN.Certificate.SharedKeys.v13735,
       maskMove414)]⟩,
     ⟨(blockIndex 9), (blockIndex 94), mark9, mark94, template55, [
       (EN.Certificate.SharedKeys.v09236, maskMove146), (EN.Certificate.SharedKeys.v13648,
       maskMove414)]⟩,
     ⟨(blockIndex 9), (blockIndex 95), mark9, mark95, template55, [
       (EN.Certificate.SharedKeys.v09290, maskMove145), (EN.Certificate.SharedKeys.v13794,
       maskMove414)]⟩,
     ⟨(blockIndex 9), (blockIndex 96), mark9, mark96, template55, [
       (EN.Certificate.SharedKeys.v09283, maskMove145), (EN.Certificate.SharedKeys.v13787,
       maskMove414)]⟩,
     ⟨(blockIndex 9), (blockIndex 97), mark9, mark97, template55, [
       (EN.Certificate.SharedKeys.v09290, maskMove146), (EN.Certificate.SharedKeys.v13699,
       maskMove415)]⟩,
     ⟨(blockIndex 9), (blockIndex 98), mark9, mark98, template55, [
       (EN.Certificate.SharedKeys.v09297, maskMove145), (EN.Certificate.SharedKeys.v13801,
       maskMove414)]⟩,
     ⟨(blockIndex 9), (blockIndex 99), mark9, mark99, template55, [
       (EN.Certificate.SharedKeys.v09297, maskMove146), (EN.Certificate.SharedKeys.v13746,
       maskMove415)]⟩,
     ⟨(blockIndex 9), (blockIndex 115), mark9, mark115, template58, [
       (EN.Certificate.SharedKeys.v12035, maskMove193), (EN.Certificate.SharedKeys.v13983,
       maskMove481)]⟩,
     ⟨(blockIndex 9), (blockIndex 117), mark9, mark117, template58, [
       (EN.Certificate.SharedKeys.v12071, maskMove193), (EN.Certificate.SharedKeys.v14016,
       maskMove481)]⟩,
     ⟨(blockIndex 9), (blockIndex 118), mark9, mark118, template58, [
       (EN.Certificate.SharedKeys.v12078, maskMove193), (EN.Certificate.SharedKeys.v14023,
       maskMove481)]⟩] (by checked_rfl)

end Representatives0640

namespace Representatives0672


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 119), mark9, mark119, template58, [
      (EN.Certificate.SharedKeys.v12078, maskMove194), (EN.Certificate.SharedKeys.v13872,
      maskMove481)]⟩,
     ⟨(blockIndex 9), (blockIndex 122), mark9, mark122, template58, [
       (EN.Certificate.SharedKeys.v12083, maskMove193), (EN.Certificate.SharedKeys.v13918,
       maskMove481)]⟩,
     ⟨(blockIndex 9), (blockIndex 123), mark9, mark123, template59, [
       (EN.Certificate.SharedKeys.v12154, maskMove196), (EN.Certificate.SharedKeys.v14259,
       maskMove483)]⟩,
     ⟨(blockIndex 9), (blockIndex 125), mark9, mark125, template59, [
       (EN.Certificate.SharedKeys.v12154, maskMove199), (EN.Certificate.SharedKeys.v14087,
       maskMove483)]⟩,
     ⟨(blockIndex 9), (blockIndex 126), mark9, mark126, template59, [
       (EN.Certificate.SharedKeys.v12191, maskMove196), (EN.Certificate.SharedKeys.v14292,
       maskMove483)]⟩,
     ⟨(blockIndex 9), (blockIndex 127), mark9, mark127, template59, [
       (EN.Certificate.SharedKeys.v12197, maskMove196), (EN.Certificate.SharedKeys.v14299,
       maskMove483)]⟩,
     ⟨(blockIndex 9), (blockIndex 128), mark9, mark128, template59, [
       (EN.Certificate.SharedKeys.v12191, maskMove197), (EN.Certificate.SharedKeys.v14148,
       maskMove483)]⟩,
     ⟨(blockIndex 9), (blockIndex 131), mark9, mark131, template59, [
       (EN.Certificate.SharedKeys.v12197, maskMove199), (EN.Certificate.SharedKeys.v14194,
       maskMove483)]⟩,
     ⟨(blockIndex 9), (blockIndex 132), mark9, mark132, template60, [
       (EN.Certificate.SharedKeys.v02080, maskMove4)]⟩,
     ⟨(blockIndex 9), (blockIndex 134), mark9, mark134, template60, [
       (EN.Certificate.SharedKeys.v02176, maskMove4)]⟩,
     ⟨(blockIndex 9), (blockIndex 135), mark9, mark135, template60, [
       (EN.Certificate.SharedKeys.v02196, maskMove4)]⟩,
     ⟨(blockIndex 10), (blockIndex 10), mark10, mark10, template21, [
       (EN.Certificate.SharedKeys.v00527, maskMove2)]⟩,
     ⟨(blockIndex 10), (blockIndex 11), mark10, mark11, template22, [
       (EN.Certificate.SharedKeys.v02217, maskMove4)]⟩,
     ⟨(blockIndex 10), (blockIndex 12), mark10, mark12, template21, [
       (EN.Certificate.SharedKeys.v00543, maskMove2)]⟩,
     ⟨(blockIndex 10), (blockIndex 13), mark10, mark13, template22, [
       (EN.Certificate.SharedKeys.v02238, maskMove4)]⟩,
     ⟨(blockIndex 10), (blockIndex 16), mark10, mark16, template23, [
       (EN.Certificate.SharedKeys.v00565, maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 17), mark10, mark17, template24, [
       (EN.Certificate.SharedKeys.v01471, maskMove6)]⟩,
     ⟨(blockIndex 10), (blockIndex 18), mark10, mark18, template23, [
       (EN.Certificate.SharedKeys.v00555, maskMove1)]⟩,
     ⟨(blockIndex 10), (blockIndex 19), mark10, mark19, template24, [
       (EN.Certificate.SharedKeys.v01508, maskMove6)]⟩,
     ⟨(blockIndex 10), (blockIndex 20), mark10, mark20, template23, [
       (EN.Certificate.SharedKeys.v00532, maskMove3)]⟩,
     ⟨(blockIndex 10), (blockIndex 21), mark10, mark21, template24, [
       (EN.Certificate.SharedKeys.v01451, maskMove7)]⟩,
     ⟨(blockIndex 10), (blockIndex 22), mark10, mark22, template23, [
       (EN.Certificate.SharedKeys.v00562, maskMove2)]⟩,
     ⟨(blockIndex 10), (blockIndex 23), mark10, mark23, template24, [
       (EN.Certificate.SharedKeys.v01467, maskMove7)]⟩,
     ⟨(blockIndex 10), (blockIndex 24), mark10, mark24, template24, [
       (EN.Certificate.SharedKeys.v01488, maskMove7)]⟩,
     ⟨(blockIndex 10), (blockIndex 25), mark10, mark25, template23, [
       (EN.Certificate.SharedKeys.v00552, maskMove3)]⟩,
     ⟨(blockIndex 10), (blockIndex 26), mark10, mark26, template24, [
       (EN.Certificate.SharedKeys.v01504, maskMove7)]⟩,
     ⟨(blockIndex 10), (blockIndex 27), mark10, mark27, template25, [
       (EN.Certificate.SharedKeys.v02813, maskMove9)]⟩,
     ⟨(blockIndex 10), (blockIndex 28), mark10, mark28, template25, [
       (EN.Certificate.SharedKeys.v02870, maskMove9)]⟩,
     ⟨(blockIndex 10), (blockIndex 29), mark10, mark29, template25, [
       (EN.Certificate.SharedKeys.v02912, maskMove9)]⟩,
     ⟨(blockIndex 10), (blockIndex 30), mark10, mark30, template25, [
       (EN.Certificate.SharedKeys.v02794, maskMove9)]⟩,
     ⟨(blockIndex 10), (blockIndex 31), mark10, mark31, template25, [
       (EN.Certificate.SharedKeys.v02849, maskMove9)]⟩,
     ⟨(blockIndex 10), (blockIndex 32), mark10, mark32, template25, [
       (EN.Certificate.SharedKeys.v02828, maskMove9)]⟩] (by checked_rfl)

end Representatives0672

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives0704


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 33), mark10, mark33, template25, [
      (EN.Certificate.SharedKeys.v02891, maskMove9)]⟩,
     ⟨(blockIndex 10), (blockIndex 52), mark10, mark52, template29, [
       (EN.Certificate.SharedKeys.v01765, maskMove14)]⟩,
     ⟨(blockIndex 10), (blockIndex 54), mark10, mark54, template29, [
       (EN.Certificate.SharedKeys.v01753, maskMove23)]⟩,
     ⟨(blockIndex 10), (blockIndex 55), mark10, mark55, template29, [
       (EN.Certificate.SharedKeys.v01761, maskMove22)]⟩,
     ⟨(blockIndex 10), (blockIndex 56), mark10, mark56, template29, [
       (EN.Certificate.SharedKeys.v01761, maskMove23)]⟩,
     ⟨(blockIndex 10), (blockIndex 59), mark10, mark59, template30, [
       (EN.Certificate.SharedKeys.v03295, maskMove26)]⟩,
     ⟨(blockIndex 10), (blockIndex 61), mark10, mark61, template30, [
       (EN.Certificate.SharedKeys.v03328, maskMove28)]⟩,
     ⟨(blockIndex 10), (blockIndex 62), mark10, mark62, template30, [
       (EN.Certificate.SharedKeys.v03279, maskMove28)]⟩,
     ⟨(blockIndex 10), (blockIndex 63), mark10, mark63, template30, [
       (EN.Certificate.SharedKeys.v03312, maskMove28)]⟩,
     ⟨(blockIndex 10), (blockIndex 64), mark10, mark64, template30, [
       (EN.Certificate.SharedKeys.v03291, maskMove28)]⟩,
     ⟨(blockIndex 10), (blockIndex 67), mark10, mark67, template31, [
       (EN.Certificate.SharedKeys.v00548, maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 68), mark10, mark68, template32, [
       (EN.Certificate.SharedKeys.v02223, maskMove30)]⟩,
     ⟨(blockIndex 10), (blockIndex 71), mark10, mark71, template31, [
       (EN.Certificate.SharedKeys.v00529, maskMove2)]⟩,
     ⟨(blockIndex 10), (blockIndex 72), mark10, mark72, template32, [
       (EN.Certificate.SharedKeys.v02207, maskMove30)]⟩,
     ⟨(blockIndex 10), (blockIndex 73), mark10, mark73, template31, [
       (EN.Certificate.SharedKeys.v00546, maskMove2)]⟩,
     ⟨(blockIndex 10), (blockIndex 74), mark10, mark74, template32, [
       (EN.Certificate.SharedKeys.v02091, maskMove30)]⟩,
     ⟨(blockIndex 10), (blockIndex 77), mark10, mark77, template32, [
       (EN.Certificate.SharedKeys.v02170, maskMove30)]⟩,
     ⟨(blockIndex 10), (blockIndex 78), mark10, mark78, template33, [
       (EN.Certificate.SharedKeys.v03217, maskMove32)]⟩,
     ⟨(blockIndex 10), (blockIndex 80), mark10, mark80, template33, [
       (EN.Certificate.SharedKeys.v03261, maskMove32)]⟩,
     ⟨(blockIndex 10), (blockIndex 81), mark10, mark81, template33, [
       (EN.Certificate.SharedKeys.v03272, maskMove34)]⟩,
     ⟨(blockIndex 10), (blockIndex 82), mark10, mark82, template33, [
       (EN.Certificate.SharedKeys.v03211, maskMove34)]⟩,
     ⟨(blockIndex 10), (blockIndex 84), mark10, mark84, template33, [
       (EN.Certificate.SharedKeys.v03256, maskMove34)]⟩,
     ⟨(blockIndex 10), (blockIndex 85), mark10, mark85, template34, [
       (EN.Certificate.SharedKeys.v02842, maskMove37)]⟩,
     ⟨(blockIndex 10), (blockIndex 86), mark10, mark86, template34, [
       (EN.Certificate.SharedKeys.v02884, maskMove37)]⟩,
     ⟨(blockIndex 10), (blockIndex 87), mark10, mark87, template34, [
       (EN.Certificate.SharedKeys.v02787, maskMove37)]⟩,
     ⟨(blockIndex 10), (blockIndex 88), mark10, mark88, template34, [
       (EN.Certificate.SharedKeys.v02808, maskMove37)]⟩,
     ⟨(blockIndex 10), (blockIndex 89), mark10, mark89, template34, [
       (EN.Certificate.SharedKeys.v02821, maskMove37)]⟩,
     ⟨(blockIndex 10), (blockIndex 90), mark10, mark90, template34, [
       (EN.Certificate.SharedKeys.v02863, maskMove37)]⟩,
     ⟨(blockIndex 10), (blockIndex 91), mark10, mark91, template34, [
       (EN.Certificate.SharedKeys.v02905, maskMove37)]⟩,
     ⟨(blockIndex 10), (blockIndex 92), mark10, mark92, template35, [
       (EN.Certificate.SharedKeys.v03553, maskMove42)]⟩,
     ⟨(blockIndex 10), (blockIndex 93), mark10, mark93, template35, [
       (EN.Certificate.SharedKeys.v03566, maskMove42)]⟩,
     ⟨(blockIndex 10), (blockIndex 94), mark10, mark94, template35, [
       (EN.Certificate.SharedKeys.v03587, maskMove42)]⟩] (by checked_rfl)

end Representatives0704

namespace Representatives0736


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 95), mark10, mark95, template35, [
      (EN.Certificate.SharedKeys.v03522, maskMove44)]⟩,
     ⟨(blockIndex 10), (blockIndex 96), mark10, mark96, template35, [
       (EN.Certificate.SharedKeys.v03550, maskMove44)]⟩,
     ⟨(blockIndex 10), (blockIndex 97), mark10, mark97, template35, [
       (EN.Certificate.SharedKeys.v03538, maskMove45)]⟩,
     ⟨(blockIndex 10), (blockIndex 98), mark10, mark98, template35, [
       (EN.Certificate.SharedKeys.v03563, maskMove44)]⟩,
     ⟨(blockIndex 10), (blockIndex 99), mark10, mark99, template35, [
       (EN.Certificate.SharedKeys.v03584, maskMove44)]⟩,
     ⟨(blockIndex 10), (blockIndex 115), mark10, mark115, template38, [
       (EN.Certificate.SharedKeys.v03309, maskMove56)]⟩,
     ⟨(blockIndex 10), (blockIndex 117), mark10, mark117, template38, [
       (EN.Certificate.SharedKeys.v03276, maskMove56)]⟩,
     ⟨(blockIndex 10), (blockIndex 118), mark10, mark118, template38, [
       (EN.Certificate.SharedKeys.v03288, maskMove56)]⟩,
     ⟨(blockIndex 10), (blockIndex 119), mark10, mark119, template38, [
       (EN.Certificate.SharedKeys.v03288, maskMove57)]⟩,
     ⟨(blockIndex 10), (blockIndex 122), mark10, mark122, template38, [
       (EN.Certificate.SharedKeys.v03325, maskMove56)]⟩,
     ⟨(blockIndex 10), (blockIndex 123), mark10, mark123, template39, [
       (EN.Certificate.SharedKeys.v03670, maskMove60)]⟩,
     ⟨(blockIndex 10), (blockIndex 125), mark10, mark125, template39, [
       (EN.Certificate.SharedKeys.v03691, maskMove60)]⟩,
     ⟨(blockIndex 10), (blockIndex 126), mark10, mark126, template39, [
       (EN.Certificate.SharedKeys.v03643, maskMove66)]⟩,
     ⟨(blockIndex 10), (blockIndex 127), mark10, mark127, template39, [
       (EN.Certificate.SharedKeys.v03667, maskMove66)]⟩,
     ⟨(blockIndex 10), (blockIndex 128), mark10, mark128, template39, [
       (EN.Certificate.SharedKeys.v03655, maskMove66)]⟩,
     ⟨(blockIndex 10), (blockIndex 131), mark10, mark131, template39, [
       (EN.Certificate.SharedKeys.v03688, maskMove66)]⟩,
     ⟨(blockIndex 10), (blockIndex 132), mark10, mark132, template40, [
       (EN.Certificate.SharedKeys.v00547, maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 134), mark10, mark134, template40, [
       (EN.Certificate.SharedKeys.v00526, maskMove2)]⟩,
     ⟨(blockIndex 10), (blockIndex 135), mark10, mark135, template40, [
       (EN.Certificate.SharedKeys.v00542, maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 11), mark11, mark11, template41, [
       (EN.Certificate.SharedKeys.v04624, maskMove72), (EN.Certificate.SharedKeys.v12427,
       maskMove340)]⟩,
     ⟨(blockIndex 11), (blockIndex 12), mark11, mark12, template42, [
       (EN.Certificate.SharedKeys.v02238, maskMove4)]⟩,
     ⟨(blockIndex 11), (blockIndex 13), mark11, mark13, template41, [
       (EN.Certificate.SharedKeys.v04630, maskMove72), (EN.Certificate.SharedKeys.v12433,
       maskMove340)]⟩,
     ⟨(blockIndex 11), (blockIndex 16), mark11, mark16, template43, [
       (EN.Certificate.SharedKeys.v02105, maskMove4)]⟩,
     ⟨(blockIndex 11), (blockIndex 17), mark11, mark17, template44, [
       (EN.Certificate.SharedKeys.v05225, maskMove74), (EN.Certificate.SharedKeys.v09809,
       maskMove342)]⟩,
     ⟨(blockIndex 11), (blockIndex 18), mark11, mark18, template43, [
       (EN.Certificate.SharedKeys.v02104, maskMove5)]⟩,
     ⟨(blockIndex 11), (blockIndex 19), mark11, mark19, template44, [
       (EN.Certificate.SharedKeys.v05288, maskMove74), (EN.Certificate.SharedKeys.v09830,
       maskMove342)]⟩,
     ⟨(blockIndex 11), (blockIndex 20), mark11, mark20, template43, [
       (EN.Certificate.SharedKeys.v02216, maskMove5)]⟩,
     ⟨(blockIndex 11), (blockIndex 21), mark11, mark21, template44, [
       (EN.Certificate.SharedKeys.v05267, maskMove74), (EN.Certificate.SharedKeys.v09802,
       maskMove342)]⟩,
     ⟨(blockIndex 11), (blockIndex 22), mark11, mark22, template43, [
       (EN.Certificate.SharedKeys.v02237, maskMove4)]⟩,
     ⟨(blockIndex 11), (blockIndex 23), mark11, mark23, template44, [
       (EN.Certificate.SharedKeys.v05274, maskMove74), (EN.Certificate.SharedKeys.v09823,
       maskMove342)]⟩,
     ⟨(blockIndex 11), (blockIndex 24), mark11, mark24, template44, [
       (EN.Certificate.SharedKeys.v05281, maskMove74), (EN.Certificate.SharedKeys.v09816,
       maskMove342)]⟩,
     ⟨(blockIndex 11), (blockIndex 25), mark11, mark25, template43, [
       (EN.Certificate.SharedKeys.v02236, maskMove5)]⟩] (by checked_rfl)

end Representatives0736

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives0768


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 26), mark11, mark26, template44, [
      (EN.Certificate.SharedKeys.v05302, maskMove74), (EN.Certificate.SharedKeys.v09837,
      maskMove342)]⟩,
     ⟨(blockIndex 11), (blockIndex 27), mark11, mark27, template45, [
       (EN.Certificate.SharedKeys.v06437, maskMove75), (EN.Certificate.SharedKeys.v12597,
       maskMove344)]⟩,
     ⟨(blockIndex 11), (blockIndex 28), mark11, mark28, template45, [
       (EN.Certificate.SharedKeys.v06486, maskMove75), (EN.Certificate.SharedKeys.v12618,
       maskMove344)]⟩,
     ⟨(blockIndex 11), (blockIndex 29), mark11, mark29, template45, [
       (EN.Certificate.SharedKeys.v06528, maskMove75), (EN.Certificate.SharedKeys.v12631,
       maskMove344)]⟩,
     ⟨(blockIndex 11), (blockIndex 30), mark11, mark30, template45, [
       (EN.Certificate.SharedKeys.v06591, maskMove75), (EN.Certificate.SharedKeys.v12590,
       maskMove344)]⟩,
     ⟨(blockIndex 11), (blockIndex 31), mark11, mark31, template45, [
       (EN.Certificate.SharedKeys.v06598, maskMove75), (EN.Certificate.SharedKeys.v12611,
       maskMove344)]⟩,
     ⟨(blockIndex 11), (blockIndex 32), mark11, mark32, template45, [
       (EN.Certificate.SharedKeys.v06605, maskMove75), (EN.Certificate.SharedKeys.v12604,
       maskMove344)]⟩,
     ⟨(blockIndex 11), (blockIndex 33), mark11, mark33, template45, [
       (EN.Certificate.SharedKeys.v06612, maskMove75), (EN.Certificate.SharedKeys.v12625,
       maskMove344)]⟩,
     ⟨(blockIndex 11), (blockIndex 52), mark11, mark52, template49, [
       (EN.Certificate.SharedKeys.v07482, maskMove97), (EN.Certificate.SharedKeys.v10979,
       maskMove363)]⟩,
     ⟨(blockIndex 11), (blockIndex 54), mark11, mark54, template49, [
       (EN.Certificate.SharedKeys.v07477, maskMove97), (EN.Certificate.SharedKeys.v10973,
       maskMove365)]⟩,
     ⟨(blockIndex 11), (blockIndex 55), mark11, mark55, template49, [
       (EN.Certificate.SharedKeys.v07489, maskMove97), (EN.Certificate.SharedKeys.v10985,
       maskMove365)]⟩,
     ⟨(blockIndex 11), (blockIndex 56), mark11, mark56, template49, [
       (EN.Certificate.SharedKeys.v07489, maskMove98), (EN.Certificate.SharedKeys.v10978,
       maskMove365)]⟩,
     ⟨(blockIndex 11), (blockIndex 59), mark11, mark59, template50, [
       (EN.Certificate.SharedKeys.v08941, maskMove100), (EN.Certificate.SharedKeys.v13398,
       maskMove369)]⟩,
     ⟨(blockIndex 11), (blockIndex 61), mark11, mark61, template50, [
       (EN.Certificate.SharedKeys.v08987, maskMove100), (EN.Certificate.SharedKeys.v13409,
       maskMove371)]⟩,
     ⟨(blockIndex 11), (blockIndex 62), mark11, mark62, template50, [
       (EN.Certificate.SharedKeys.v09033, maskMove100), (EN.Certificate.SharedKeys.v13392,
       maskMove371)]⟩,
     ⟨(blockIndex 11), (blockIndex 63), mark11, mark63, template50, [
       (EN.Certificate.SharedKeys.v09047, maskMove100), (EN.Certificate.SharedKeys.v13404,
       maskMove371)]⟩,
     ⟨(blockIndex 11), (blockIndex 64), mark11, mark64, template50, [
       (EN.Certificate.SharedKeys.v09040, maskMove100), (EN.Certificate.SharedKeys.v13397,
       maskMove371)]⟩,
     ⟨(blockIndex 11), (blockIndex 67), mark11, mark67, template51, [
       (EN.Certificate.SharedKeys.v02103, maskMove4)]⟩,
     ⟨(blockIndex 11), (blockIndex 68), mark11, mark68, template52, [
       (EN.Certificate.SharedKeys.v05863, maskMove134), (EN.Certificate.SharedKeys.v12795,
       maskMove400)]⟩,
     ⟨(blockIndex 11), (blockIndex 71), mark11, mark71, template51, [
       (EN.Certificate.SharedKeys.v02215, maskMove4)]⟩,
     ⟨(blockIndex 11), (blockIndex 72), mark11, mark72, template52, [
       (EN.Certificate.SharedKeys.v05883, maskMove135), (EN.Certificate.SharedKeys.v12829,
       maskMove401)]⟩,
     ⟨(blockIndex 11), (blockIndex 73), mark11, mark73, template51, [
       (EN.Certificate.SharedKeys.v02235, maskMove4)]⟩,
     ⟨(blockIndex 11), (blockIndex 74), mark11, mark74, template52, [
       (EN.Certificate.SharedKeys.v05862, maskMove135), (EN.Certificate.SharedKeys.v12793,
       maskMove401)]⟩,
     ⟨(blockIndex 11), (blockIndex 77), mark11, mark77, template52, [
       (EN.Certificate.SharedKeys.v05878, maskMove135), (EN.Certificate.SharedKeys.v12815,
       maskMove401)]⟩,
     ⟨(blockIndex 11), (blockIndex 78), mark11, mark78, template53, [
       (EN.Certificate.SharedKeys.v06709, maskMove137), (EN.Certificate.SharedKeys.v12928,
       maskMove403)]⟩,
     ⟨(blockIndex 11), (blockIndex 80), mark11, mark80, template53, [
       (EN.Certificate.SharedKeys.v06740, maskMove137), (EN.Certificate.SharedKeys.v12873,
       maskMove403)]⟩,
     ⟨(blockIndex 11), (blockIndex 81), mark11, mark81, template53, [
       (EN.Certificate.SharedKeys.v06810, maskMove137), (EN.Certificate.SharedKeys.v13029,
       maskMove403)]⟩,
     ⟨(blockIndex 11), (blockIndex 82), mark11, mark82, template53, [
       (EN.Certificate.SharedKeys.v06792, maskMove137), (EN.Certificate.SharedKeys.v13023,
       maskMove403)]⟩,
     ⟨(blockIndex 11), (blockIndex 84), mark11, mark84, template53, [
       (EN.Certificate.SharedKeys.v06804, maskMove137), (EN.Certificate.SharedKeys.v12984,
       maskMove403)]⟩,
     ⟨(blockIndex 11), (blockIndex 85), mark11, mark85, template54, [
       (EN.Certificate.SharedKeys.v08690, maskMove144), (EN.Certificate.SharedKeys.v13511,
       maskMove412)]⟩,
     ⟨(blockIndex 11), (blockIndex 86), mark11, mark86, template54, [
       (EN.Certificate.SharedKeys.v08739, maskMove144), (EN.Certificate.SharedKeys.v13558,
       maskMove412)]⟩,
     ⟨(blockIndex 11), (blockIndex 87), mark11, mark87, template54, [
       (EN.Certificate.SharedKeys.v08844, maskMove144), (EN.Certificate.SharedKeys.v13604,
       maskMove413)]⟩] (by checked_rfl)

end Representatives0768

namespace Representatives0800


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 88), mark11, mark88, template54, [
      (EN.Certificate.SharedKeys.v08816, maskMove144), (EN.Certificate.SharedKeys.v13610,
      maskMove413)]⟩,
     ⟨(blockIndex 11), (blockIndex 89), mark11, mark89, template54, [
       (EN.Certificate.SharedKeys.v08851, maskMove144), (EN.Certificate.SharedKeys.v13503,
       maskMove413)]⟩,
     ⟨(blockIndex 11), (blockIndex 90), mark11, mark90, template54, [
       (EN.Certificate.SharedKeys.v08858, maskMove144), (EN.Certificate.SharedKeys.v13616,
       maskMove413)]⟩,
     ⟨(blockIndex 11), (blockIndex 91), mark11, mark91, template54, [
       (EN.Certificate.SharedKeys.v08865, maskMove144), (EN.Certificate.SharedKeys.v13550,
       maskMove413)]⟩,
     ⟨(blockIndex 11), (blockIndex 92), mark11, mark92, template55, [
       (EN.Certificate.SharedKeys.v09209, maskMove145), (EN.Certificate.SharedKeys.v13714,
       maskMove414)]⟩,
     ⟨(blockIndex 11), (blockIndex 93), mark11, mark93, template55, [
       (EN.Certificate.SharedKeys.v09250, maskMove145), (EN.Certificate.SharedKeys.v13761,
       maskMove414)]⟩,
     ⟨(blockIndex 11), (blockIndex 94), mark11, mark94, template55, [
       (EN.Certificate.SharedKeys.v09257, maskMove146), (EN.Certificate.SharedKeys.v13654,
       maskMove415)]⟩,
     ⟨(blockIndex 11), (blockIndex 95), mark11, mark95, template55, [
       (EN.Certificate.SharedKeys.v09324, maskMove145), (EN.Certificate.SharedKeys.v13807,
       maskMove415)]⟩,
     ⟨(blockIndex 11), (blockIndex 96), mark11, mark96, template55, [
       (EN.Certificate.SharedKeys.v09310, maskMove145), (EN.Certificate.SharedKeys.v13813,
       maskMove415)]⟩,
     ⟨(blockIndex 11), (blockIndex 97), mark11, mark97, template55, [
       (EN.Certificate.SharedKeys.v09330, maskMove145), (EN.Certificate.SharedKeys.v13706,
       maskMove415)]⟩,
     ⟨(blockIndex 11), (blockIndex 98), mark11, mark98, template55, [
       (EN.Certificate.SharedKeys.v09337, maskMove145), (EN.Certificate.SharedKeys.v13819,
       maskMove415)]⟩,
     ⟨(blockIndex 11), (blockIndex 99), mark11, mark99, template55, [
       (EN.Certificate.SharedKeys.v09344, maskMove145), (EN.Certificate.SharedKeys.v13753,
       maskMove415)]⟩,
     ⟨(blockIndex 11), (blockIndex 115), mark11, mark115, template58, [
       (EN.Certificate.SharedKeys.v12041, maskMove193), (EN.Certificate.SharedKeys.v13990,
       maskMove481)]⟩,
     ⟨(blockIndex 11), (blockIndex 117), mark11, mark117, template58, [
       (EN.Certificate.SharedKeys.v12088, maskMove193), (EN.Certificate.SharedKeys.v14029,
       maskMove481)]⟩,
     ⟨(blockIndex 11), (blockIndex 118), mark11, mark118, template58, [
       (EN.Certificate.SharedKeys.v12095, maskMove193), (EN.Certificate.SharedKeys.v14036,
       maskMove481)]⟩,
     ⟨(blockIndex 11), (blockIndex 119), mark11, mark119, template58, [
       (EN.Certificate.SharedKeys.v12095, maskMove194), (EN.Certificate.SharedKeys.v13879,
       maskMove481)]⟩,
     ⟨(blockIndex 11), (blockIndex 122), mark11, mark122, template58, [
       (EN.Certificate.SharedKeys.v12100, maskMove193), (EN.Certificate.SharedKeys.v13924,
       maskMove481)]⟩,
     ⟨(blockIndex 11), (blockIndex 123), mark11, mark123, template59, [
       (EN.Certificate.SharedKeys.v12161, maskMove196), (EN.Certificate.SharedKeys.v14266,
       maskMove483)]⟩,
     ⟨(blockIndex 11), (blockIndex 125), mark11, mark125, template59, [
       (EN.Certificate.SharedKeys.v12173, maskMove199), (EN.Certificate.SharedKeys.v14093,
       maskMove483)]⟩,
     ⟨(blockIndex 11), (blockIndex 126), mark11, mark126, template59, [
       (EN.Certificate.SharedKeys.v12203, maskMove196), (EN.Certificate.SharedKeys.v14305,
       maskMove483)]⟩,
     ⟨(blockIndex 11), (blockIndex 127), mark11, mark127, template59, [
       (EN.Certificate.SharedKeys.v12216, maskMove196), (EN.Certificate.SharedKeys.v14312,
       maskMove483)]⟩,
     ⟨(blockIndex 11), (blockIndex 128), mark11, mark128, template59, [
       (EN.Certificate.SharedKeys.v12209, maskMove196), (EN.Certificate.SharedKeys.v14155,
       maskMove483)]⟩,
     ⟨(blockIndex 11), (blockIndex 131), mark11, mark131, template59, [
       (EN.Certificate.SharedKeys.v12222, maskMove196), (EN.Certificate.SharedKeys.v14200,
       maskMove483)]⟩,
     ⟨(blockIndex 11), (blockIndex 132), mark11, mark132, template60, [
       (EN.Certificate.SharedKeys.v02101, maskMove4)]⟩,
     ⟨(blockIndex 11), (blockIndex 134), mark11, mark134, template60, [
       (EN.Certificate.SharedKeys.v02213, maskMove4)]⟩,
     ⟨(blockIndex 11), (blockIndex 135), mark11, mark135, template60, [
       (EN.Certificate.SharedKeys.v02233, maskMove4)]⟩,
     ⟨(blockIndex 12), (blockIndex 12), mark12, mark12, template21, [
       (EN.Certificate.SharedKeys.v00578, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 13), mark12, mark13, template22, [
       (EN.Certificate.SharedKeys.v02259, maskMove4)]⟩,
     ⟨(blockIndex 12), (blockIndex 14), mark12, mark14, template21, [
       (EN.Certificate.SharedKeys.v00637, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 15), mark12, mark15, template22, [
       (EN.Certificate.SharedKeys.v02275, maskMove4)]⟩,
     ⟨(blockIndex 12), (blockIndex 16), mark12, mark16, template23, [
       (EN.Certificate.SharedKeys.v00625, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 17), mark12, mark17, template24, [
       (EN.Certificate.SharedKeys.v01546, maskMove7)]⟩] (by checked_rfl)

end Representatives0800

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives0832


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 18), mark12, mark18, template23, [
      (EN.Certificate.SharedKeys.v00669, maskMove1)]⟩,
     ⟨(blockIndex 12), (blockIndex 19), mark12, mark19, template24, [
       (EN.Certificate.SharedKeys.v01604, maskMove7)]⟩,
     ⟨(blockIndex 12), (blockIndex 20), mark12, mark20, template23, [
       (EN.Certificate.SharedKeys.v00562, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 21), mark12, mark21, template24, [
       (EN.Certificate.SharedKeys.v01467, maskMove7)]⟩,
     ⟨(blockIndex 12), (blockIndex 22), mark12, mark22, template23, [
       (EN.Certificate.SharedKeys.v00597, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 23), mark12, mark23, template24, [
       (EN.Certificate.SharedKeys.v01525, maskMove7)]⟩,
     ⟨(blockIndex 12), (blockIndex 24), mark12, mark24, template24, [
       (EN.Certificate.SharedKeys.v01562, maskMove7)]⟩,
     ⟨(blockIndex 12), (blockIndex 25), mark12, mark25, template23, [
       (EN.Certificate.SharedKeys.v00646, maskMove3)]⟩,
     ⟨(blockIndex 12), (blockIndex 26), mark12, mark26, template24, [
       (EN.Certificate.SharedKeys.v01583, maskMove7)]⟩,
     ⟨(blockIndex 12), (blockIndex 27), mark12, mark27, template25, [
       (EN.Certificate.SharedKeys.v02833, maskMove8)]⟩,
     ⟨(blockIndex 12), (blockIndex 28), mark12, mark28, template25, [
       (EN.Certificate.SharedKeys.v02972, maskMove8)]⟩,
     ⟨(blockIndex 12), (blockIndex 29), mark12, mark29, template25, [
       (EN.Certificate.SharedKeys.v02993, maskMove8)]⟩,
     ⟨(blockIndex 12), (blockIndex 30), mark12, mark30, template25, [
       (EN.Certificate.SharedKeys.v02849, maskMove9)]⟩,
     ⟨(blockIndex 12), (blockIndex 31), mark12, mark31, template25, [
       (EN.Certificate.SharedKeys.v02938, maskMove8)]⟩,
     ⟨(blockIndex 12), (blockIndex 32), mark12, mark32, template25, [
       (EN.Certificate.SharedKeys.v02952, maskMove9)]⟩,
     ⟨(blockIndex 12), (blockIndex 33), mark12, mark33, template25, [
       (EN.Certificate.SharedKeys.v03014, maskMove8)]⟩,
     ⟨(blockIndex 12), (blockIndex 34), mark12, mark34, template26, [
       (EN.Certificate.SharedKeys.v00618, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 35), mark12, mark35, template27, [
       (EN.Certificate.SharedKeys.v01683, maskMove11)]⟩,
     ⟨(blockIndex 12), (blockIndex 36), mark12, mark36, template26, [
       (EN.Certificate.SharedKeys.v00666, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 37), mark12, mark37, template27, [
       (EN.Certificate.SharedKeys.v01608, maskMove10)]⟩,
     ⟨(blockIndex 12), (blockIndex 38), mark12, mark38, template26, [
       (EN.Certificate.SharedKeys.v00552, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 39), mark12, mark39, template27, [
       (EN.Certificate.SharedKeys.v01504, maskMove11)]⟩,
     ⟨(blockIndex 12), (blockIndex 40), mark12, mark40, template26, [
       (EN.Certificate.SharedKeys.v00587, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 41), mark12, mark41, template27, [
       (EN.Certificate.SharedKeys.v01662, maskMove11)]⟩,
     ⟨(blockIndex 12), (blockIndex 42), mark12, mark42, template26, [
       (EN.Certificate.SharedKeys.v00646, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 43), mark12, mark43, template27, [
       (EN.Certificate.SharedKeys.v01583, maskMove11)]⟩,
     ⟨(blockIndex 12), (blockIndex 44), mark12, mark44, template27, [
       (EN.Certificate.SharedKeys.v01641, maskMove11)]⟩,
     ⟨(blockIndex 12), (blockIndex 45), mark12, mark45, template28, [
       (EN.Certificate.SharedKeys.v03043, maskMove13)]⟩,
     ⟨(blockIndex 12), (blockIndex 46), mark12, mark46, template28, [
       (EN.Certificate.SharedKeys.v02917, maskMove12)]⟩,
     ⟨(blockIndex 12), (blockIndex 47), mark12, mark47, template28, [
       (EN.Certificate.SharedKeys.v03083, maskMove13)]⟩,
     ⟨(blockIndex 12), (blockIndex 48), mark12, mark48, template28, [
       (EN.Certificate.SharedKeys.v02891, maskMove13)]⟩,
     ⟨(blockIndex 12), (blockIndex 49), mark12, mark49, template28, [
       (EN.Certificate.SharedKeys.v03064, maskMove13)]⟩] (by checked_rfl)

end Representatives0832

namespace Representatives0864


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 50), mark12, mark50, template28, [
      (EN.Certificate.SharedKeys.v03014, maskMove12)]⟩,
     ⟨(blockIndex 12), (blockIndex 51), mark12, mark51, template28, [
       (EN.Certificate.SharedKeys.v02988, maskMove13)]⟩,
     ⟨(blockIndex 12), (blockIndex 52), mark12, mark52, template29, [
       (EN.Certificate.SharedKeys.v01796, maskMove18)]⟩,
     ⟨(blockIndex 12), (blockIndex 53), mark12, mark53, template29, [
       (EN.Certificate.SharedKeys.v01824, maskMove18)]⟩,
     ⟨(blockIndex 12), (blockIndex 54), mark12, mark54, template29, [
       (EN.Certificate.SharedKeys.v01761, maskMove22)]⟩,
     ⟨(blockIndex 12), (blockIndex 55), mark12, mark55, template29, [
       (EN.Certificate.SharedKeys.v01777, maskMove22)]⟩,
     ⟨(blockIndex 12), (blockIndex 56), mark12, mark56, template29, [
       (EN.Certificate.SharedKeys.v01793, maskMove23)]⟩,
     ⟨(blockIndex 12), (blockIndex 57), mark12, mark57, template29, [
       (EN.Certificate.SharedKeys.v01809, maskMove22)]⟩,
     ⟨(blockIndex 12), (blockIndex 58), mark12, mark58, template29, [
       (EN.Certificate.SharedKeys.v01821, maskMove22)]⟩,
     ⟨(blockIndex 12), (blockIndex 59), mark12, mark59, template30, [
       (EN.Certificate.SharedKeys.v03381, maskMove26)]⟩,
     ⟨(blockIndex 12), (blockIndex 60), mark12, mark60, template30, [
       (EN.Certificate.SharedKeys.v03431, maskMove27)]⟩,
     ⟨(blockIndex 12), (blockIndex 61), mark12, mark61, template30, [
       (EN.Certificate.SharedKeys.v03497, maskMove28)]⟩,
     ⟨(blockIndex 12), (blockIndex 62), mark12, mark62, template30, [
       (EN.Certificate.SharedKeys.v03312, maskMove28)]⟩,
     ⟨(blockIndex 12), (blockIndex 63), mark12, mark63, template30, [
       (EN.Certificate.SharedKeys.v03469, maskMove28)]⟩,
     ⟨(blockIndex 12), (blockIndex 64), mark12, mark64, template30, [
       (EN.Certificate.SharedKeys.v03377, maskMove28)]⟩,
     ⟨(blockIndex 12), (blockIndex 65), mark12, mark65, template30, [
       (EN.Certificate.SharedKeys.v03485, maskMove28)]⟩,
     ⟨(blockIndex 12), (blockIndex 66), mark12, mark66, template30, [
       (EN.Certificate.SharedKeys.v03427, maskMove29)]⟩,
     ⟨(blockIndex 12), (blockIndex 67), mark12, mark67, template31, [
       (EN.Certificate.SharedKeys.v00615, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 68), mark12, mark68, template32, [
       (EN.Certificate.SharedKeys.v02112, maskMove30)]⟩,
     ⟨(blockIndex 12), (blockIndex 69), mark12, mark69, template31, [
       (EN.Certificate.SharedKeys.v00663, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 70), mark12, mark70, template32, [
       (EN.Certificate.SharedKeys.v02133, maskMove30)]⟩,
     ⟨(blockIndex 12), (blockIndex 71), mark12, mark71, template31, [
       (EN.Certificate.SharedKeys.v00546, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 72), mark12, mark72, template32, [
       (EN.Certificate.SharedKeys.v02091, maskMove30)]⟩,
     ⟨(blockIndex 12), (blockIndex 73), mark12, mark73, template31, [
       (EN.Certificate.SharedKeys.v00581, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 74), mark12, mark74, template32, [
       (EN.Certificate.SharedKeys.v02033, maskMove30)]⟩,
     ⟨(blockIndex 12), (blockIndex 75), mark12, mark75, template31, [
       (EN.Certificate.SharedKeys.v00640, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 76), mark12, mark76, template32, [
       (EN.Certificate.SharedKeys.v02054, maskMove30)]⟩,
     ⟨(blockIndex 12), (blockIndex 77), mark12, mark77, template32, [
       (EN.Certificate.SharedKeys.v02070, maskMove30)]⟩,
     ⟨(blockIndex 12), (blockIndex 78), mark12, mark78, template33, [
       (EN.Certificate.SharedKeys.v03161, maskMove34)]⟩,
     ⟨(blockIndex 12), (blockIndex 79), mark12, mark79, template33, [
       (EN.Certificate.SharedKeys.v03174, maskMove34)]⟩,
     ⟨(blockIndex 12), (blockIndex 80), mark12, mark80, template33, [
       (EN.Certificate.SharedKeys.v03190, maskMove34)]⟩,
     ⟨(blockIndex 12), (blockIndex 81), mark12, mark81, template33, [
       (EN.Certificate.SharedKeys.v03211, maskMove34)]⟩] (by checked_rfl)

end Representatives0864

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives0896


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 82), mark12, mark82, template33, [
      (EN.Certificate.SharedKeys.v03103, maskMove34)]⟩,
     ⟨(blockIndex 12), (blockIndex 83), mark12, mark83, template33, [
       (EN.Certificate.SharedKeys.v03120, maskMove34)]⟩,
     ⟨(blockIndex 12), (blockIndex 84), mark12, mark84, template33, [
       (EN.Certificate.SharedKeys.v03140, maskMove34)]⟩,
     ⟨(blockIndex 12), (blockIndex 85), mark12, mark85, template34, [
       (EN.Certificate.SharedKeys.v02824, maskMove36)]⟩,
     ⟨(blockIndex 12), (blockIndex 86), mark12, mark86, template34, [
       (EN.Certificate.SharedKeys.v02908, maskMove36)]⟩,
     ⟨(blockIndex 12), (blockIndex 87), mark12, mark87, template34, [
       (EN.Certificate.SharedKeys.v02808, maskMove37)]⟩,
     ⟨(blockIndex 12), (blockIndex 88), mark12, mark88, template34, [
       (EN.Certificate.SharedKeys.v02790, maskMove36)]⟩,
     ⟨(blockIndex 12), (blockIndex 89), mark12, mark89, template34, [
       (EN.Certificate.SharedKeys.v02845, maskMove36)]⟩,
     ⟨(blockIndex 12), (blockIndex 90), mark12, mark90, template34, [
       (EN.Certificate.SharedKeys.v02866, maskMove36)]⟩,
     ⟨(blockIndex 12), (blockIndex 91), mark12, mark91, template34, [
       (EN.Certificate.SharedKeys.v02887, maskMove36)]⟩,
     ⟨(blockIndex 12), (blockIndex 92), mark12, mark92, template35, [
       (EN.Certificate.SharedKeys.v03542, maskMove40)]⟩,
     ⟨(blockIndex 12), (blockIndex 93), mark12, mark93, template35, [
       (EN.Certificate.SharedKeys.v03591, maskMove40)]⟩,
     ⟨(blockIndex 12), (blockIndex 94), mark12, mark94, template35, [
       (EN.Certificate.SharedKeys.v03591, maskMove41)]⟩,
     ⟨(blockIndex 12), (blockIndex 95), mark12, mark95, template35, [
       (EN.Certificate.SharedKeys.v03550, maskMove44)]⟩,
     ⟨(blockIndex 12), (blockIndex 96), mark12, mark96, template35, [
       (EN.Certificate.SharedKeys.v03526, maskMove40)]⟩,
     ⟨(blockIndex 12), (blockIndex 97), mark12, mark97, template35, [
       (EN.Certificate.SharedKeys.v03550, maskMove45)]⟩,
     ⟨(blockIndex 12), (blockIndex 98), mark12, mark98, template35, [
       (EN.Certificate.SharedKeys.v03570, maskMove40)]⟩,
     ⟨(blockIndex 12), (blockIndex 99), mark12, mark99, template35, [
       (EN.Certificate.SharedKeys.v03570, maskMove41)]⟩,
     ⟨(blockIndex 12), (blockIndex 100), mark12, mark100, template36, [
       (EN.Certificate.SharedKeys.v03036, maskMove47)]⟩,
     ⟨(blockIndex 12), (blockIndex 101), mark12, mark101, template36, [
       (EN.Certificate.SharedKeys.v02963, maskMove46)]⟩,
     ⟨(blockIndex 12), (blockIndex 102), mark12, mark102, template36, [
       (EN.Certificate.SharedKeys.v02863, maskMove47)]⟩,
     ⟨(blockIndex 12), (blockIndex 103), mark12, mark103, template36, [
       (EN.Certificate.SharedKeys.v03023, maskMove47)]⟩,
     ⟨(blockIndex 12), (blockIndex 104), mark12, mark104, template36, [
       (EN.Certificate.SharedKeys.v02866, maskMove46)]⟩,
     ⟨(blockIndex 12), (blockIndex 105), mark12, mark105, template36, [
       (EN.Certificate.SharedKeys.v02960, maskMove47)]⟩,
     ⟨(blockIndex 12), (blockIndex 106), mark12, mark106, template36, [
       (EN.Certificate.SharedKeys.v03039, maskMove46)]⟩,
     ⟨(blockIndex 12), (blockIndex 107), mark12, mark107, template37, [
       (EN.Certificate.SharedKeys.v03618, maskMove54)]⟩,
     ⟨(blockIndex 12), (blockIndex 108), mark12, mark108, template37, [
       (EN.Certificate.SharedKeys.v03596, maskMove48)]⟩,
     ⟨(blockIndex 12), (blockIndex 109), mark12, mark109, template37, [
       (EN.Certificate.SharedKeys.v03634, maskMove54)]⟩,
     ⟨(blockIndex 12), (blockIndex 110), mark12, mark110, template37, [
       (EN.Certificate.SharedKeys.v03563, maskMove54)]⟩,
     ⟨(blockIndex 12), (blockIndex 111), mark12, mark111, template37, [
       (EN.Certificate.SharedKeys.v03605, maskMove54)]⟩,
     ⟨(blockIndex 12), (blockIndex 112), mark12, mark112, template37, [
       (EN.Certificate.SharedKeys.v03570, maskMove50)]⟩,
     ⟨(blockIndex 12), (blockIndex 113), mark12, mark113, template37, [
       (EN.Certificate.SharedKeys.v03584, maskMove55)]⟩] (by checked_rfl)

end Representatives0896

namespace Representatives0928


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 114), mark12, mark114, template37, [
      (EN.Certificate.SharedKeys.v03622, maskMove50)]⟩,
     ⟨(blockIndex 12), (blockIndex 115), mark12, mark115, template38, [
       (EN.Certificate.SharedKeys.v03374, maskMove56)]⟩,
     ⟨(blockIndex 12), (blockIndex 116), mark12, mark116, template38, [
       (EN.Certificate.SharedKeys.v03424, maskMove56)]⟩,
     ⟨(blockIndex 12), (blockIndex 117), mark12, mark117, template38, [
       (EN.Certificate.SharedKeys.v03288, maskMove56)]⟩,
     ⟨(blockIndex 12), (blockIndex 118), mark12, mark118, template38, [
       (EN.Certificate.SharedKeys.v03337, maskMove56)]⟩,
     ⟨(blockIndex 12), (blockIndex 119), mark12, mark119, template38, [
       (EN.Certificate.SharedKeys.v03358, maskMove56)]⟩,
     ⟨(blockIndex 12), (blockIndex 120), mark12, mark120, template38, [
       (EN.Certificate.SharedKeys.v03395, maskMove56)]⟩,
     ⟨(blockIndex 12), (blockIndex 121), mark12, mark121, template38, [
       (EN.Certificate.SharedKeys.v03411, maskMove56)]⟩,
     ⟨(blockIndex 12), (blockIndex 122), mark12, mark122, template38, [
       (EN.Certificate.SharedKeys.v03445, maskMove56)]⟩,
     ⟨(blockIndex 12), (blockIndex 123), mark12, mark123, template39, [
       (EN.Certificate.SharedKeys.v03720, maskMove66)]⟩,
     ⟨(blockIndex 12), (blockIndex 124), mark12, mark124, template39, [
       (EN.Certificate.SharedKeys.v03748, maskMove66)]⟩,
     ⟨(blockIndex 12), (blockIndex 125), mark12, mark125, template39, [
       (EN.Certificate.SharedKeys.v03748, maskMove67)]⟩,
     ⟨(blockIndex 12), (blockIndex 126), mark12, mark126, template39, [
       (EN.Certificate.SharedKeys.v03667, maskMove66)]⟩,
     ⟨(blockIndex 12), (blockIndex 127), mark12, mark127, template39, [
       (EN.Certificate.SharedKeys.v03704, maskMove66)]⟩,
     ⟨(blockIndex 12), (blockIndex 128), mark12, mark128, template39, [
       (EN.Certificate.SharedKeys.v03667, maskMove67)]⟩,
     ⟨(blockIndex 12), (blockIndex 129), mark12, mark129, template39, [
       (EN.Certificate.SharedKeys.v03732, maskMove66)]⟩,
     ⟨(blockIndex 12), (blockIndex 130), mark12, mark130, template39, [
       (EN.Certificate.SharedKeys.v03688, maskMove71)]⟩,
     ⟨(blockIndex 12), (blockIndex 131), mark12, mark131, template39, [
       (EN.Certificate.SharedKeys.v03732, maskMove67)]⟩,
     ⟨(blockIndex 12), (blockIndex 132), mark12, mark132, template40, [
       (EN.Certificate.SharedKeys.v00612, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 133), mark12, mark133, template40, [
       (EN.Certificate.SharedKeys.v00660, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 134), mark12, mark134, template40, [
       (EN.Certificate.SharedKeys.v00542, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 135), mark12, mark135, template40, [
       (EN.Certificate.SharedKeys.v00577, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 136), mark12, mark136, template40, [
       (EN.Certificate.SharedKeys.v00636, maskMove2)]⟩,
     ⟨(blockIndex 13), (blockIndex 13), mark13, mark13, template41, [
       (EN.Certificate.SharedKeys.v04636, maskMove72), (EN.Certificate.SharedKeys.v12439,
       maskMove340)]⟩,
     ⟨(blockIndex 13), (blockIndex 15), mark13, mark15, template41, [
       (EN.Certificate.SharedKeys.v04641, maskMove72), (EN.Certificate.SharedKeys.v12444,
       maskMove340)]⟩,
     ⟨(blockIndex 13), (blockIndex 16), mark13, mark16, template43, [
       (EN.Certificate.SharedKeys.v02126, maskMove4)]⟩,
     ⟨(blockIndex 13), (blockIndex 17), mark13, mark17, template44, [
       (EN.Certificate.SharedKeys.v05232, maskMove74), (EN.Certificate.SharedKeys.v09872,
       maskMove342)]⟩,
     ⟨(blockIndex 13), (blockIndex 18), mark13, mark18, template43, [
       (EN.Certificate.SharedKeys.v02146, maskMove5)]⟩,
     ⟨(blockIndex 13), (blockIndex 19), mark13, mark19, template44, [
       (EN.Certificate.SharedKeys.v05323, maskMove74), (EN.Certificate.SharedKeys.v09956,
       maskMove342)]⟩,
     ⟨(blockIndex 13), (blockIndex 20), mark13, mark20, template43, [
       (EN.Certificate.SharedKeys.v02237, maskMove4)]⟩,
     ⟨(blockIndex 13), (blockIndex 21), mark13, mark21, template44, [
       (EN.Certificate.SharedKeys.v05274, maskMove74), (EN.Certificate.SharedKeys.v09823,
       maskMove342)]⟩,
     ⟨(blockIndex 13), (blockIndex 22), mark13, mark22, template43, [
       (EN.Certificate.SharedKeys.v02258, maskMove4)]⟩] (by checked_rfl)

end Representatives0928

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives0960


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 23), mark13, mark23, template44, [
      (EN.Certificate.SharedKeys.v05309, maskMove74), (EN.Certificate.SharedKeys.v09949,
      maskMove342)]⟩,
     ⟨(blockIndex 13), (blockIndex 24), mark13, mark24, template44, [
       (EN.Certificate.SharedKeys.v05316, maskMove74), (EN.Certificate.SharedKeys.v09914,
       maskMove342)]⟩,
     ⟨(blockIndex 13), (blockIndex 25), mark13, mark25, template43, [
       (EN.Certificate.SharedKeys.v02274, maskMove5)]⟩,
     ⟨(blockIndex 13), (blockIndex 26), mark13, mark26, template44, [
       (EN.Certificate.SharedKeys.v05337, maskMove74), (EN.Certificate.SharedKeys.v09963,
       maskMove342)]⟩,
     ⟨(blockIndex 13), (blockIndex 27), mark13, mark27, template45, [
       (EN.Certificate.SharedKeys.v06444, maskMove75), (EN.Certificate.SharedKeys.v12661,
       maskMove344)]⟩,
     ⟨(blockIndex 13), (blockIndex 28), mark13, mark28, template45, [
       (EN.Certificate.SharedKeys.v06493, maskMove75), (EN.Certificate.SharedKeys.v12702,
       maskMove343)]⟩,
     ⟨(blockIndex 13), (blockIndex 29), mark13, mark29, template45, [
       (EN.Certificate.SharedKeys.v06535, maskMove75), (EN.Certificate.SharedKeys.v12638,
       maskMove343)]⟩,
     ⟨(blockIndex 13), (blockIndex 30), mark13, mark30, template45, [
       (EN.Certificate.SharedKeys.v06598, maskMove75), (EN.Certificate.SharedKeys.v12611,
       maskMove344)]⟩,
     ⟨(blockIndex 13), (blockIndex 31), mark13, mark31, template45, [
       (EN.Certificate.SharedKeys.v06619, maskMove75), (EN.Certificate.SharedKeys.v12714,
       maskMove344)]⟩,
     ⟨(blockIndex 13), (blockIndex 32), mark13, mark32, template45, [
       (EN.Certificate.SharedKeys.v06626, maskMove75), (EN.Certificate.SharedKeys.v12682,
       maskMove344)]⟩,
     ⟨(blockIndex 13), (blockIndex 33), mark13, mark33, template45, [
       (EN.Certificate.SharedKeys.v06633, maskMove75), (EN.Certificate.SharedKeys.v12721,
       maskMove344)]⟩,
     ⟨(blockIndex 13), (blockIndex 34), mark13, mark34, template46, [
       (EN.Certificate.SharedKeys.v02125, maskMove4)]⟩,
     ⟨(blockIndex 13), (blockIndex 35), mark13, mark35, template47, [
       (EN.Certificate.SharedKeys.v05386, maskMove84), (EN.Certificate.SharedKeys.v09991,
       maskMove353)]⟩,
     ⟨(blockIndex 13), (blockIndex 36), mark13, mark36, template46, [
       (EN.Certificate.SharedKeys.v02147, maskMove5)]⟩,
     ⟨(blockIndex 13), (blockIndex 37), mark13, mark37, template47, [
       (EN.Certificate.SharedKeys.v05260, maskMove84), (EN.Certificate.SharedKeys.v09886,
       maskMove353)]⟩,
     ⟨(blockIndex 13), (blockIndex 38), mark13, mark38, template46, [
       (EN.Certificate.SharedKeys.v02236, maskMove4)]⟩,
     ⟨(blockIndex 13), (blockIndex 39), mark13, mark39, template47, [
       (EN.Certificate.SharedKeys.v05302, maskMove84), (EN.Certificate.SharedKeys.v09837,
       maskMove353)]⟩,
     ⟨(blockIndex 13), (blockIndex 40), mark13, mark40, template46, [
       (EN.Certificate.SharedKeys.v02257, maskMove4)]⟩,
     ⟨(blockIndex 13), (blockIndex 41), mark13, mark41, template47, [
       (EN.Certificate.SharedKeys.v05407, maskMove84), (EN.Certificate.SharedKeys.v10012,
       maskMove353)]⟩,
     ⟨(blockIndex 13), (blockIndex 42), mark13, mark42, template46, [
       (EN.Certificate.SharedKeys.v02274, maskMove4)]⟩,
     ⟨(blockIndex 13), (blockIndex 43), mark13, mark43, template47, [
       (EN.Certificate.SharedKeys.v05337, maskMove84), (EN.Certificate.SharedKeys.v09963,
       maskMove353)]⟩,
     ⟨(blockIndex 13), (blockIndex 44), mark13, mark44, template47, [
       (EN.Certificate.SharedKeys.v05365, maskMove84), (EN.Certificate.SharedKeys.v09928,
       maskMove353)]⟩,
     ⟨(blockIndex 13), (blockIndex 45), mark13, mark45, template48, [
       (EN.Certificate.SharedKeys.v06507, maskMove85), (EN.Certificate.SharedKeys.v12709,
       maskMove354)]⟩,
     ⟨(blockIndex 13), (blockIndex 46), mark13, mark46, template48, [
       (EN.Certificate.SharedKeys.v06458, maskMove85), (EN.Certificate.SharedKeys.v12668,
       maskMove355)]⟩,
     ⟨(blockIndex 13), (blockIndex 47), mark13, mark47, template48, [
       (EN.Certificate.SharedKeys.v06549, maskMove85), (EN.Certificate.SharedKeys.v12645,
       maskMove354)]⟩,
     ⟨(blockIndex 13), (blockIndex 48), mark13, mark48, template48, [
       (EN.Certificate.SharedKeys.v06612, maskMove85), (EN.Certificate.SharedKeys.v12625,
       maskMove355)]⟩,
     ⟨(blockIndex 13), (blockIndex 49), mark13, mark49, template48, [
       (EN.Certificate.SharedKeys.v06654, maskMove85), (EN.Certificate.SharedKeys.v12739,
       maskMove355)]⟩,
     ⟨(blockIndex 13), (blockIndex 50), mark13, mark50, template48, [
       (EN.Certificate.SharedKeys.v06633, maskMove85), (EN.Certificate.SharedKeys.v12721,
       maskMove355)]⟩,
     ⟨(blockIndex 13), (blockIndex 51), mark13, mark51, template48, [
       (EN.Certificate.SharedKeys.v06647, maskMove85), (EN.Certificate.SharedKeys.v12693,
       maskMove355)]⟩,
     ⟨(blockIndex 13), (blockIndex 52), mark13, mark52, template49, [
       (EN.Certificate.SharedKeys.v07507, maskMove97), (EN.Certificate.SharedKeys.v11011,
       maskMove363)]⟩,
     ⟨(blockIndex 13), (blockIndex 53), mark13, mark53, template49, [
       (EN.Certificate.SharedKeys.v07519, maskMove99), (EN.Certificate.SharedKeys.v11029,
       maskMove364)]⟩,
     ⟨(blockIndex 13), (blockIndex 54), mark13, mark54, template49, [
       (EN.Certificate.SharedKeys.v07489, maskMove97), (EN.Certificate.SharedKeys.v10985,
       maskMove365)]⟩] (by checked_rfl)

end Representatives0960

namespace Representatives0992


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 55), mark13, mark55, template49, [
      (EN.Certificate.SharedKeys.v07532, maskMove97), (EN.Certificate.SharedKeys.v11049,
      maskMove365)]⟩,
     ⟨(blockIndex 13), (blockIndex 56), mark13, mark56, template49, [
       (EN.Certificate.SharedKeys.v07538, maskMove97), (EN.Certificate.SharedKeys.v11010,
       maskMove365)]⟩,
     ⟨(blockIndex 13), (blockIndex 57), mark13, mark57, template49, [
       (EN.Certificate.SharedKeys.v07545, maskMove97), (EN.Certificate.SharedKeys.v11055,
       maskMove365)]⟩,
     ⟨(blockIndex 13), (blockIndex 58), mark13, mark58, template49, [
       (EN.Certificate.SharedKeys.v07550, maskMove97), (EN.Certificate.SharedKeys.v11028,
       maskMove366)]⟩,
     ⟨(blockIndex 13), (blockIndex 59), mark13, mark59, template50, [
       (EN.Certificate.SharedKeys.v08955, maskMove100), (EN.Certificate.SharedKeys.v13430,
       maskMove369)]⟩,
     ⟨(blockIndex 13), (blockIndex 60), mark13, mark60, template50, [
       (EN.Certificate.SharedKeys.v08969, maskMove101), (EN.Certificate.SharedKeys.v13440,
       maskMove370)]⟩,
     ⟨(blockIndex 13), (blockIndex 61), mark13, mark61, template50, [
       (EN.Certificate.SharedKeys.v09001, maskMove100), (EN.Certificate.SharedKeys.v13415,
       maskMove368)]⟩,
     ⟨(blockIndex 13), (blockIndex 62), mark13, mark62, template50, [
       (EN.Certificate.SharedKeys.v09047, maskMove100), (EN.Certificate.SharedKeys.v13404,
       maskMove371)]⟩,
     ⟨(blockIndex 13), (blockIndex 63), mark13, mark63, template50, [
       (EN.Certificate.SharedKeys.v09081, maskMove100), (EN.Certificate.SharedKeys.v13446,
       maskMove371)]⟩,
     ⟨(blockIndex 13), (blockIndex 64), mark13, mark64, template50, [
       (EN.Certificate.SharedKeys.v09061, maskMove100), (EN.Certificate.SharedKeys.v13429,
       maskMove371)]⟩,
     ⟨(blockIndex 13), (blockIndex 65), mark13, mark65, template50, [
       (EN.Certificate.SharedKeys.v09087, maskMove100), (EN.Certificate.SharedKeys.v13452,
       maskMove371)]⟩,
     ⟨(blockIndex 13), (blockIndex 66), mark13, mark66, template50, [
       (EN.Certificate.SharedKeys.v09074, maskMove101), (EN.Certificate.SharedKeys.v13439,
       maskMove372)]⟩,
     ⟨(blockIndex 13), (blockIndex 67), mark13, mark67, template51, [
       (EN.Certificate.SharedKeys.v02124, maskMove4)]⟩,
     ⟨(blockIndex 13), (blockIndex 68), mark13, mark68, template52, [
       (EN.Certificate.SharedKeys.v05845, maskMove135), (EN.Certificate.SharedKeys.v12784,
       maskMove401)]⟩,
     ⟨(blockIndex 13), (blockIndex 69), mark13, mark69, template51, [
       (EN.Certificate.SharedKeys.v02145, maskMove5)]⟩,
     ⟨(blockIndex 13), (blockIndex 70), mark13, mark70, template52, [
       (EN.Certificate.SharedKeys.v05849, maskMove135), (EN.Certificate.SharedKeys.v12788,
       maskMove401)]⟩,
     ⟨(blockIndex 13), (blockIndex 71), mark13, mark71, template51, [
       (EN.Certificate.SharedKeys.v02235, maskMove4)]⟩,
     ⟨(blockIndex 13), (blockIndex 72), mark13, mark72, template52, [
       (EN.Certificate.SharedKeys.v05862, maskMove135), (EN.Certificate.SharedKeys.v12793,
       maskMove401)]⟩,
     ⟨(blockIndex 13), (blockIndex 73), mark13, mark73, template51, [
       (EN.Certificate.SharedKeys.v02256, maskMove4)]⟩,
     ⟨(blockIndex 13), (blockIndex 74), mark13, mark74, template52, [
       (EN.Certificate.SharedKeys.v05826, maskMove135), (EN.Certificate.SharedKeys.v12750,
       maskMove401)]⟩,
     ⟨(blockIndex 13), (blockIndex 75), mark13, mark75, template51, [
       (EN.Certificate.SharedKeys.v02273, maskMove4)]⟩,
     ⟨(blockIndex 13), (blockIndex 76), mark13, mark76, template52, [
       (EN.Certificate.SharedKeys.v05832, maskMove135), (EN.Certificate.SharedKeys.v12756,
       maskMove401)]⟩,
     ⟨(blockIndex 13), (blockIndex 77), mark13, mark77, template52, [
       (EN.Certificate.SharedKeys.v05839, maskMove135), (EN.Certificate.SharedKeys.v12763,
       maskMove401)]⟩,
     ⟨(blockIndex 13), (blockIndex 78), mark13, mark78, template53, [
       (EN.Certificate.SharedKeys.v06688, maskMove137), (EN.Certificate.SharedKeys.v12914,
       maskMove403)]⟩,
     ⟨(blockIndex 13), (blockIndex 79), mark13, mark79, template53, [
       (EN.Certificate.SharedKeys.v06695, maskMove138), (EN.Certificate.SharedKeys.v12921,
       maskMove404)]⟩,
     ⟨(blockIndex 13), (blockIndex 80), mark13, mark80, template53, [
       (EN.Certificate.SharedKeys.v06728, maskMove137), (EN.Certificate.SharedKeys.v12867,
       maskMove403)]⟩,
     ⟨(blockIndex 13), (blockIndex 81), mark13, mark81, template53, [
       (EN.Certificate.SharedKeys.v06792, maskMove137), (EN.Certificate.SharedKeys.v13023,
       maskMove403)]⟩,
     ⟨(blockIndex 13), (blockIndex 82), mark13, mark82, template53, [
       (EN.Certificate.SharedKeys.v06772, maskMove137), (EN.Certificate.SharedKeys.v13010,
       maskMove403)]⟩,
     ⟨(blockIndex 13), (blockIndex 83), mark13, mark83, template53, [
       (EN.Certificate.SharedKeys.v06778, maskMove137), (EN.Certificate.SharedKeys.v13016,
       maskMove403)]⟩,
     ⟨(blockIndex 13), (blockIndex 84), mark13, mark84, template53, [
       (EN.Certificate.SharedKeys.v06785, maskMove137), (EN.Certificate.SharedKeys.v12978,
       maskMove403)]⟩,
     ⟨(blockIndex 13), (blockIndex 85), mark13, mark85, template54, [
       (EN.Certificate.SharedKeys.v08683, maskMove144), (EN.Certificate.SharedKeys.v13504,
       maskMove412)]⟩,
     ⟨(blockIndex 13), (blockIndex 86), mark13, mark86, template54, [
       (EN.Certificate.SharedKeys.v08732, maskMove144), (EN.Certificate.SharedKeys.v13551,
       maskMove412)]⟩] (by checked_rfl)

end Representatives0992

end EN.Certificate.ReplayFlagActions.Block338
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives1024


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 87), mark13, mark87, template54, [
      (EN.Certificate.SharedKeys.v08816, maskMove144), (EN.Certificate.SharedKeys.v13610,
      maskMove413)]⟩,
     ⟨(blockIndex 13), (blockIndex 88), mark13, mark88, template54, [
       (EN.Certificate.SharedKeys.v08809, maskMove144), (EN.Certificate.SharedKeys.v13605,
       maskMove412)]⟩,
     ⟨(blockIndex 13), (blockIndex 89), mark13, mark89, template54, [
       (EN.Certificate.SharedKeys.v08823, maskMove144), (EN.Certificate.SharedKeys.v13510,
       maskMove413)]⟩,
     ⟨(blockIndex 13), (blockIndex 90), mark13, mark90, template54, [
       (EN.Certificate.SharedKeys.v08830, maskMove144), (EN.Certificate.SharedKeys.v13617,
       maskMove412)]⟩,
     ⟨(blockIndex 13), (blockIndex 91), mark13, mark91, template54, [
       (EN.Certificate.SharedKeys.v08837, maskMove144), (EN.Certificate.SharedKeys.v13557,
       maskMove413)]⟩,
     ⟨(blockIndex 13), (blockIndex 92), mark13, mark92, template55, [
       (EN.Certificate.SharedKeys.v09202, maskMove145), (EN.Certificate.SharedKeys.v13707,
       maskMove414)]⟩,
     ⟨(blockIndex 13), (blockIndex 93), mark13, mark93, template55, [
       (EN.Certificate.SharedKeys.v09243, maskMove145), (EN.Certificate.SharedKeys.v13754,
       maskMove414)]⟩,
     ⟨(blockIndex 13), (blockIndex 94), mark13, mark94, template55, [
       (EN.Certificate.SharedKeys.v09243, maskMove146), (EN.Certificate.SharedKeys.v13655,
       maskMove414)]⟩,
     ⟨(blockIndex 13), (blockIndex 95), mark13, mark95, template55, [
       (EN.Certificate.SharedKeys.v09310, maskMove145), (EN.Certificate.SharedKeys.v13813,
       maskMove415)]⟩,
     ⟨(blockIndex 13), (blockIndex 96), mark13, mark96, template55, [
       (EN.Certificate.SharedKeys.v09303, maskMove145), (EN.Certificate.SharedKeys.v13808,
       maskMove414)]⟩,
     ⟨(blockIndex 13), (blockIndex 97), mark13, mark97, template55, [
       (EN.Certificate.SharedKeys.v09310, maskMove146), (EN.Certificate.SharedKeys.v13713,
       maskMove415)]⟩,
     ⟨(blockIndex 13), (blockIndex 98), mark13, mark98, template55, [
       (EN.Certificate.SharedKeys.v09317, maskMove145), (EN.Certificate.SharedKeys.v13820,
       maskMove414)]⟩,
     ⟨(blockIndex 13), (blockIndex 99), mark13, mark99, template55, [
       (EN.Certificate.SharedKeys.v09317, maskMove146), (EN.Certificate.SharedKeys.v13760,
       maskMove415)]⟩,
     ⟨(blockIndex 13), (blockIndex 100), mark13, mark100, template56, [
       (EN.Certificate.SharedKeys.v08753, maskMove183), (EN.Certificate.SharedKeys.v13565,
       maskMove466)]⟩,
     ⟨(blockIndex 13), (blockIndex 101), mark13, mark101, template56, [
       (EN.Certificate.SharedKeys.v08704, maskMove183), (EN.Certificate.SharedKeys.v13518,
       maskMove466)]⟩,
     ⟨(blockIndex 13), (blockIndex 102), mark13, mark102, template56, [
       (EN.Certificate.SharedKeys.v08858, maskMove183), (EN.Certificate.SharedKeys.v13616,
       maskMove467)]⟩,
     ⟨(blockIndex 13), (blockIndex 103), mark13, mark103, template56, [
       (EN.Certificate.SharedKeys.v08893, maskMove183), (EN.Certificate.SharedKeys.v13622,
       maskMove467)]⟩,
     ⟨(blockIndex 13), (blockIndex 104), mark13, mark104, template56, [
       (EN.Certificate.SharedKeys.v08830, maskMove183), (EN.Certificate.SharedKeys.v13617,
       maskMove466)]⟩,
     ⟨(blockIndex 13), (blockIndex 105), mark13, mark105, template56, [
       (EN.Certificate.SharedKeys.v08879, maskMove183), (EN.Certificate.SharedKeys.v13517,
       maskMove467)]⟩,
     ⟨(blockIndex 13), (blockIndex 106), mark13, mark106, template56, [
       (EN.Certificate.SharedKeys.v08900, maskMove183), (EN.Certificate.SharedKeys.v13564,
       maskMove467)]⟩,
     ⟨(blockIndex 13), (blockIndex 107), mark13, mark107, template57, [
       (EN.Certificate.SharedKeys.v09264, maskMove184), (EN.Certificate.SharedKeys.v13768,
       maskMove468)]⟩,
     ⟨(blockIndex 13), (blockIndex 108), mark13, mark108, template57, [
       (EN.Certificate.SharedKeys.v09216, maskMove184), (EN.Certificate.SharedKeys.v13721,
       maskMove468)]⟩,
     ⟨(blockIndex 13), (blockIndex 109), mark13, mark109, template57, [
       (EN.Certificate.SharedKeys.v09271, maskMove185), (EN.Certificate.SharedKeys.v13660,
       maskMove469)]⟩,
     ⟨(blockIndex 13), (blockIndex 110), mark13, mark110, template57, [
       (EN.Certificate.SharedKeys.v09337, maskMove184), (EN.Certificate.SharedKeys.v13819,
       maskMove469)]⟩,
     ⟨(blockIndex 13), (blockIndex 111), mark13, mark111, template57, [
       (EN.Certificate.SharedKeys.v09351, maskMove184), (EN.Certificate.SharedKeys.v13825,
       maskMove469)]⟩,
     ⟨(blockIndex 13), (blockIndex 112), mark13, mark112, template57, [
       (EN.Certificate.SharedKeys.v09317, maskMove184), (EN.Certificate.SharedKeys.v13820,
       maskMove468)]⟩,
     ⟨(blockIndex 13), (blockIndex 113), mark13, mark113, template57, [
       (EN.Certificate.SharedKeys.v09344, maskMove185), (EN.Certificate.SharedKeys.v13720,
       maskMove469)]⟩,
     ⟨(blockIndex 13), (blockIndex 114), mark13, mark114, template57, [
       (EN.Certificate.SharedKeys.v09357, maskMove184), (EN.Certificate.SharedKeys.v13767,
       maskMove469)]⟩,
     ⟨(blockIndex 13), (blockIndex 115), mark13, mark115, template58, [
       (EN.Certificate.SharedKeys.v12048, maskMove193), (EN.Certificate.SharedKeys.v13997,
       maskMove481)]⟩,
     ⟨(blockIndex 13), (blockIndex 116), mark13, mark116, template58, [
       (EN.Certificate.SharedKeys.v12055, maskMove195), (EN.Certificate.SharedKeys.v14004,
       maskMove482)]⟩,
     ⟨(blockIndex 13), (blockIndex 117), mark13, mark117, template58, [
       (EN.Certificate.SharedKeys.v12095, maskMove193), (EN.Certificate.SharedKeys.v14036,
       maskMove481)]⟩,
     ⟨(blockIndex 13), (blockIndex 118), mark13, mark118, template58, [
       (EN.Certificate.SharedKeys.v12107, maskMove193), (EN.Certificate.SharedKeys.v14043,
       maskMove481)]⟩] (by checked_rfl)

end Representatives1024

namespace Representatives1056


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 119), mark13, mark119, template58, [
      (EN.Certificate.SharedKeys.v12113, maskMove193), (EN.Certificate.SharedKeys.v13886,
      maskMove481)]⟩,
     ⟨(blockIndex 13), (blockIndex 120), mark13, mark120, template58, [
       (EN.Certificate.SharedKeys.v12119, maskMove193), (EN.Certificate.SharedKeys.v14049,
       maskMove481)]⟩,
     ⟨(blockIndex 13), (blockIndex 121), mark13, mark121, template58, [
       (EN.Certificate.SharedKeys.v12124, maskMove193), (EN.Certificate.SharedKeys.v13893,
       maskMove482)]⟩,
     ⟨(blockIndex 13), (blockIndex 122), mark13, mark122, template58, [
       (EN.Certificate.SharedKeys.v12131, maskMove193), (EN.Certificate.SharedKeys.v13931,
       maskMove481)]⟩,
     ⟨(blockIndex 13), (blockIndex 123), mark13, mark123, template59, [
       (EN.Certificate.SharedKeys.v12167, maskMove196), (EN.Certificate.SharedKeys.v14273,
       maskMove483)]⟩,
     ⟨(blockIndex 13), (blockIndex 124), mark13, mark124, template59, [
       (EN.Certificate.SharedKeys.v12180, maskMove198), (EN.Certificate.SharedKeys.v14280,
       maskMove484)]⟩,
     ⟨(blockIndex 13), (blockIndex 125), mark13, mark125, template59, [
       (EN.Certificate.SharedKeys.v12180, maskMove199), (EN.Certificate.SharedKeys.v14100,
       maskMove483)]⟩,
     ⟨(blockIndex 13), (blockIndex 126), mark13, mark126, template59, [
       (EN.Certificate.SharedKeys.v12216, maskMove196), (EN.Certificate.SharedKeys.v14312,
       maskMove483)]⟩,
     ⟨(blockIndex 13), (blockIndex 127), mark13, mark127, template59, [
       (EN.Certificate.SharedKeys.v12228, maskMove196), (EN.Certificate.SharedKeys.v14319,
       maskMove483)]⟩,
     ⟨(blockIndex 13), (blockIndex 128), mark13, mark128, template59, [
       (EN.Certificate.SharedKeys.v12216, maskMove197), (EN.Certificate.SharedKeys.v14162,
       maskMove483)]⟩,
     ⟨(blockIndex 13), (blockIndex 129), mark13, mark129, template59, [
       (EN.Certificate.SharedKeys.v12234, maskMove196), (EN.Certificate.SharedKeys.v14325,
       maskMove483)]⟩,
     ⟨(blockIndex 13), (blockIndex 130), mark13, mark130, template59, [
       (EN.Certificate.SharedKeys.v12222, maskMove200), (EN.Certificate.SharedKeys.v14169,
       maskMove484)]⟩,
     ⟨(blockIndex 13), (blockIndex 131), mark13, mark131, template59, [
       (EN.Certificate.SharedKeys.v12234, maskMove197), (EN.Certificate.SharedKeys.v14207,
       maskMove483)]⟩,
     ⟨(blockIndex 13), (blockIndex 132), mark13, mark132, template60, [
       (EN.Certificate.SharedKeys.v02122, maskMove4)]⟩,
     ⟨(blockIndex 13), (blockIndex 133), mark13, mark133, template60, [
       (EN.Certificate.SharedKeys.v02143, maskMove5)]⟩,
     ⟨(blockIndex 13), (blockIndex 134), mark13, mark134, template60, [
       (EN.Certificate.SharedKeys.v02233, maskMove4)]⟩,
     ⟨(blockIndex 13), (blockIndex 135), mark13, mark135, template60, [
       (EN.Certificate.SharedKeys.v02254, maskMove4)]⟩,
     ⟨(blockIndex 13), (blockIndex 136), mark13, mark136, template60, [
       (EN.Certificate.SharedKeys.v02271, maskMove4)]⟩,
     ⟨(blockIndex 16), (blockIndex 16), mark16, mark16, template61, [
       (EN.Certificate.SharedKeys.v00607, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 17), mark16, mark17, template62, [
       (EN.Certificate.SharedKeys.v01538, maskMove6)]⟩,
     ⟨(blockIndex 16), (blockIndex 18), mark16, mark18, template61, [
       (EN.Certificate.SharedKeys.v00652, maskMove1)]⟩,
     ⟨(blockIndex 16), (blockIndex 19), mark16, mark19, template62, [
       (EN.Certificate.SharedKeys.v01596, maskMove6)]⟩,
     ⟨(blockIndex 16), (blockIndex 20), mark16, mark20, template61, [
       (EN.Certificate.SharedKeys.v00572, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 21), mark16, mark21, template62, [
       (EN.Certificate.SharedKeys.v01480, maskMove6)]⟩,
     ⟨(blockIndex 16), (blockIndex 22), mark16, mark22, template61, [
       (EN.Certificate.SharedKeys.v00631, maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 23), mark16, mark23, template62, [
       (EN.Certificate.SharedKeys.v01554, maskMove7)]⟩,
     ⟨(blockIndex 16), (blockIndex 24), mark16, mark24, template62, [
       (EN.Certificate.SharedKeys.v01575, maskMove6)]⟩,
     ⟨(blockIndex 16), (blockIndex 25), mark16, mark25, template61, [
       (EN.Certificate.SharedKeys.v00671, maskMove3)]⟩,
     ⟨(blockIndex 16), (blockIndex 26), mark16, mark26, template62, [
       (EN.Certificate.SharedKeys.v01617, maskMove6)]⟩,
     ⟨(blockIndex 16), (blockIndex 27), mark16, mark27, template63, [
       (EN.Certificate.SharedKeys.v02804, maskMove8)]⟩,
     ⟨(blockIndex 16), (blockIndex 28), mark16, mark28, template63, [
       (EN.Certificate.SharedKeys.v02880, maskMove8)]⟩,
     ⟨(blockIndex 16), (blockIndex 29), mark16, mark29, template63, [
       (EN.Certificate.SharedKeys.v02901, maskMove8)]⟩] (by checked_rfl)

end Representatives1056

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives1088


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 30), mark16, mark30, template63, [
      (EN.Certificate.SharedKeys.v02817, maskMove9)]⟩,
     ⟨(blockIndex 16), (blockIndex 31), mark16, mark31, template63, [
       (EN.Certificate.SharedKeys.v02838, maskMove8)]⟩,
     ⟨(blockIndex 16), (blockIndex 32), mark16, mark32, template63, [
       (EN.Certificate.SharedKeys.v02859, maskMove8)]⟩,
     ⟨(blockIndex 16), (blockIndex 33), mark16, mark33, template63, [
       (EN.Certificate.SharedKeys.v02922, maskMove8)]⟩,
     ⟨(blockIndex 16), (blockIndex 34), mark16, mark34, template64, [
       (EN.Certificate.SharedKeys.v00603, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 35), mark16, mark35, template65, [
       (EN.Certificate.SharedKeys.v01670, maskMove10)]⟩,
     ⟨(blockIndex 16), (blockIndex 36), mark16, mark36, template64, [
       (EN.Certificate.SharedKeys.v00656, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 37), mark16, mark37, template65, [
       (EN.Certificate.SharedKeys.v01591, maskMove10)]⟩,
     ⟨(blockIndex 16), (blockIndex 38), mark16, mark38, template64, [
       (EN.Certificate.SharedKeys.v00568, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 39), mark16, mark39, template65, [
       (EN.Certificate.SharedKeys.v01512, maskMove10)]⟩,
     ⟨(blockIndex 16), (blockIndex 40), mark16, mark40, template64, [
       (EN.Certificate.SharedKeys.v00628, maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 41), mark16, mark41, template65, [
       (EN.Certificate.SharedKeys.v01687, maskMove11)]⟩,
     ⟨(blockIndex 16), (blockIndex 42), mark16, mark42, template64, [
       (EN.Certificate.SharedKeys.v00675, maskMove3)]⟩,
     ⟨(blockIndex 16), (blockIndex 43), mark16, mark43, template65, [
       (EN.Certificate.SharedKeys.v01611, maskMove11)]⟩,
     ⟨(blockIndex 16), (blockIndex 44), mark16, mark44, template65, [
       (EN.Certificate.SharedKeys.v01649, maskMove10)]⟩,
     ⟨(blockIndex 16), (blockIndex 45), mark16, mark45, template66, [
       (EN.Certificate.SharedKeys.v03029, maskMove13)]⟩,
     ⟨(blockIndex 16), (blockIndex 46), mark16, mark46, template66, [
       (EN.Certificate.SharedKeys.v02874, maskMove12)]⟩,
     ⟨(blockIndex 16), (blockIndex 47), mark16, mark47, template66, [
       (EN.Certificate.SharedKeys.v03047, maskMove12)]⟩,
     ⟨(blockIndex 16), (blockIndex 48), mark16, mark48, template66, [
       (EN.Certificate.SharedKeys.v02874, maskMove13)]⟩,
     ⟨(blockIndex 16), (blockIndex 49), mark16, mark49, template66, [
       (EN.Certificate.SharedKeys.v03047, maskMove13)]⟩,
     ⟨(blockIndex 16), (blockIndex 50), mark16, mark50, template66, [
       (EN.Certificate.SharedKeys.v02971, maskMove12)]⟩,
     ⟨(blockIndex 16), (blockIndex 51), mark16, mark51, template66, [
       (EN.Certificate.SharedKeys.v02971, maskMove13)]⟩,
     ⟨(blockIndex 16), (blockIndex 52), mark16, mark52, template67, [
       (EN.Certificate.SharedKeys.v01788, maskMove14)]⟩,
     ⟨(blockIndex 16), (blockIndex 53), mark16, mark53, template67, [
       (EN.Certificate.SharedKeys.v01816, maskMove16)]⟩,
     ⟨(blockIndex 16), (blockIndex 54), mark16, mark54, template67, [
       (EN.Certificate.SharedKeys.v01772, maskMove14)]⟩,
     ⟨(blockIndex 16), (blockIndex 55), mark16, mark55, template67, [
       (EN.Certificate.SharedKeys.v01804, maskMove18)]⟩,
     ⟨(blockIndex 16), (blockIndex 56), mark16, mark56, template67, [
       (EN.Certificate.SharedKeys.v01804, maskMove19)]⟩,
     ⟨(blockIndex 16), (blockIndex 57), mark16, mark57, template67, [
       (EN.Certificate.SharedKeys.v01828, maskMove20)]⟩,
     ⟨(blockIndex 16), (blockIndex 58), mark16, mark58, template67, [
       (EN.Certificate.SharedKeys.v01828, maskMove21)]⟩,
     ⟨(blockIndex 16), (blockIndex 59), mark16, mark59, template68, [
       (EN.Certificate.SharedKeys.v03353, maskMove26)]⟩,
     ⟨(blockIndex 16), (blockIndex 60), mark16, mark60, template68, [
       (EN.Certificate.SharedKeys.v03406, maskMove27)]⟩,
     ⟨(blockIndex 16), (blockIndex 61), mark16, mark61, template68, [
       (EN.Certificate.SharedKeys.v03461, maskMove26)]⟩] (by checked_rfl)

end Representatives1088

namespace Representatives1120


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 62), mark16, mark62, template68, [
      (EN.Certificate.SharedKeys.v03304, maskMove26)]⟩,
     ⟨(blockIndex 16), (blockIndex 63), mark16, mark63, template68, [
       (EN.Certificate.SharedKeys.v03390, maskMove26)]⟩,
     ⟨(blockIndex 16), (blockIndex 64), mark16, mark64, template68, [
       (EN.Certificate.SharedKeys.v03369, maskMove28)]⟩,
     ⟨(blockIndex 16), (blockIndex 65), mark16, mark65, template68, [
       (EN.Certificate.SharedKeys.v03440, maskMove26)]⟩,
     ⟨(blockIndex 16), (blockIndex 66), mark16, mark66, template68, [
       (EN.Certificate.SharedKeys.v03418, maskMove29)]⟩,
     ⟨(blockIndex 16), (blockIndex 67), mark16, mark67, template69, [
       (EN.Certificate.SharedKeys.v00599, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 68), mark16, mark68, template70, [
       (EN.Certificate.SharedKeys.v02251, maskMove30)]⟩,
     ⟨(blockIndex 16), (blockIndex 69), mark16, mark69, template69, [
       (EN.Certificate.SharedKeys.v00648, maskMove1)]⟩,
     ⟨(blockIndex 16), (blockIndex 70), mark16, mark70, template70, [
       (EN.Certificate.SharedKeys.v02268, maskMove31)]⟩,
     ⟨(blockIndex 16), (blockIndex 71), mark16, mark71, template69, [
       (EN.Certificate.SharedKeys.v00564, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 72), mark16, mark72, template70, [
       (EN.Certificate.SharedKeys.v02230, maskMove30)]⟩,
     ⟨(blockIndex 16), (blockIndex 73), mark16, mark73, template69, [
       (EN.Certificate.SharedKeys.v00626, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 74), mark16, mark74, template70, [
       (EN.Certificate.SharedKeys.v02119, maskMove30)]⟩,
     ⟨(blockIndex 16), (blockIndex 75), mark16, mark75, template69, [
       (EN.Certificate.SharedKeys.v00668, maskMove3)]⟩,
     ⟨(blockIndex 16), (blockIndex 76), mark16, mark76, template70, [
       (EN.Certificate.SharedKeys.v02136, maskMove31)]⟩,
     ⟨(blockIndex 16), (blockIndex 77), mark16, mark77, template70, [
       (EN.Certificate.SharedKeys.v02193, maskMove30)]⟩,
     ⟨(blockIndex 16), (blockIndex 78), mark16, mark78, template71, [
       (EN.Certificate.SharedKeys.v03107, maskMove32)]⟩,
     ⟨(blockIndex 16), (blockIndex 79), mark16, mark79, template71, [
       (EN.Certificate.SharedKeys.v03123, maskMove33)]⟩,
     ⟨(blockIndex 16), (blockIndex 80), mark16, mark80, template71, [
       (EN.Certificate.SharedKeys.v03144, maskMove32)]⟩,
     ⟨(blockIndex 16), (blockIndex 81), mark16, mark81, template71, [
       (EN.Certificate.SharedKeys.v03215, maskMove32)]⟩,
     ⟨(blockIndex 16), (blockIndex 82), mark16, mark82, template71, [
       (EN.Certificate.SharedKeys.v03160, maskMove34)]⟩,
     ⟨(blockIndex 16), (blockIndex 83), mark16, mark83, template71, [
       (EN.Certificate.SharedKeys.v03172, maskMove35)]⟩,
     ⟨(blockIndex 16), (blockIndex 84), mark16, mark84, template71, [
       (EN.Certificate.SharedKeys.v03194, maskMove32)]⟩,
     ⟨(blockIndex 16), (blockIndex 85), mark16, mark85, template72, [
       (EN.Certificate.SharedKeys.v02941, maskMove36)]⟩,
     ⟨(blockIndex 16), (blockIndex 86), mark16, mark86, template72, [
       (EN.Certificate.SharedKeys.v03017, maskMove36)]⟩,
     ⟨(blockIndex 16), (blockIndex 87), mark16, mark87, template72, [
       (EN.Certificate.SharedKeys.v02856, maskMove37)]⟩,
     ⟨(blockIndex 16), (blockIndex 88), mark16, mark88, template72, [
       (EN.Certificate.SharedKeys.v02836, maskMove36)]⟩,
     ⟨(blockIndex 16), (blockIndex 89), mark16, mark89, template72, [
       (EN.Certificate.SharedKeys.v02955, maskMove37)]⟩,
     ⟨(blockIndex 16), (blockIndex 90), mark16, mark90, template72, [
       (EN.Certificate.SharedKeys.v02975, maskMove36)]⟩,
     ⟨(blockIndex 16), (blockIndex 91), mark16, mark91, template72, [
       (EN.Certificate.SharedKeys.v02996, maskMove36)]⟩,
     ⟨(blockIndex 16), (blockIndex 92), mark16, mark92, template73, [
       (EN.Certificate.SharedKeys.v03534, maskMove38)]⟩,
     ⟨(blockIndex 16), (blockIndex 93), mark16, mark93, template73, [
       (EN.Certificate.SharedKeys.v03580, maskMove38)]⟩] (by checked_rfl)

end Representatives1120

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives1152


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 94), mark16, mark94, template73, [
      (EN.Certificate.SharedKeys.v03580, maskMove39)]⟩,
     ⟨(blockIndex 16), (blockIndex 95), mark16, mark95, template73, [
       (EN.Certificate.SharedKeys.v03559, maskMove42)]⟩,
     ⟨(blockIndex 16), (blockIndex 96), mark16, mark96, template73, [
       (EN.Certificate.SharedKeys.v03546, maskMove40)]⟩,
     ⟨(blockIndex 16), (blockIndex 97), mark16, mark97, template73, [
       (EN.Certificate.SharedKeys.v03559, maskMove43)]⟩,
     ⟨(blockIndex 16), (blockIndex 98), mark16, mark98, template73, [
       (EN.Certificate.SharedKeys.v03601, maskMove38)]⟩,
     ⟨(blockIndex 16), (blockIndex 99), mark16, mark99, template73, [
       (EN.Certificate.SharedKeys.v03601, maskMove39)]⟩,
     ⟨(blockIndex 16), (blockIndex 100), mark16, mark100, template74, [
       (EN.Certificate.SharedKeys.v03066, maskMove47)]⟩,
     ⟨(blockIndex 16), (blockIndex 101), mark16, mark101, template74, [
       (EN.Certificate.SharedKeys.v03008, maskMove46)]⟩,
     ⟨(blockIndex 16), (blockIndex 102), mark16, mark102, template74, [
       (EN.Certificate.SharedKeys.v02893, maskMove47)]⟩,
     ⟨(blockIndex 16), (blockIndex 103), mark16, mark103, template74, [
       (EN.Certificate.SharedKeys.v03045, maskMove47)]⟩,
     ⟨(blockIndex 16), (blockIndex 104), mark16, mark104, template74, [
       (EN.Certificate.SharedKeys.v02911, maskMove46)]⟩,
     ⟨(blockIndex 16), (blockIndex 105), mark16, mark105, template74, [
       (EN.Certificate.SharedKeys.v02990, maskMove47)]⟩,
     ⟨(blockIndex 16), (blockIndex 106), mark16, mark106, template74, [
       (EN.Certificate.SharedKeys.v03082, maskMove46)]⟩,
     ⟨(blockIndex 16), (blockIndex 107), mark16, mark107, template75, [
       (EN.Certificate.SharedKeys.v03611, maskMove48)]⟩,
     ⟨(blockIndex 16), (blockIndex 108), mark16, mark108, template75, [
       (EN.Certificate.SharedKeys.v03573, maskMove48)]⟩,
     ⟨(blockIndex 16), (blockIndex 109), mark16, mark109, template75, [
       (EN.Certificate.SharedKeys.v03624, maskMove49)]⟩,
     ⟨(blockIndex 16), (blockIndex 110), mark16, mark110, template75, [
       (EN.Certificate.SharedKeys.v03573, maskMove52)]⟩,
     ⟨(blockIndex 16), (blockIndex 111), mark16, mark111, template75, [
       (EN.Certificate.SharedKeys.v03624, maskMove54)]⟩,
     ⟨(blockIndex 16), (blockIndex 112), mark16, mark112, template75, [
       (EN.Certificate.SharedKeys.v03590, maskMove50)]⟩,
     ⟨(blockIndex 16), (blockIndex 113), mark16, mark113, template75, [
       (EN.Certificate.SharedKeys.v03590, maskMove53)]⟩,
     ⟨(blockIndex 16), (blockIndex 114), mark16, mark114, template75, [
       (EN.Certificate.SharedKeys.v03636, maskMove51)]⟩,
     ⟨(blockIndex 16), (blockIndex 115), mark16, mark115, template76, [
       (EN.Certificate.SharedKeys.v03476, maskMove56)]⟩,
     ⟨(blockIndex 16), (blockIndex 116), mark16, mark116, template76, [
       (EN.Certificate.SharedKeys.v03488, maskMove58)]⟩,
     ⟨(blockIndex 16), (blockIndex 117), mark16, mark117, template76, [
       (EN.Certificate.SharedKeys.v03319, maskMove56)]⟩,
     ⟨(blockIndex 16), (blockIndex 118), mark16, mark118, template76, [
       (EN.Certificate.SharedKeys.v03388, maskMove56)]⟩,
     ⟨(blockIndex 16), (blockIndex 119), mark16, mark119, template76, [
       (EN.Certificate.SharedKeys.v03388, maskMove57)]⟩,
     ⟨(blockIndex 16), (blockIndex 120), mark16, mark120, template76, [
       (EN.Certificate.SharedKeys.v03433, maskMove58)]⟩,
     ⟨(blockIndex 16), (blockIndex 121), mark16, mark121, template76, [
       (EN.Certificate.SharedKeys.v03433, maskMove59)]⟩,
     ⟨(blockIndex 16), (blockIndex 122), mark16, mark122, template76, [
       (EN.Certificate.SharedKeys.v03504, maskMove56)]⟩,
     ⟨(blockIndex 16), (blockIndex 123), mark16, mark123, template77, [
       (EN.Certificate.SharedKeys.v03715, maskMove60)]⟩,
     ⟨(blockIndex 16), (blockIndex 124), mark16, mark124, template77, [
       (EN.Certificate.SharedKeys.v03742, maskMove62)]⟩,
     ⟨(blockIndex 16), (blockIndex 125), mark16, mark125, template77, [
       (EN.Certificate.SharedKeys.v03742, maskMove63)]⟩] (by checked_rfl)

end Representatives1152

namespace Representatives1184


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 126), mark16, mark126, template77, [
      (EN.Certificate.SharedKeys.v03682, maskMove60)]⟩,
     ⟨(blockIndex 16), (blockIndex 127), mark16, mark127, template77, [
       (EN.Certificate.SharedKeys.v03727, maskMove66)]⟩,
     ⟨(blockIndex 16), (blockIndex 128), mark16, mark128, template77, [
       (EN.Certificate.SharedKeys.v03682, maskMove61)]⟩,
     ⟨(blockIndex 16), (blockIndex 129), mark16, mark129, template77, [
       (EN.Certificate.SharedKeys.v03754, maskMove68)]⟩,
     ⟨(blockIndex 16), (blockIndex 130), mark16, mark130, template77, [
       (EN.Certificate.SharedKeys.v03694, maskMove65)]⟩,
     ⟨(blockIndex 16), (blockIndex 131), mark16, mark131, template77, [
       (EN.Certificate.SharedKeys.v03754, maskMove69)]⟩,
     ⟨(blockIndex 16), (blockIndex 132), mark16, mark132, template78, [
       (EN.Certificate.SharedKeys.v00598, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 133), mark16, mark133, template78, [
       (EN.Certificate.SharedKeys.v00647, maskMove1)]⟩,
     ⟨(blockIndex 16), (blockIndex 134), mark16, mark134, template78, [
       (EN.Certificate.SharedKeys.v00563, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 135), mark16, mark135, template78, [
       (EN.Certificate.SharedKeys.v00624, maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 136), mark16, mark136, template78, [
       (EN.Certificate.SharedKeys.v00665, maskMove3)]⟩,
     ⟨(blockIndex 17), (blockIndex 17), mark17, mark17, template79, [
       (EN.Certificate.SharedKeys.v04153, maskMove76), (EN.Certificate.SharedKeys.v07358,
       maskMove345)]⟩,
     ⟨(blockIndex 17), (blockIndex 18), mark17, mark18, template80, [
       (EN.Certificate.SharedKeys.v01596, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 19), mark17, mark19, template79, [
       (EN.Certificate.SharedKeys.v04171, maskMove76), (EN.Certificate.SharedKeys.v07369,
       maskMove345)]⟩,
     ⟨(blockIndex 17), (blockIndex 20), mark17, mark20, template80, [
       (EN.Certificate.SharedKeys.v01480, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 21), mark17, mark21, template79, [
       (EN.Certificate.SharedKeys.v04135, maskMove76), (EN.Certificate.SharedKeys.v07310,
       maskMove345)]⟩,
     ⟨(blockIndex 17), (blockIndex 22), mark17, mark22, template80, [
       (EN.Certificate.SharedKeys.v01554, maskMove7)]⟩,
     ⟨(blockIndex 17), (blockIndex 23), mark17, mark23, template79, [
       (EN.Certificate.SharedKeys.v04158, maskMove78), (EN.Certificate.SharedKeys.v07363,
       maskMove347)]⟩,
     ⟨(blockIndex 17), (blockIndex 24), mark17, mark24, template79, [
       (EN.Certificate.SharedKeys.v04165, maskMove77), (EN.Certificate.SharedKeys.v07338,
       maskMove346)]⟩,
     ⟨(blockIndex 17), (blockIndex 25), mark17, mark25, template80, [
       (EN.Certificate.SharedKeys.v01617, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 26), mark17, mark26, template79, [
       (EN.Certificate.SharedKeys.v04177, maskMove76), (EN.Certificate.SharedKeys.v07375,
       maskMove345)]⟩,
     ⟨(blockIndex 17), (blockIndex 27), mark17, mark27, template81, [
       (EN.Certificate.SharedKeys.v05691, maskMove80), (EN.Certificate.SharedKeys.v10114,
       maskMove349)]⟩,
     ⟨(blockIndex 17), (blockIndex 28), mark17, mark28, template81, [
       (EN.Certificate.SharedKeys.v05724, maskMove80), (EN.Certificate.SharedKeys.v10127,
       maskMove349)]⟩,
     ⟨(blockIndex 17), (blockIndex 29), mark17, mark29, template81, [
       (EN.Certificate.SharedKeys.v05731, maskMove80), (EN.Certificate.SharedKeys.v10127,
       maskMove350)]⟩,
     ⟨(blockIndex 17), (blockIndex 30), mark17, mark30, template81, [
       (EN.Certificate.SharedKeys.v05696, maskMove81), (EN.Certificate.SharedKeys.v10066,
       maskMove349)]⟩,
     ⟨(blockIndex 17), (blockIndex 31), mark17, mark31, template81, [
       (EN.Certificate.SharedKeys.v05703, maskMove80), (EN.Certificate.SharedKeys.v10120,
       maskMove350)]⟩,
     ⟨(blockIndex 17), (blockIndex 32), mark17, mark32, template81, [
       (EN.Certificate.SharedKeys.v05710, maskMove80), (EN.Certificate.SharedKeys.v10066,
       maskMove350)]⟩,
     ⟨(blockIndex 17), (blockIndex 33), mark17, mark33, template81, [
       (EN.Certificate.SharedKeys.v05738, maskMove80), (EN.Certificate.SharedKeys.v10134,
       maskMove349)]⟩,
     ⟨(blockIndex 17), (blockIndex 34), mark17, mark34, template82, [
       (EN.Certificate.SharedKeys.v01533, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 35), mark17, mark35, template83, [
       (EN.Certificate.SharedKeys.v04276, maskMove86), (EN.Certificate.SharedKeys.v07680,
       maskMove356)]⟩,
     ⟨(blockIndex 17), (blockIndex 37), mark17, mark37, template83, [
       (EN.Certificate.SharedKeys.v04295, maskMove86), (EN.Certificate.SharedKeys.v07693,
       maskMove356)]⟩,
     ⟨(blockIndex 17), (blockIndex 38), mark17, mark38, template82, [
       (EN.Certificate.SharedKeys.v01475, maskMove6)]⟩] (by checked_rfl)

end Representatives1184

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives1216


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 39), mark17, mark39, template83, [
      (EN.Certificate.SharedKeys.v04263, maskMove86), (EN.Certificate.SharedKeys.v07639,
      maskMove356)]⟩,
     ⟨(blockIndex 17), (blockIndex 40), mark17, mark40, template82, [
       (EN.Certificate.SharedKeys.v01550, maskMove7)]⟩,
     ⟨(blockIndex 17), (blockIndex 41), mark17, mark41, template83, [
       (EN.Certificate.SharedKeys.v04282, maskMove88), (EN.Certificate.SharedKeys.v07686,
       maskMove358)]⟩,
     ⟨(blockIndex 17), (blockIndex 42), mark17, mark42, template82, [
       (EN.Certificate.SharedKeys.v01612, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 43), mark17, mark43, template83, [
       (EN.Certificate.SharedKeys.v04299, maskMove89), (EN.Certificate.SharedKeys.v07697,
       maskMove359)]⟩,
     ⟨(blockIndex 17), (blockIndex 44), mark17, mark44, template83, [
       (EN.Certificate.SharedKeys.v04305, maskMove86), (EN.Certificate.SharedKeys.v07667,
       maskMove357)]⟩,
     ⟨(blockIndex 17), (blockIndex 45), mark17, mark45, template84, [
       (EN.Certificate.SharedKeys.v06463, maskMove90), (EN.Certificate.SharedKeys.v10477,
       maskMove360)]⟩,
     ⟨(blockIndex 17), (blockIndex 46), mark17, mark46, template84, [
       (EN.Certificate.SharedKeys.v06484, maskMove90), (EN.Certificate.SharedKeys.v10505,
       maskMove360)]⟩,
     ⟨(blockIndex 17), (blockIndex 47), mark17, mark47, template84, [
       (EN.Certificate.SharedKeys.v06505, maskMove90), (EN.Certificate.SharedKeys.v10519,
       maskMove360)]⟩,
     ⟨(blockIndex 17), (blockIndex 48), mark17, mark48, template84, [
       (EN.Certificate.SharedKeys.v06414, maskMove90), (EN.Certificate.SharedKeys.v10421,
       maskMove360)]⟩,
     ⟨(blockIndex 17), (blockIndex 49), mark17, mark49, template84, [
       (EN.Certificate.SharedKeys.v06470, maskMove90), (EN.Certificate.SharedKeys.v10491,
       maskMove360)]⟩,
     ⟨(blockIndex 17), (blockIndex 50), mark17, mark50, template84, [
       (EN.Certificate.SharedKeys.v06498, maskMove90), (EN.Certificate.SharedKeys.v10512,
       maskMove360)]⟩,
     ⟨(blockIndex 17), (blockIndex 51), mark17, mark51, template84, [
       (EN.Certificate.SharedKeys.v06491, maskMove90), (EN.Certificate.SharedKeys.v10498,
       maskMove360)]⟩,
     ⟨(blockIndex 17), (blockIndex 52), mark17, mark52, template85, [
       (EN.Certificate.SharedKeys.v04397, maskMove102), (EN.Certificate.SharedKeys.v07983,
       maskMove373)]⟩,
     ⟨(blockIndex 17), (blockIndex 53), mark17, mark53, template85, [
       (EN.Certificate.SharedKeys.v04415, maskMove102), (EN.Certificate.SharedKeys.v08003,
       maskMove373)]⟩,
     ⟨(blockIndex 17), (blockIndex 54), mark17, mark54, template85, [
       (EN.Certificate.SharedKeys.v04380, maskMove102), (EN.Certificate.SharedKeys.v07887,
       maskMove373)]⟩,
     ⟨(blockIndex 17), (blockIndex 55), mark17, mark55, template85, [
       (EN.Certificate.SharedKeys.v04403, maskMove104), (EN.Certificate.SharedKeys.v07989,
       maskMove374)]⟩,
     ⟨(blockIndex 17), (blockIndex 56), mark17, mark56, template85, [
       (EN.Certificate.SharedKeys.v04403, maskMove105), (EN.Certificate.SharedKeys.v07925,
       maskMove373)]⟩,
     ⟨(blockIndex 17), (blockIndex 57), mark17, mark57, template85, [
       (EN.Certificate.SharedKeys.v04422, maskMove102), (EN.Certificate.SharedKeys.v08010,
       maskMove373)]⟩,
     ⟨(blockIndex 17), (blockIndex 58), mark17, mark58, template85, [
       (EN.Certificate.SharedKeys.v04422, maskMove103), (EN.Certificate.SharedKeys.v07996,
       maskMove373)]⟩,
     ⟨(blockIndex 17), (blockIndex 59), mark17, mark59, template86, [
       (EN.Certificate.SharedKeys.v06859, maskMove110), (EN.Certificate.SharedKeys.v10796,
       maskMove377)]⟩,
     ⟨(blockIndex 17), (blockIndex 60), mark17, mark60, template86, [
       (EN.Certificate.SharedKeys.v06886, maskMove110), (EN.Certificate.SharedKeys.v10814,
       maskMove377)]⟩,
     ⟨(blockIndex 17), (blockIndex 61), mark17, mark61, template86, [
       (EN.Certificate.SharedKeys.v06907, maskMove110), (EN.Certificate.SharedKeys.v10814,
       maskMove378)]⟩,
     ⟨(blockIndex 17), (blockIndex 62), mark17, mark62, template86, [
       (EN.Certificate.SharedKeys.v06821, maskMove110), (EN.Certificate.SharedKeys.v10741,
       maskMove377)]⟩,
     ⟨(blockIndex 17), (blockIndex 63), mark17, mark63, template86, [
       (EN.Certificate.SharedKeys.v06872, maskMove110), (EN.Certificate.SharedKeys.v10802,
       maskMove378)]⟩,
     ⟨(blockIndex 17), (blockIndex 64), mark17, mark64, template86, [
       (EN.Certificate.SharedKeys.v06865, maskMove111), (EN.Certificate.SharedKeys.v10741,
       maskMove378)]⟩,
     ⟨(blockIndex 17), (blockIndex 65), mark17, mark65, template86, [
       (EN.Certificate.SharedKeys.v06900, maskMove110), (EN.Certificate.SharedKeys.v10821,
       maskMove377)]⟩,
     ⟨(blockIndex 17), (blockIndex 66), mark17, mark66, template86, [
       (EN.Certificate.SharedKeys.v06893, maskMove110), (EN.Certificate.SharedKeys.v10808,
       maskMove377)]⟩,
     ⟨(blockIndex 17), (blockIndex 67), mark17, mark67, template87, [
       (EN.Certificate.SharedKeys.v01528, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 68), mark17, mark68, template88, [
       (EN.Certificate.SharedKeys.v05307, maskMove139), (EN.Certificate.SharedKeys.v09947,
       maskMove405)]⟩,
     ⟨(blockIndex 17), (blockIndex 69), mark17, mark69, template87, [
       (EN.Certificate.SharedKeys.v01586, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 70), mark17, mark70, template88, [
       (EN.Certificate.SharedKeys.v05335, maskMove139), (EN.Certificate.SharedKeys.v09961,
       maskMove405)]⟩] (by checked_rfl)

end Representatives1216

namespace Representatives1248


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 71), mark17, mark71, template87, [
      (EN.Certificate.SharedKeys.v01470, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 72), mark17, mark72, template88, [
       (EN.Certificate.SharedKeys.v05272, maskMove139), (EN.Certificate.SharedKeys.v09821,
       maskMove405)]⟩,
     ⟨(blockIndex 17), (blockIndex 73), mark17, mark73, template87, [
       (EN.Certificate.SharedKeys.v01547, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 74), mark17, mark74, template88, [
       (EN.Certificate.SharedKeys.v05230, maskMove139), (EN.Certificate.SharedKeys.v09870,
       maskMove405)]⟩,
     ⟨(blockIndex 17), (blockIndex 75), mark17, mark75, template87, [
       (EN.Certificate.SharedKeys.v01607, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 76), mark17, mark76, template88, [
       (EN.Certificate.SharedKeys.v05321, maskMove139), (EN.Certificate.SharedKeys.v09954,
       maskMove405)]⟩,
     ⟨(blockIndex 17), (blockIndex 77), mark17, mark77, template88, [
       (EN.Certificate.SharedKeys.v05328, maskMove139), (EN.Certificate.SharedKeys.v09968,
       maskMove405)]⟩,
     ⟨(blockIndex 17), (blockIndex 78), mark17, mark78, template89, [
       (EN.Certificate.SharedKeys.v08342, maskMove141), (EN.Certificate.SharedKeys.v11118,
       maskMove408)]⟩,
     ⟨(blockIndex 17), (blockIndex 79), mark17, mark79, template89, [
       (EN.Certificate.SharedKeys.v08369, maskMove141), (EN.Certificate.SharedKeys.v11159,
       maskMove408)]⟩,
     ⟨(blockIndex 17), (blockIndex 80), mark17, mark80, template89, [
       (EN.Certificate.SharedKeys.v08376, maskMove141), (EN.Certificate.SharedKeys.v11138,
       maskMove408)]⟩,
     ⟨(blockIndex 17), (blockIndex 81), mark17, mark81, template89, [
       (EN.Certificate.SharedKeys.v08355, maskMove141), (EN.Certificate.SharedKeys.v11085,
       maskMove408)]⟩,
     ⟨(blockIndex 17), (blockIndex 82), mark17, mark82, template89, [
       (EN.Certificate.SharedKeys.v08348, maskMove142), (EN.Certificate.SharedKeys.v11124,
       maskMove409)]⟩,
     ⟨(blockIndex 17), (blockIndex 83), mark17, mark83, template89, [
       (EN.Certificate.SharedKeys.v08383, maskMove141), (EN.Certificate.SharedKeys.v11166,
       maskMove408)]⟩,
     ⟨(blockIndex 17), (blockIndex 84), mark17, mark84, template89, [
       (EN.Certificate.SharedKeys.v08390, maskMove141), (EN.Certificate.SharedKeys.v11145,
       maskMove408)]⟩,
     ⟨(blockIndex 17), (blockIndex 85), mark17, mark85, template90, [
       (EN.Certificate.SharedKeys.v05743, maskMove147), (EN.Certificate.SharedKeys.v10140,
       maskMove416)]⟩,
     ⟨(blockIndex 17), (blockIndex 86), mark17, mark86, template90, [
       (EN.Certificate.SharedKeys.v05776, maskMove147), (EN.Certificate.SharedKeys.v10173,
       maskMove416)]⟩,
     ⟨(blockIndex 17), (blockIndex 87), mark17, mark87, template90, [
       (EN.Certificate.SharedKeys.v05707, maskMove148), (EN.Certificate.SharedKeys.v10078,
       maskMove417)]⟩,
     ⟨(blockIndex 17), (blockIndex 88), mark17, mark88, template90, [
       (EN.Certificate.SharedKeys.v05701, maskMove147), (EN.Certificate.SharedKeys.v10119,
       maskMove416)]⟩,
     ⟨(blockIndex 17), (blockIndex 89), mark17, mark89, template90, [
       (EN.Certificate.SharedKeys.v05749, maskMove148), (EN.Certificate.SharedKeys.v10072,
       maskMove416)]⟩,
     ⟨(blockIndex 17), (blockIndex 90), mark17, mark90, template90, [
       (EN.Certificate.SharedKeys.v05762, maskMove147), (EN.Certificate.SharedKeys.v10166,
       maskMove416)]⟩,
     ⟨(blockIndex 17), (blockIndex 91), mark17, mark91, template90, [
       (EN.Certificate.SharedKeys.v05769, maskMove147), (EN.Certificate.SharedKeys.v10152,
       maskMove416)]⟩,
     ⟨(blockIndex 17), (blockIndex 92), mark17, mark92, template91, [
       (EN.Certificate.SharedKeys.v08482, maskMove151), (EN.Certificate.SharedKeys.v11343,
       maskMove428)]⟩,
     ⟨(blockIndex 17), (blockIndex 93), mark17, mark93, template91, [
       (EN.Certificate.SharedKeys.v08505, maskMove151), (EN.Certificate.SharedKeys.v11384,
       maskMove428)]⟩,
     ⟨(blockIndex 17), (blockIndex 94), mark17, mark94, template91, [
       (EN.Certificate.SharedKeys.v08505, maskMove152), (EN.Certificate.SharedKeys.v11363,
       maskMove428)]⟩,
     ⟨(blockIndex 17), (blockIndex 95), mark17, mark95, template91, [
       (EN.Certificate.SharedKeys.v08492, maskMove155), (EN.Certificate.SharedKeys.v11310,
       maskMove428)]⟩,
     ⟨(blockIndex 17), (blockIndex 96), mark17, mark96, template91, [
       (EN.Certificate.SharedKeys.v08487, maskMove153), (EN.Certificate.SharedKeys.v11349,
       maskMove429)]⟩,
     ⟨(blockIndex 17), (blockIndex 97), mark17, mark97, template91, [
       (EN.Certificate.SharedKeys.v08492, maskMove156), (EN.Certificate.SharedKeys.v11271,
       maskMove428)]⟩,
     ⟨(blockIndex 17), (blockIndex 98), mark17, mark98, template91, [
       (EN.Certificate.SharedKeys.v08512, maskMove151), (EN.Certificate.SharedKeys.v11391,
       maskMove428)]⟩,
     ⟨(blockIndex 17), (blockIndex 99), mark17, mark99, template91, [
       (EN.Certificate.SharedKeys.v08512, maskMove152), (EN.Certificate.SharedKeys.v11370,
       maskMove428)]⟩,
     ⟨(blockIndex 17), (blockIndex 100), mark17, mark100, template92, [
       (EN.Certificate.SharedKeys.v06510, maskMove186), (EN.Certificate.SharedKeys.v10580,
       maskMove470)]⟩,
     ⟨(blockIndex 17), (blockIndex 101), mark17, mark101, template92, [
       (EN.Certificate.SharedKeys.v06538, maskMove186), (EN.Certificate.SharedKeys.v10601,
       maskMove470)]⟩,
     ⟨(blockIndex 17), (blockIndex 102), mark17, mark102, template92, [
       (EN.Certificate.SharedKeys.v06419, maskMove186), (EN.Certificate.SharedKeys.v10433,
       maskMove470)]⟩] (by checked_rfl)

end Representatives1248

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives1280


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 103), mark17, mark103, template92, [
      (EN.Certificate.SharedKeys.v06468, maskMove186), (EN.Certificate.SharedKeys.v10489,
      maskMove470)]⟩,
     ⟨(blockIndex 17), (blockIndex 104), mark17, mark104, template92, [
       (EN.Certificate.SharedKeys.v06524, maskMove186), (EN.Certificate.SharedKeys.v10594,
       maskMove470)]⟩,
     ⟨(blockIndex 17), (blockIndex 105), mark17, mark105, template92, [
       (EN.Certificate.SharedKeys.v06531, maskMove186), (EN.Certificate.SharedKeys.v10587,
       maskMove470)]⟩,
     ⟨(blockIndex 17), (blockIndex 106), mark17, mark106, template92, [
       (EN.Certificate.SharedKeys.v06545, maskMove186), (EN.Certificate.SharedKeys.v10608,
       maskMove470)]⟩,
     ⟨(blockIndex 17), (blockIndex 107), mark17, mark107, template93, [
       (EN.Certificate.SharedKeys.v09220, maskMove189), (EN.Certificate.SharedKeys.v11528,
       maskMove473)]⟩,
     ⟨(blockIndex 17), (blockIndex 108), mark17, mark108, template93, [
       (EN.Certificate.SharedKeys.v09247, maskMove189), (EN.Certificate.SharedKeys.v11566,
       maskMove473)]⟩,
     ⟨(blockIndex 17), (blockIndex 109), mark17, mark109, template93, [
       (EN.Certificate.SharedKeys.v09261, maskMove189), (EN.Certificate.SharedKeys.v11548,
       maskMove473)]⟩,
     ⟨(blockIndex 17), (blockIndex 110), mark17, mark110, template93, [
       (EN.Certificate.SharedKeys.v09187, maskMove189), (EN.Certificate.SharedKeys.v11490,
       maskMove473)]⟩,
     ⟨(blockIndex 17), (blockIndex 111), mark17, mark111, template93, [
       (EN.Certificate.SharedKeys.v09226, maskMove190), (EN.Certificate.SharedKeys.v11534,
       maskMove475)]⟩,
     ⟨(blockIndex 17), (blockIndex 112), mark17, mark112, template93, [
       (EN.Certificate.SharedKeys.v09254, maskMove189), (EN.Certificate.SharedKeys.v11573,
       maskMove473)]⟩,
     ⟨(blockIndex 17), (blockIndex 113), mark17, mark113, template93, [
       (EN.Certificate.SharedKeys.v09240, maskMove189), (EN.Certificate.SharedKeys.v11508,
       maskMove474)]⟩,
     ⟨(blockIndex 17), (blockIndex 114), mark17, mark114, template93, [
       (EN.Certificate.SharedKeys.v09268, maskMove189), (EN.Certificate.SharedKeys.v11553,
       maskMove476)]⟩,
     ⟨(blockIndex 17), (blockIndex 115), mark17, mark115, template94, [
       (EN.Certificate.SharedKeys.v06912, maskMove201), (EN.Certificate.SharedKeys.v10827,
       maskMove485)]⟩,
     ⟨(blockIndex 17), (blockIndex 116), mark17, mark116, template94, [
       (EN.Certificate.SharedKeys.v06931, maskMove201), (EN.Certificate.SharedKeys.v10867,
       maskMove485)]⟩,
     ⟨(blockIndex 17), (blockIndex 117), mark17, mark117, template94, [
       (EN.Certificate.SharedKeys.v06826, maskMove201), (EN.Certificate.SharedKeys.v10753,
       maskMove486)]⟩,
     ⟨(blockIndex 17), (blockIndex 118), mark17, mark118, template94, [
       (EN.Certificate.SharedKeys.v06870, maskMove201), (EN.Certificate.SharedKeys.v10801,
       maskMove485)]⟩,
     ⟨(blockIndex 17), (blockIndex 119), mark17, mark119, template94, [
       (EN.Certificate.SharedKeys.v06870, maskMove202), (EN.Certificate.SharedKeys.v10747,
       maskMove485)]⟩,
     ⟨(blockIndex 17), (blockIndex 120), mark17, mark120, template94, [
       (EN.Certificate.SharedKeys.v06924, maskMove201), (EN.Certificate.SharedKeys.v10860,
       maskMove485)]⟩,
     ⟨(blockIndex 17), (blockIndex 121), mark17, mark121, template94, [
       (EN.Certificate.SharedKeys.v06924, maskMove202), (EN.Certificate.SharedKeys.v10839,
       maskMove485)]⟩,
     ⟨(blockIndex 17), (blockIndex 122), mark17, mark122, template94, [
       (EN.Certificate.SharedKeys.v06937, maskMove201), (EN.Certificate.SharedKeys.v10846,
       maskMove485)]⟩,
     ⟨(blockIndex 17), (blockIndex 123), mark17, mark123, template95, [
       (EN.Certificate.SharedKeys.v09405, maskMove205), (EN.Certificate.SharedKeys.v11683,
       maskMove489)]⟩,
     ⟨(blockIndex 17), (blockIndex 124), mark17, mark124, template95, [
       (EN.Certificate.SharedKeys.v09428, maskMove205), (EN.Certificate.SharedKeys.v11721,
       maskMove489)]⟩,
     ⟨(blockIndex 17), (blockIndex 125), mark17, mark125, template95, [
       (EN.Certificate.SharedKeys.v09428, maskMove206), (EN.Certificate.SharedKeys.v11703,
       maskMove489)]⟩,
     ⟨(blockIndex 17), (blockIndex 126), mark17, mark126, template95, [
       (EN.Certificate.SharedKeys.v09372, maskMove205), (EN.Certificate.SharedKeys.v11645,
       maskMove489)]⟩,
     ⟨(blockIndex 17), (blockIndex 127), mark17, mark127, template95, [
       (EN.Certificate.SharedKeys.v09410, maskMove207), (EN.Certificate.SharedKeys.v11689,
       maskMove491)]⟩,
     ⟨(blockIndex 17), (blockIndex 128), mark17, mark128, template95, [
       (EN.Certificate.SharedKeys.v09372, maskMove206), (EN.Certificate.SharedKeys.v11620,
       maskMove489)]⟩,
     ⟨(blockIndex 17), (blockIndex 129), mark17, mark129, template95, [
       (EN.Certificate.SharedKeys.v09435, maskMove205), (EN.Certificate.SharedKeys.v11728,
       maskMove489)]⟩,
     ⟨(blockIndex 17), (blockIndex 130), mark17, mark130, template95, [
       (EN.Certificate.SharedKeys.v09422, maskMove205), (EN.Certificate.SharedKeys.v11663,
       maskMove490)]⟩,
     ⟨(blockIndex 17), (blockIndex 131), mark17, mark131, template95, [
       (EN.Certificate.SharedKeys.v09435, maskMove206), (EN.Certificate.SharedKeys.v11708,
       maskMove492)]⟩,
     ⟨(blockIndex 17), (blockIndex 132), mark17, mark132, template96, [
       (EN.Certificate.SharedKeys.v01526, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 133), mark17, mark133, template96, [
       (EN.Certificate.SharedKeys.v01584, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 134), mark17, mark134, template96, [
       (EN.Certificate.SharedKeys.v01468, maskMove6)]⟩] (by checked_rfl)

end Representatives1280

namespace Representatives1312


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 135), mark17, mark135, template96, [
      (EN.Certificate.SharedKeys.v01544, maskMove7)]⟩,
     ⟨(blockIndex 17), (blockIndex 136), mark17, mark136, template96, [
       (EN.Certificate.SharedKeys.v01605, maskMove6)]⟩,
     ⟨(blockIndex 18), (blockIndex 18), mark18, mark18, template61, [
       (EN.Certificate.SharedKeys.v00593, maskMove1)]⟩,
     ⟨(blockIndex 18), (blockIndex 19), mark18, mark19, template62, [
       (EN.Certificate.SharedKeys.v01675, maskMove6)]⟩,
     ⟨(blockIndex 18), (blockIndex 20), mark18, mark20, template61, [
       (EN.Certificate.SharedKeys.v00558, maskMove1)]⟩,
     ⟨(blockIndex 18), (blockIndex 21), mark18, mark21, template62, [
       (EN.Certificate.SharedKeys.v01517, maskMove6)]⟩,
     ⟨(blockIndex 18), (blockIndex 22), mark18, mark22, template61, [
       (EN.Certificate.SharedKeys.v00672, maskMove1)]⟩,
     ⟨(blockIndex 18), (blockIndex 23), mark18, mark23, template62, [
       (EN.Certificate.SharedKeys.v01616, maskMove7)]⟩,
     ⟨(blockIndex 18), (blockIndex 24), mark18, mark24, template62, [
       (EN.Certificate.SharedKeys.v01654, maskMove6)]⟩,
     ⟨(blockIndex 18), (blockIndex 25), mark18, mark25, template61, [
       (EN.Certificate.SharedKeys.v00621, maskMove3)]⟩,
     ⟨(blockIndex 18), (blockIndex 26), mark18, mark26, template62, [
       (EN.Certificate.SharedKeys.v01691, maskMove7)]⟩,
     ⟨(blockIndex 18), (blockIndex 27), mark18, mark27, template63, [
       (EN.Certificate.SharedKeys.v02880, maskMove8)]⟩,
     ⟨(blockIndex 18), (blockIndex 28), mark18, mark28, template63, [
       (EN.Certificate.SharedKeys.v03032, maskMove9)]⟩,
     ⟨(blockIndex 18), (blockIndex 29), mark18, mark29, template63, [
       (EN.Certificate.SharedKeys.v03053, maskMove8)]⟩,
     ⟨(blockIndex 18), (blockIndex 30), mark18, mark30, template63, [
       (EN.Certificate.SharedKeys.v02879, maskMove9)]⟩,
     ⟨(blockIndex 18), (blockIndex 31), mark18, mark31, template63, [
       (EN.Certificate.SharedKeys.v02977, maskMove8)]⟩,
     ⟨(blockIndex 18), (blockIndex 32), mark18, mark32, template63, [
       (EN.Certificate.SharedKeys.v02976, maskMove9)]⟩,
     ⟨(blockIndex 18), (blockIndex 33), mark18, mark33, template63, [
       (EN.Certificate.SharedKeys.v03052, maskMove9)]⟩,
     ⟨(blockIndex 18), (blockIndex 34), mark18, mark34, template64, [
       (EN.Certificate.SharedKeys.v00656, maskMove0)]⟩,
     ⟨(blockIndex 18), (blockIndex 35), mark18, mark35, template65, [
       (EN.Certificate.SharedKeys.v01591, maskMove10)]⟩,
     ⟨(blockIndex 18), (blockIndex 38), mark18, mark38, template64, [
       (EN.Certificate.SharedKeys.v00568, maskMove1)]⟩,
     ⟨(blockIndex 18), (blockIndex 39), mark18, mark39, template65, [
       (EN.Certificate.SharedKeys.v01475, maskMove10)]⟩,
     ⟨(blockIndex 18), (blockIndex 40), mark18, mark40, template64, [
       (EN.Certificate.SharedKeys.v00675, maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 41), mark18, mark41, template65, [
       (EN.Certificate.SharedKeys.v01612, maskMove10)]⟩,
     ⟨(blockIndex 18), (blockIndex 42), mark18, mark42, template64, [
       (EN.Certificate.SharedKeys.v00628, maskMove3)]⟩,
     ⟨(blockIndex 18), (blockIndex 43), mark18, mark43, template65, [
       (EN.Certificate.SharedKeys.v01550, maskMove11)]⟩,
     ⟨(blockIndex 18), (blockIndex 44), mark18, mark44, template65, [
       (EN.Certificate.SharedKeys.v01570, maskMove10)]⟩,
     ⟨(blockIndex 18), (blockIndex 45), mark18, mark45, template66, [
       (EN.Certificate.SharedKeys.v02874, maskMove12)]⟩,
     ⟨(blockIndex 18), (blockIndex 46), mark18, mark46, template66, [
       (EN.Certificate.SharedKeys.v02798, maskMove12)]⟩,
     ⟨(blockIndex 18), (blockIndex 47), mark18, mark47, template66, [
       (EN.Certificate.SharedKeys.v02895, maskMove12)]⟩,
     ⟨(blockIndex 18), (blockIndex 48), mark18, mark48, template66, [
       (EN.Certificate.SharedKeys.v02814, maskMove13)]⟩,
     ⟨(blockIndex 18), (blockIndex 49), mark18, mark49, template66, [
       (EN.Certificate.SharedKeys.v02916, maskMove12)]⟩] (by checked_rfl)

end Representatives1312

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives1344


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 50), mark18, mark50, template66, [
      (EN.Certificate.SharedKeys.v02832, maskMove12)]⟩,
     ⟨(blockIndex 18), (blockIndex 51), mark18, mark51, template66, [
       (EN.Certificate.SharedKeys.v02853, maskMove12)]⟩,
     ⟨(blockIndex 18), (blockIndex 52), mark18, mark52, template67, [
       (EN.Certificate.SharedKeys.v01816, maskMove16)]⟩,
     ⟨(blockIndex 18), (blockIndex 53), mark18, mark53, template67, [
       (EN.Certificate.SharedKeys.v01784, maskMove16)]⟩,
     ⟨(blockIndex 18), (blockIndex 54), mark18, mark54, template67, [
       (EN.Certificate.SharedKeys.v01768, maskMove16)]⟩,
     ⟨(blockIndex 18), (blockIndex 55), mark18, mark55, template67, [
       (EN.Certificate.SharedKeys.v01829, maskMove16)]⟩,
     ⟨(blockIndex 18), (blockIndex 56), mark18, mark56, template67, [
       (EN.Certificate.SharedKeys.v01829, maskMove17)]⟩,
     ⟨(blockIndex 18), (blockIndex 57), mark18, mark57, template67, [
       (EN.Certificate.SharedKeys.v01800, maskMove20)]⟩,
     ⟨(blockIndex 18), (blockIndex 58), mark18, mark58, template67, [
       (EN.Certificate.SharedKeys.v01800, maskMove21)]⟩,
     ⟨(blockIndex 18), (blockIndex 59), mark18, mark59, template68, [
       (EN.Certificate.SharedKeys.v03406, maskMove27)]⟩,
     ⟨(blockIndex 18), (blockIndex 60), mark18, mark60, template68, [
       (EN.Certificate.SharedKeys.v03348, maskMove27)]⟩,
     ⟨(blockIndex 18), (blockIndex 61), mark18, mark61, template68, [
       (EN.Certificate.SharedKeys.v03456, maskMove27)]⟩,
     ⟨(blockIndex 18), (blockIndex 62), mark18, mark62, template68, [
       (EN.Certificate.SharedKeys.v03299, maskMove27)]⟩,
     ⟨(blockIndex 18), (blockIndex 63), mark18, mark63, template68, [
       (EN.Certificate.SharedKeys.v03435, maskMove27)]⟩,
     ⟨(blockIndex 18), (blockIndex 64), mark18, mark64, template68, [
       (EN.Certificate.SharedKeys.v03419, maskMove27)]⟩,
     ⟨(blockIndex 18), (blockIndex 65), mark18, mark65, template68, [
       (EN.Certificate.SharedKeys.v03385, maskMove27)]⟩,
     ⟨(blockIndex 18), (blockIndex 66), mark18, mark66, template68, [
       (EN.Certificate.SharedKeys.v03365, maskMove29)]⟩,
     ⟨(blockIndex 18), (blockIndex 67), mark18, mark67, template69, [
       (EN.Certificate.SharedKeys.v00648, maskMove1)]⟩,
     ⟨(blockIndex 18), (blockIndex 68), mark18, mark68, template70, [
       (EN.Certificate.SharedKeys.v02268, maskMove31)]⟩,
     ⟨(blockIndex 18), (blockIndex 69), mark18, mark69, template69, [
       (EN.Certificate.SharedKeys.v00589, maskMove1)]⟩,
     ⟨(blockIndex 18), (blockIndex 70), mark18, mark70, template70, [
       (EN.Certificate.SharedKeys.v02247, maskMove31)]⟩,
     ⟨(blockIndex 18), (blockIndex 71), mark18, mark71, template69, [
       (EN.Certificate.SharedKeys.v00554, maskMove1)]⟩,
     ⟨(blockIndex 18), (blockIndex 72), mark18, mark72, template70, [
       (EN.Certificate.SharedKeys.v02226, maskMove31)]⟩,
     ⟨(blockIndex 18), (blockIndex 73), mark18, mark73, template69, [
       (EN.Certificate.SharedKeys.v00668, maskMove1)]⟩,
     ⟨(blockIndex 18), (blockIndex 74), mark18, mark74, template70, [
       (EN.Certificate.SharedKeys.v02140, maskMove30)]⟩,
     ⟨(blockIndex 18), (blockIndex 75), mark18, mark75, template69, [
       (EN.Certificate.SharedKeys.v00619, maskMove1)]⟩,
     ⟨(blockIndex 18), (blockIndex 76), mark18, mark76, template70, [
       (EN.Certificate.SharedKeys.v02115, maskMove31)]⟩,
     ⟨(blockIndex 18), (blockIndex 77), mark18, mark77, template70, [
       (EN.Certificate.SharedKeys.v02189, maskMove31)]⟩,
     ⟨(blockIndex 18), (blockIndex 78), mark18, mark78, template71, [
       (EN.Certificate.SharedKeys.v03123, maskMove33)]⟩,
     ⟨(blockIndex 18), (blockIndex 79), mark18, mark79, template71, [
       (EN.Certificate.SharedKeys.v03106, maskMove33)]⟩,
     ⟨(blockIndex 18), (blockIndex 80), mark18, mark80, template71, [
       (EN.Certificate.SharedKeys.v03143, maskMove33)]⟩,
     ⟨(blockIndex 18), (blockIndex 81), mark18, mark81, template71, [
       (EN.Certificate.SharedKeys.v03214, maskMove33)]⟩] (by checked_rfl)

end Representatives1344

namespace Representatives1376


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 82), mark18, mark82, template71, [
      (EN.Certificate.SharedKeys.v03173, maskMove34)]⟩,
     ⟨(blockIndex 18), (blockIndex 83), mark18, mark83, template71, [
       (EN.Certificate.SharedKeys.v03159, maskMove35)]⟩,
     ⟨(blockIndex 18), (blockIndex 84), mark18, mark84, template71, [
       (EN.Certificate.SharedKeys.v03193, maskMove33)]⟩,
     ⟨(blockIndex 18), (blockIndex 85), mark18, mark85, template72, [
       (EN.Certificate.SharedKeys.v03017, maskMove36)]⟩,
     ⟨(blockIndex 18), (blockIndex 86), mark18, mark86, template72, [
       (EN.Certificate.SharedKeys.v03071, maskMove37)]⟩,
     ⟨(blockIndex 18), (blockIndex 87), mark18, mark87, template72, [
       (EN.Certificate.SharedKeys.v02898, maskMove37)]⟩,
     ⟨(blockIndex 18), (blockIndex 88), mark18, mark88, template72, [
       (EN.Certificate.SharedKeys.v02920, maskMove36)]⟩,
     ⟨(blockIndex 18), (blockIndex 89), mark18, mark89, template72, [
       (EN.Certificate.SharedKeys.v02995, maskMove37)]⟩,
     ⟨(blockIndex 18), (blockIndex 90), mark18, mark90, template72, [
       (EN.Certificate.SharedKeys.v03050, maskMove37)]⟩,
     ⟨(blockIndex 18), (blockIndex 91), mark18, mark91, template72, [
       (EN.Certificate.SharedKeys.v03086, maskMove37)]⟩,
     ⟨(blockIndex 18), (blockIndex 92), mark18, mark92, template73, [
       (EN.Certificate.SharedKeys.v03580, maskMove38)]⟩,
     ⟨(blockIndex 18), (blockIndex 93), mark18, mark93, template73, [
       (EN.Certificate.SharedKeys.v03614, maskMove42)]⟩,
     ⟨(blockIndex 18), (blockIndex 94), mark18, mark94, template73, [
       (EN.Certificate.SharedKeys.v03630, maskMove38)]⟩,
     ⟨(blockIndex 18), (blockIndex 95), mark18, mark95, template73, [
       (EN.Certificate.SharedKeys.v03578, maskMove42)]⟩,
     ⟨(blockIndex 18), (blockIndex 96), mark18, mark96, template73, [
       (EN.Certificate.SharedKeys.v03600, maskMove40)]⟩,
     ⟨(blockIndex 18), (blockIndex 97), mark18, mark97, template73, [
       (EN.Certificate.SharedKeys.v03599, maskMove43)]⟩,
     ⟨(blockIndex 18), (blockIndex 98), mark18, mark98, template73, [
       (EN.Certificate.SharedKeys.v03628, maskMove44)]⟩,
     ⟨(blockIndex 18), (blockIndex 99), mark18, mark99, template73, [
       (EN.Certificate.SharedKeys.v03639, maskMove45)]⟩,
     ⟨(blockIndex 18), (blockIndex 100), mark18, mark100, template74, [
       (EN.Certificate.SharedKeys.v03008, maskMove46)]⟩,
     ⟨(blockIndex 18), (blockIndex 101), mark18, mark101, template74, [
       (EN.Certificate.SharedKeys.v02932, maskMove46)]⟩,
     ⟨(blockIndex 18), (blockIndex 102), mark18, mark102, template74, [
       (EN.Certificate.SharedKeys.v02851, maskMove47)]⟩,
     ⟨(blockIndex 18), (blockIndex 103), mark18, mark103, template74, [
       (EN.Certificate.SharedKeys.v02966, maskMove46)]⟩,
     ⟨(blockIndex 18), (blockIndex 104), mark18, mark104, template74, [
       (EN.Certificate.SharedKeys.v02827, maskMove46)]⟩,
     ⟨(blockIndex 18), (blockIndex 105), mark18, mark105, template74, [
       (EN.Certificate.SharedKeys.v02951, maskMove46)]⟩,
     ⟨(blockIndex 18), (blockIndex 106), mark18, mark106, template74, [
       (EN.Certificate.SharedKeys.v02987, maskMove46)]⟩,
     ⟨(blockIndex 18), (blockIndex 107), mark18, mark107, template75, [
       (EN.Certificate.SharedKeys.v03573, maskMove48)]⟩,
     ⟨(blockIndex 18), (blockIndex 108), mark18, mark108, template75, [
       (EN.Certificate.SharedKeys.v03528, maskMove49)]⟩,
     ⟨(blockIndex 18), (blockIndex 109), mark18, mark109, template75, [
       (EN.Certificate.SharedKeys.v03572, maskMove49)]⟩,
     ⟨(blockIndex 18), (blockIndex 110), mark18, mark110, template75, [
       (EN.Certificate.SharedKeys.v03556, maskMove48)]⟩,
     ⟨(blockIndex 18), (blockIndex 111), mark18, mark111, template75, [
       (EN.Certificate.SharedKeys.v03594, maskMove48)]⟩,
     ⟨(blockIndex 18), (blockIndex 112), mark18, mark112, template75, [
       (EN.Certificate.SharedKeys.v03541, maskMove51)]⟩,
     ⟨(blockIndex 18), (blockIndex 113), mark18, mark113, template75, [
       (EN.Certificate.SharedKeys.v03555, maskMove53)]⟩] (by checked_rfl)

end Representatives1376

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives1408


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 114), mark18, mark114, template75, [
      (EN.Certificate.SharedKeys.v03593, maskMove49)]⟩,
     ⟨(blockIndex 18), (blockIndex 115), mark18, mark115, template76, [
       (EN.Certificate.SharedKeys.v03488, maskMove58)]⟩,
     ⟨(blockIndex 18), (blockIndex 116), mark18, mark116, template76, [
       (EN.Certificate.SharedKeys.v03472, maskMove58)]⟩,
     ⟨(blockIndex 18), (blockIndex 117), mark18, mark117, template76, [
       (EN.Certificate.SharedKeys.v03315, maskMove58)]⟩,
     ⟨(blockIndex 18), (blockIndex 118), mark18, mark118, template76, [
       (EN.Certificate.SharedKeys.v03438, maskMove56)]⟩,
     ⟨(blockIndex 18), (blockIndex 119), mark18, mark119, template76, [
       (EN.Certificate.SharedKeys.v03438, maskMove57)]⟩,
     ⟨(blockIndex 18), (blockIndex 120), mark18, mark120, template76, [
       (EN.Certificate.SharedKeys.v03383, maskMove58)]⟩,
     ⟨(blockIndex 18), (blockIndex 121), mark18, mark121, template76, [
       (EN.Certificate.SharedKeys.v03383, maskMove59)]⟩,
     ⟨(blockIndex 18), (blockIndex 122), mark18, mark122, template76, [
       (EN.Certificate.SharedKeys.v03500, maskMove58)]⟩,
     ⟨(blockIndex 18), (blockIndex 123), mark18, mark123, template77, [
       (EN.Certificate.SharedKeys.v03742, maskMove62)]⟩,
     ⟨(blockIndex 18), (blockIndex 124), mark18, mark124, template77, [
       (EN.Certificate.SharedKeys.v03710, maskMove64)]⟩,
     ⟨(blockIndex 18), (blockIndex 125), mark18, mark125, template77, [
       (EN.Certificate.SharedKeys.v03738, maskMove65)]⟩,
     ⟨(blockIndex 18), (blockIndex 126), mark18, mark126, template77, [
       (EN.Certificate.SharedKeys.v03677, maskMove62)]⟩,
     ⟨(blockIndex 18), (blockIndex 127), mark18, mark127, template77, [
       (EN.Certificate.SharedKeys.v03755, maskMove62)]⟩,
     ⟨(blockIndex 18), (blockIndex 128), mark18, mark128, template77, [
       (EN.Certificate.SharedKeys.v03698, maskMove63)]⟩,
     ⟨(blockIndex 18), (blockIndex 129), mark18, mark129, template77, [
       (EN.Certificate.SharedKeys.v03723, maskMove70)]⟩,
     ⟨(blockIndex 18), (blockIndex 130), mark18, mark130, template77, [
       (EN.Certificate.SharedKeys.v03673, maskMove64)]⟩,
     ⟨(blockIndex 18), (blockIndex 131), mark18, mark131, template77, [
       (EN.Certificate.SharedKeys.v03751, maskMove71)]⟩,
     ⟨(blockIndex 18), (blockIndex 132), mark18, mark132, template78, [
       (EN.Certificate.SharedKeys.v00647, maskMove1)]⟩,
     ⟨(blockIndex 18), (blockIndex 133), mark18, mark133, template78, [
       (EN.Certificate.SharedKeys.v00588, maskMove1)]⟩,
     ⟨(blockIndex 18), (blockIndex 134), mark18, mark134, template78, [
       (EN.Certificate.SharedKeys.v00553, maskMove1)]⟩,
     ⟨(blockIndex 18), (blockIndex 135), mark18, mark135, template78, [
       (EN.Certificate.SharedKeys.v00667, maskMove1)]⟩,
     ⟨(blockIndex 18), (blockIndex 136), mark18, mark136, template78, [
       (EN.Certificate.SharedKeys.v00617, maskMove3)]⟩,
     ⟨(blockIndex 19), (blockIndex 19), mark19, mark19, template79, [
       (EN.Certificate.SharedKeys.v04201, maskMove76), (EN.Certificate.SharedKeys.v07387,
       maskMove345)]⟩,
     ⟨(blockIndex 19), (blockIndex 20), mark19, mark20, template80, [
       (EN.Certificate.SharedKeys.v01517, maskMove6)]⟩,
     ⟨(blockIndex 19), (blockIndex 21), mark19, mark21, template79, [
       (EN.Certificate.SharedKeys.v04147, maskMove76), (EN.Certificate.SharedKeys.v07316,
       maskMove345)]⟩,
     ⟨(blockIndex 19), (blockIndex 22), mark19, mark22, template80, [
       (EN.Certificate.SharedKeys.v01616, maskMove7)]⟩,
     ⟨(blockIndex 19), (blockIndex 23), mark19, mark23, template79, [
       (EN.Certificate.SharedKeys.v04176, maskMove78), (EN.Certificate.SharedKeys.v07374,
       maskMove347)]⟩,
     ⟨(blockIndex 19), (blockIndex 24), mark19, mark24, template79, [
       (EN.Certificate.SharedKeys.v04195, maskMove77), (EN.Certificate.SharedKeys.v07345,
       maskMove346)]⟩,
     ⟨(blockIndex 19), (blockIndex 25), mark19, mark25, template80, [
       (EN.Certificate.SharedKeys.v01691, maskMove7)]⟩,
     ⟨(blockIndex 19), (blockIndex 26), mark19, mark26, template79, [
       (EN.Certificate.SharedKeys.v04206, maskMove78), (EN.Certificate.SharedKeys.v07392,
       maskMove347)]⟩,
     ⟨(blockIndex 19), (blockIndex 27), mark19, mark27, template81, [
       (EN.Certificate.SharedKeys.v05724, maskMove80), (EN.Certificate.SharedKeys.v10127,
       maskMove349)]⟩] (by checked_rfl)

end Representatives1408

namespace Representatives1440


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 28), mark19, mark28, template81, [
      (EN.Certificate.SharedKeys.v05800, maskMove81), (EN.Certificate.SharedKeys.v10181,
      maskMove349)]⟩,
     ⟨(blockIndex 19), (blockIndex 29), mark19, mark29, template81, [
       (EN.Certificate.SharedKeys.v05807, maskMove80), (EN.Certificate.SharedKeys.v10194,
       maskMove349)]⟩,
     ⟨(blockIndex 19), (blockIndex 30), mark19, mark30, template81, [
       (EN.Certificate.SharedKeys.v05723, maskMove81), (EN.Certificate.SharedKeys.v10087,
       maskMove349)]⟩,
     ⟨(blockIndex 19), (blockIndex 31), mark19, mark31, template81, [
       (EN.Certificate.SharedKeys.v05764, maskMove80), (EN.Certificate.SharedKeys.v10167,
       maskMove350)]⟩,
     ⟨(blockIndex 19), (blockIndex 32), mark19, mark32, template81, [
       (EN.Certificate.SharedKeys.v05763, maskMove81), (EN.Certificate.SharedKeys.v10101,
       maskMove350)]⟩,
     ⟨(blockIndex 19), (blockIndex 33), mark19, mark33, template81, [
       (EN.Certificate.SharedKeys.v05806, maskMove81), (EN.Certificate.SharedKeys.v10188,
       maskMove349)]⟩,
     ⟨(blockIndex 19), (blockIndex 35), mark19, mark35, template83, [
       (EN.Certificate.SharedKeys.v04295, maskMove86), (EN.Certificate.SharedKeys.v07693,
       maskMove356)]⟩,
     ⟨(blockIndex 19), (blockIndex 38), mark19, mark38, template82, [
       (EN.Certificate.SharedKeys.v01512, maskMove6)]⟩,
     ⟨(blockIndex 19), (blockIndex 39), mark19, mark39, template83, [
       (EN.Certificate.SharedKeys.v04263, maskMove87), (EN.Certificate.SharedKeys.v07639,
       maskMove357)]⟩,
     ⟨(blockIndex 19), (blockIndex 40), mark19, mark40, template82, [
       (EN.Certificate.SharedKeys.v01611, maskMove7)]⟩,
     ⟨(blockIndex 19), (blockIndex 41), mark19, mark41, template83, [
       (EN.Certificate.SharedKeys.v04299, maskMove88), (EN.Certificate.SharedKeys.v07697,
       maskMove358)]⟩,
     ⟨(blockIndex 19), (blockIndex 42), mark19, mark42, template82, [
       (EN.Certificate.SharedKeys.v01687, maskMove7)]⟩,
     ⟨(blockIndex 19), (blockIndex 43), mark19, mark43, template83, [
       (EN.Certificate.SharedKeys.v04282, maskMove89), (EN.Certificate.SharedKeys.v07686,
       maskMove359)]⟩,
     ⟨(blockIndex 19), (blockIndex 44), mark19, mark44, template83, [
       (EN.Certificate.SharedKeys.v04289, maskMove87), (EN.Certificate.SharedKeys.v07656,
       maskMove357)]⟩,
     ⟨(blockIndex 19), (blockIndex 45), mark19, mark45, template84, [
       (EN.Certificate.SharedKeys.v06484, maskMove90), (EN.Certificate.SharedKeys.v10505,
       maskMove360)]⟩,
     ⟨(blockIndex 19), (blockIndex 46), mark19, mark46, template84, [
       (EN.Certificate.SharedKeys.v06589, maskMove90), (EN.Certificate.SharedKeys.v10659,
       maskMove360)]⟩,
     ⟨(blockIndex 19), (blockIndex 47), mark19, mark47, template84, [
       (EN.Certificate.SharedKeys.v06610, maskMove90), (EN.Certificate.SharedKeys.v10673,
       maskMove360)]⟩,
     ⟨(blockIndex 19), (blockIndex 48), mark19, mark48, template84, [
       (EN.Certificate.SharedKeys.v06435, maskMove90), (EN.Certificate.SharedKeys.v10449,
       maskMove360)]⟩,
     ⟨(blockIndex 19), (blockIndex 49), mark19, mark49, template84, [
       (EN.Certificate.SharedKeys.v06526, maskMove90), (EN.Certificate.SharedKeys.v10596,
       maskMove360)]⟩,
     ⟨(blockIndex 19), (blockIndex 50), mark19, mark50, template84, [
       (EN.Certificate.SharedKeys.v06603, maskMove90), (EN.Certificate.SharedKeys.v10666,
       maskMove360)]⟩,
     ⟨(blockIndex 19), (blockIndex 51), mark19, mark51, template84, [
       (EN.Certificate.SharedKeys.v06596, maskMove90), (EN.Certificate.SharedKeys.v10631,
       maskMove360)]⟩,
     ⟨(blockIndex 19), (blockIndex 52), mark19, mark52, template85, [
       (EN.Certificate.SharedKeys.v04415, maskMove102), (EN.Certificate.SharedKeys.v08003,
       maskMove373)]⟩,
     ⟨(blockIndex 19), (blockIndex 53), mark19, mark53, template85, [
       (EN.Certificate.SharedKeys.v04439, maskMove102), (EN.Certificate.SharedKeys.v08043,
       maskMove373)]⟩,
     ⟨(blockIndex 19), (blockIndex 54), mark19, mark54, template85, [
       (EN.Certificate.SharedKeys.v04391, maskMove102), (EN.Certificate.SharedKeys.v07900,
       maskMove373)]⟩,
     ⟨(blockIndex 19), (blockIndex 55), mark19, mark55, template85, [
       (EN.Certificate.SharedKeys.v04421, maskMove104), (EN.Certificate.SharedKeys.v08009,
       maskMove374)]⟩,
     ⟨(blockIndex 19), (blockIndex 56), mark19, mark56, template85, [
       (EN.Certificate.SharedKeys.v04421, maskMove105), (EN.Certificate.SharedKeys.v07938,
       maskMove373)]⟩,
     ⟨(blockIndex 19), (blockIndex 57), mark19, mark57, template85, [
       (EN.Certificate.SharedKeys.v04445, maskMove104), (EN.Certificate.SharedKeys.v08049,
       maskMove374)]⟩,
     ⟨(blockIndex 19), (blockIndex 58), mark19, mark58, template85, [
       (EN.Certificate.SharedKeys.v04445, maskMove105), (EN.Certificate.SharedKeys.v08030,
       maskMove373)]⟩,
     ⟨(blockIndex 19), (blockIndex 59), mark19, mark59, template86, [
       (EN.Certificate.SharedKeys.v06886, maskMove110), (EN.Certificate.SharedKeys.v10814,
       maskMove377)]⟩,
     ⟨(blockIndex 19), (blockIndex 60), mark19, mark60, template86, [
       (EN.Certificate.SharedKeys.v06970, maskMove110), (EN.Certificate.SharedKeys.v10894,
       maskMove377)]⟩,
     ⟨(blockIndex 19), (blockIndex 61), mark19, mark61, template86, [
       (EN.Certificate.SharedKeys.v06990, maskMove110), (EN.Certificate.SharedKeys.v10907,
       maskMove377)]⟩,
     ⟨(blockIndex 19), (blockIndex 62), mark19, mark62, template86, [
       (EN.Certificate.SharedKeys.v06840, maskMove110), (EN.Certificate.SharedKeys.v10769,
       maskMove377)]⟩] (by checked_rfl)

end Representatives1440

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives1472


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 63), mark19, mark63, template86, [
      (EN.Certificate.SharedKeys.v06926, maskMove110), (EN.Certificate.SharedKeys.v10861,
      maskMove378)]⟩,
     ⟨(blockIndex 19), (blockIndex 64), mark19, mark64, template86, [
       (EN.Certificate.SharedKeys.v06892, maskMove111), (EN.Certificate.SharedKeys.v10783,
       maskMove378)]⟩,
     ⟨(blockIndex 19), (blockIndex 65), mark19, mark65, template86, [
       (EN.Certificate.SharedKeys.v06983, maskMove110), (EN.Certificate.SharedKeys.v10901,
       maskMove377)]⟩,
     ⟨(blockIndex 19), (blockIndex 66), mark19, mark66, template86, [
       (EN.Certificate.SharedKeys.v06976, maskMove111), (EN.Certificate.SharedKeys.v10880,
       maskMove377)]⟩,
     ⟨(blockIndex 19), (blockIndex 67), mark19, mark67, template87, [
       (EN.Certificate.SharedKeys.v01586, maskMove6)]⟩,
     ⟨(blockIndex 19), (blockIndex 68), mark19, mark68, template88, [
       (EN.Certificate.SharedKeys.v05335, maskMove139), (EN.Certificate.SharedKeys.v09961,
       maskMove405)]⟩,
     ⟨(blockIndex 19), (blockIndex 69), mark19, mark69, template87, [
       (EN.Certificate.SharedKeys.v01665, maskMove6)]⟩,
     ⟨(blockIndex 19), (blockIndex 70), mark19, mark70, template88, [
       (EN.Certificate.SharedKeys.v05405, maskMove139), (EN.Certificate.SharedKeys.v10010,
       maskMove405)]⟩,
     ⟨(blockIndex 19), (blockIndex 71), mark19, mark71, template87, [
       (EN.Certificate.SharedKeys.v01507, maskMove6)]⟩,
     ⟨(blockIndex 19), (blockIndex 72), mark19, mark72, template88, [
       (EN.Certificate.SharedKeys.v05300, maskMove139), (EN.Certificate.SharedKeys.v09835,
       maskMove405)]⟩,
     ⟨(blockIndex 19), (blockIndex 73), mark19, mark73, template87, [
       (EN.Certificate.SharedKeys.v01607, maskMove7)]⟩,
     ⟨(blockIndex 19), (blockIndex 74), mark19, mark74, template88, [
       (EN.Certificate.SharedKeys.v05258, maskMove139), (EN.Certificate.SharedKeys.v09884,
       maskMove405)]⟩,
     ⟨(blockIndex 19), (blockIndex 75), mark19, mark75, template87, [
       (EN.Certificate.SharedKeys.v01684, maskMove6)]⟩,
     ⟨(blockIndex 19), (blockIndex 76), mark19, mark76, template88, [
       (EN.Certificate.SharedKeys.v05384, maskMove139), (EN.Certificate.SharedKeys.v09989,
       maskMove405)]⟩,
     ⟨(blockIndex 19), (blockIndex 77), mark19, mark77, template88, [
       (EN.Certificate.SharedKeys.v05398, maskMove139), (EN.Certificate.SharedKeys.v10017,
       maskMove405)]⟩,
     ⟨(blockIndex 19), (blockIndex 78), mark19, mark78, template89, [
       (EN.Certificate.SharedKeys.v08369, maskMove141), (EN.Certificate.SharedKeys.v11159,
       maskMove408)]⟩,
     ⟨(blockIndex 19), (blockIndex 79), mark19, mark79, template89, [
       (EN.Certificate.SharedKeys.v08443, maskMove141), (EN.Certificate.SharedKeys.v11246,
       maskMove408)]⟩,
     ⟨(blockIndex 19), (blockIndex 80), mark19, mark80, template89, [
       (EN.Certificate.SharedKeys.v08450, maskMove141), (EN.Certificate.SharedKeys.v11219,
       maskMove408)]⟩,
     ⟨(blockIndex 19), (blockIndex 81), mark19, mark81, template89, [
       (EN.Certificate.SharedKeys.v08409, maskMove141), (EN.Certificate.SharedKeys.v11111,
       maskMove408)]⟩,
     ⟨(blockIndex 19), (blockIndex 82), mark19, mark82, template89, [
       (EN.Certificate.SharedKeys.v08382, maskMove142), (EN.Certificate.SharedKeys.v11165,
       maskMove409)]⟩,
     ⟨(blockIndex 19), (blockIndex 83), mark19, mark83, template89, [
       (EN.Certificate.SharedKeys.v08456, maskMove142), (EN.Certificate.SharedKeys.v11252,
       maskMove409)]⟩,
     ⟨(blockIndex 19), (blockIndex 84), mark19, mark84, template89, [
       (EN.Certificate.SharedKeys.v08463, maskMove141), (EN.Certificate.SharedKeys.v11225,
       maskMove409)]⟩,
     ⟨(blockIndex 19), (blockIndex 85), mark19, mark85, template90, [
       (EN.Certificate.SharedKeys.v05776, maskMove147), (EN.Certificate.SharedKeys.v10173,
       maskMove416)]⟩,
     ⟨(blockIndex 19), (blockIndex 86), mark19, mark86, template90, [
       (EN.Certificate.SharedKeys.v05811, maskMove148), (EN.Certificate.SharedKeys.v10205,
       maskMove417)]⟩,
     ⟨(blockIndex 19), (blockIndex 87), mark19, mark87, template90, [
       (EN.Certificate.SharedKeys.v05728, maskMove148), (EN.Certificate.SharedKeys.v10092,
       maskMove417)]⟩,
     ⟨(blockIndex 19), (blockIndex 88), mark19, mark88, template90, [
       (EN.Certificate.SharedKeys.v05736, maskMove147), (EN.Certificate.SharedKeys.v10132,
       maskMove417)]⟩,
     ⟨(blockIndex 19), (blockIndex 89), mark19, mark89, template90, [
       (EN.Certificate.SharedKeys.v05768, maskMove148), (EN.Certificate.SharedKeys.v10107,
       maskMove416)]⟩,
     ⟨(blockIndex 19), (blockIndex 90), mark19, mark90, template90, [
       (EN.Certificate.SharedKeys.v05804, maskMove148), (EN.Certificate.SharedKeys.v10186,
       maskMove417)]⟩,
     ⟨(blockIndex 19), (blockIndex 91), mark19, mark91, template90, [
       (EN.Certificate.SharedKeys.v05818, maskMove148), (EN.Certificate.SharedKeys.v10199,
       maskMove416)]⟩,
     ⟨(blockIndex 19), (blockIndex 92), mark19, mark92, template91, [
       (EN.Certificate.SharedKeys.v08505, maskMove151), (EN.Certificate.SharedKeys.v11384,
       maskMove428)]⟩,
     ⟨(blockIndex 19), (blockIndex 93), mark19, mark93, template91, [
       (EN.Certificate.SharedKeys.v08526, maskMove155), (EN.Certificate.SharedKeys.v11471,
       maskMove428)]⟩,
     ⟨(blockIndex 19), (blockIndex 94), mark19, mark94, template91, [
       (EN.Certificate.SharedKeys.v08532, maskMove151), (EN.Certificate.SharedKeys.v11444,
       maskMove428)]⟩] (by checked_rfl)

end Representatives1472

namespace Representatives1504


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 95), mark19, mark95, template91, [
      (EN.Certificate.SharedKeys.v08503, maskMove155), (EN.Certificate.SharedKeys.v11336,
      maskMove428)]⟩,
     ⟨(blockIndex 19), (blockIndex 96), mark19, mark96, template91, [
       (EN.Certificate.SharedKeys.v08511, maskMove153), (EN.Certificate.SharedKeys.v11390,
       maskMove429)]⟩,
     ⟨(blockIndex 19), (blockIndex 97), mark19, mark97, template91, [
       (EN.Certificate.SharedKeys.v08510, maskMove156), (EN.Certificate.SharedKeys.v11297,
       maskMove428)]⟩,
     ⟨(blockIndex 19), (blockIndex 98), mark19, mark98, template91, [
       (EN.Certificate.SharedKeys.v08530, maskMove157), (EN.Certificate.SharedKeys.v11477,
       maskMove429)]⟩,
     ⟨(blockIndex 19), (blockIndex 99), mark19, mark99, template91, [
       (EN.Certificate.SharedKeys.v08536, maskMove158), (EN.Certificate.SharedKeys.v11450,
       maskMove429)]⟩,
     ⟨(blockIndex 19), (blockIndex 100), mark19, mark100, template92, [
       (EN.Certificate.SharedKeys.v06538, maskMove186), (EN.Certificate.SharedKeys.v10601,
       maskMove470)]⟩,
     ⟨(blockIndex 19), (blockIndex 101), mark19, mark101, template92, [
       (EN.Certificate.SharedKeys.v06636, maskMove186), (EN.Certificate.SharedKeys.v10685,
       maskMove470)]⟩,
     ⟨(blockIndex 19), (blockIndex 102), mark19, mark102, template92, [
       (EN.Certificate.SharedKeys.v06447, maskMove186), (EN.Certificate.SharedKeys.v10454,
       maskMove470)]⟩,
     ⟨(blockIndex 19), (blockIndex 103), mark19, mark103, template92, [
       (EN.Certificate.SharedKeys.v06496, maskMove186), (EN.Certificate.SharedKeys.v10510,
       maskMove470)]⟩,
     ⟨(blockIndex 19), (blockIndex 104), mark19, mark104, template92, [
       (EN.Certificate.SharedKeys.v06601, maskMove186), (EN.Certificate.SharedKeys.v10664,
       maskMove470)]⟩,
     ⟨(blockIndex 19), (blockIndex 105), mark19, mark105, template92, [
       (EN.Certificate.SharedKeys.v06622, maskMove186), (EN.Certificate.SharedKeys.v10636,
       maskMove470)]⟩,
     ⟨(blockIndex 19), (blockIndex 106), mark19, mark106, template92, [
       (EN.Certificate.SharedKeys.v06643, maskMove186), (EN.Certificate.SharedKeys.v10692,
       maskMove470)]⟩,
     ⟨(blockIndex 19), (blockIndex 107), mark19, mark107, template93, [
       (EN.Certificate.SharedKeys.v09247, maskMove189), (EN.Certificate.SharedKeys.v11566,
       maskMove473)]⟩,
     ⟨(blockIndex 19), (blockIndex 108), mark19, mark108, template93, [
       (EN.Certificate.SharedKeys.v09321, maskMove189), (EN.Certificate.SharedKeys.v11598,
       maskMove473)]⟩,
     ⟨(blockIndex 19), (blockIndex 109), mark19, mark109, template93, [
       (EN.Certificate.SharedKeys.v09334, maskMove189), (EN.Certificate.SharedKeys.v11566,
       maskMove474)]⟩,
     ⟨(blockIndex 19), (blockIndex 110), mark19, mark110, template93, [
       (EN.Certificate.SharedKeys.v09206, maskMove189), (EN.Certificate.SharedKeys.v11521,
       maskMove473)]⟩,
     ⟨(blockIndex 19), (blockIndex 111), mark19, mark111, template93, [
       (EN.Certificate.SharedKeys.v09253, maskMove190), (EN.Certificate.SharedKeys.v11572,
       maskMove475)]⟩,
     ⟨(blockIndex 19), (blockIndex 112), mark19, mark112, template93, [
       (EN.Certificate.SharedKeys.v09327, maskMove190), (EN.Certificate.SharedKeys.v11603,
       maskMove475)]⟩,
     ⟨(blockIndex 19), (blockIndex 113), mark19, mark113, template93, [
       (EN.Certificate.SharedKeys.v09307, maskMove189), (EN.Certificate.SharedKeys.v11521,
       maskMove474)]⟩,
     ⟨(blockIndex 19), (blockIndex 114), mark19, mark114, template93, [
       (EN.Certificate.SharedKeys.v09341, maskMove189), (EN.Certificate.SharedKeys.v11572,
       maskMove476)]⟩,
     ⟨(blockIndex 19), (blockIndex 115), mark19, mark115, template94, [
       (EN.Certificate.SharedKeys.v06931, maskMove201), (EN.Certificate.SharedKeys.v10867,
       maskMove485)]⟩,
     ⟨(blockIndex 19), (blockIndex 116), mark19, mark116, template94, [
       (EN.Certificate.SharedKeys.v06995, maskMove201), (EN.Certificate.SharedKeys.v10918,
       maskMove486)]⟩,
     ⟨(blockIndex 19), (blockIndex 117), mark19, mark117, template94, [
       (EN.Certificate.SharedKeys.v06845, maskMove201), (EN.Certificate.SharedKeys.v10774,
       maskMove486)]⟩,
     ⟨(blockIndex 19), (blockIndex 118), mark19, mark118, template94, [
       (EN.Certificate.SharedKeys.v06898, maskMove201), (EN.Certificate.SharedKeys.v10819,
       maskMove486)]⟩,
     ⟨(blockIndex 19), (blockIndex 119), mark19, mark119, template94, [
       (EN.Certificate.SharedKeys.v06898, maskMove202), (EN.Certificate.SharedKeys.v10789,
       maskMove485)]⟩,
     ⟨(blockIndex 19), (blockIndex 120), mark19, mark120, template94, [
       (EN.Certificate.SharedKeys.v06981, maskMove201), (EN.Certificate.SharedKeys.v10899,
       maskMove486)]⟩,
     ⟨(blockIndex 19), (blockIndex 121), mark19, mark121, template94, [
       (EN.Certificate.SharedKeys.v06981, maskMove202), (EN.Certificate.SharedKeys.v10885,
       maskMove486)]⟩,
     ⟨(blockIndex 19), (blockIndex 122), mark19, mark122, template94, [
       (EN.Certificate.SharedKeys.v07001, maskMove201), (EN.Certificate.SharedKeys.v10912,
       maskMove485)]⟩,
     ⟨(blockIndex 19), (blockIndex 123), mark19, mark123, template95, [
       (EN.Certificate.SharedKeys.v09428, maskMove205), (EN.Certificate.SharedKeys.v11721,
       maskMove489)]⟩,
     ⟨(blockIndex 19), (blockIndex 124), mark19, mark124, template95, [
       (EN.Certificate.SharedKeys.v09471, maskMove205), (EN.Certificate.SharedKeys.v11753,
       maskMove489)]⟩,
     ⟨(blockIndex 19), (blockIndex 125), mark19, mark125, template95, [
       (EN.Certificate.SharedKeys.v09484, maskMove205), (EN.Certificate.SharedKeys.v11721,
       maskMove490)]⟩,
     ⟨(blockIndex 19), (blockIndex 126), mark19, mark126, template95, [
       (EN.Certificate.SharedKeys.v09391, maskMove205), (EN.Certificate.SharedKeys.v11676,
       maskMove489)]⟩] (by checked_rfl)

end Representatives1504

end EN.Certificate.ReplayFlagActions.Block338
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock338.B0003 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives1536


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 127), mark19, mark127, template95, [
      (EN.Certificate.SharedKeys.v09434, maskMove207), (EN.Certificate.SharedKeys.v11727,
      maskMove491)]⟩,
     ⟨(blockIndex 19), (blockIndex 128), mark19, mark128, template95, [
       (EN.Certificate.SharedKeys.v09398, maskMove206), (EN.Certificate.SharedKeys.v11633,
       maskMove489)]⟩,
     ⟨(blockIndex 19), (blockIndex 129), mark19, mark129, template95, [
       (EN.Certificate.SharedKeys.v09477, maskMove207), (EN.Certificate.SharedKeys.v11758,
       maskMove491)]⟩,
     ⟨(blockIndex 19), (blockIndex 130), mark19, mark130, template95, [
       (EN.Certificate.SharedKeys.v09464, maskMove205), (EN.Certificate.SharedKeys.v11676,
       maskMove490)]⟩,
     ⟨(blockIndex 19), (blockIndex 131), mark19, mark131, template95, [
       (EN.Certificate.SharedKeys.v09489, maskMove208), (EN.Certificate.SharedKeys.v11727,
       maskMove492)]⟩,
     ⟨(blockIndex 19), (blockIndex 132), mark19, mark132, template96, [
       (EN.Certificate.SharedKeys.v01584, maskMove6)]⟩,
     ⟨(blockIndex 19), (blockIndex 133), mark19, mark133, template96, [
       (EN.Certificate.SharedKeys.v01663, maskMove6)]⟩,
     ⟨(blockIndex 19), (blockIndex 134), mark19, mark134, template96, [
       (EN.Certificate.SharedKeys.v01505, maskMove6)]⟩,
     ⟨(blockIndex 19), (blockIndex 135), mark19, mark135, template96, [
       (EN.Certificate.SharedKeys.v01602, maskMove7)]⟩,
     ⟨(blockIndex 19), (blockIndex 136), mark19, mark136, template96, [
       (EN.Certificate.SharedKeys.v01681, maskMove7)]⟩,
     ⟨(blockIndex 20), (blockIndex 20), mark20, mark20, template61, [
       (EN.Certificate.SharedKeys.v00535, maskMove3)]⟩,
     ⟨(blockIndex 20), (blockIndex 21), mark20, mark21, template62, [
       (EN.Certificate.SharedKeys.v01459, maskMove7)]⟩,
     ⟨(blockIndex 20), (blockIndex 22), mark20, mark22, template61, [
       (EN.Certificate.SharedKeys.v00571, maskMove2)]⟩,
     ⟨(blockIndex 20), (blockIndex 23), mark20, mark23, template62, [
       (EN.Certificate.SharedKeys.v01479, maskMove7)]⟩,
     ⟨(blockIndex 20), (blockIndex 24), mark20, mark24, template62, [
       (EN.Certificate.SharedKeys.v01496, maskMove7)]⟩,
     ⟨(blockIndex 20), (blockIndex 25), mark20, mark25, template61, [
       (EN.Certificate.SharedKeys.v00557, maskMove3)]⟩,
     ⟨(blockIndex 20), (blockIndex 26), mark20, mark26, template62, [
       (EN.Certificate.SharedKeys.v01516, maskMove7)]⟩,
     ⟨(blockIndex 20), (blockIndex 27), mark20, mark27, template63, [
       (EN.Certificate.SharedKeys.v02817, maskMove9)]⟩,
     ⟨(blockIndex 20), (blockIndex 28), mark20, mark28, template63, [
       (EN.Certificate.SharedKeys.v02879, maskMove9)]⟩,
     ⟨(blockIndex 20), (blockIndex 29), mark20, mark29, template63, [
       (EN.Certificate.SharedKeys.v02921, maskMove9)]⟩,
     ⟨(blockIndex 20), (blockIndex 30), mark20, mark30, template63, [
       (EN.Certificate.SharedKeys.v02803, maskMove9)]⟩,
     ⟨(blockIndex 20), (blockIndex 31), mark20, mark31, template63, [
       (EN.Certificate.SharedKeys.v02858, maskMove9)]⟩,
     ⟨(blockIndex 20), (blockIndex 32), mark20, mark32, template63, [
       (EN.Certificate.SharedKeys.v02837, maskMove9)]⟩,
     ⟨(blockIndex 20), (blockIndex 33), mark20, mark33, template63, [
       (EN.Certificate.SharedKeys.v02900, maskMove9)]⟩,
     ⟨(blockIndex 20), (blockIndex 38), mark20, mark38, template64, [
       (EN.Certificate.SharedKeys.v00538, maskMove2)]⟩,
     ⟨(blockIndex 20), (blockIndex 39), mark20, mark39, template65, [
       (EN.Certificate.SharedKeys.v01455, maskMove11)]⟩,
     ⟨(blockIndex 20), (blockIndex 40), mark20, mark40, template64, [
       (EN.Certificate.SharedKeys.v00567, maskMove2)]⟩,
     ⟨(blockIndex 20), (blockIndex 41), mark20, mark41, template65, [
       (EN.Certificate.SharedKeys.v01511, maskMove11)]⟩,
     ⟨(blockIndex 20), (blockIndex 42), mark20, mark42, template64, [
       (EN.Certificate.SharedKeys.v00567, maskMove3)]⟩,
     ⟨(blockIndex 20), (blockIndex 43), mark20, mark43, template65, [
       (EN.Certificate.SharedKeys.v01474, maskMove11)]⟩,
     ⟨(blockIndex 20), (blockIndex 44), mark20, mark44, template65, [
       (EN.Certificate.SharedKeys.v01492, maskMove11)]⟩,
     ⟨(blockIndex 20), (blockIndex 45), mark20, mark45, template66, [
       (EN.Certificate.SharedKeys.v02874, maskMove13)]⟩] (by checked_rfl)

end Representatives1536

namespace Representatives1568


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 46), mark20, mark46, template66, [
      (EN.Certificate.SharedKeys.v02814, maskMove13)]⟩,
     ⟨(blockIndex 20), (blockIndex 47), mark20, mark47, template66, [
       (EN.Certificate.SharedKeys.v02916, maskMove13)]⟩,
     ⟨(blockIndex 20), (blockIndex 48), mark20, mark48, template66, [
       (EN.Certificate.SharedKeys.v02798, maskMove13)]⟩,
     ⟨(blockIndex 20), (blockIndex 49), mark20, mark49, template66, [
       (EN.Certificate.SharedKeys.v02895, maskMove13)]⟩,
     ⟨(blockIndex 20), (blockIndex 50), mark20, mark50, template66, [
       (EN.Certificate.SharedKeys.v02853, maskMove13)]⟩,
     ⟨(blockIndex 20), (blockIndex 51), mark20, mark51, template66, [
       (EN.Certificate.SharedKeys.v02832, maskMove13)]⟩,
     ⟨(blockIndex 20), (blockIndex 52), mark20, mark52, template67, [
       (EN.Certificate.SharedKeys.v01772, maskMove14)]⟩,
     ⟨(blockIndex 20), (blockIndex 53), mark20, mark53, template67, [
       (EN.Certificate.SharedKeys.v01768, maskMove16)]⟩,
     ⟨(blockIndex 20), (blockIndex 54), mark20, mark54, template67, [
       (EN.Certificate.SharedKeys.v01756, maskMove25)]⟩,
     ⟨(blockIndex 20), (blockIndex 55), mark20, mark55, template67, [
       (EN.Certificate.SharedKeys.v01771, maskMove22)]⟩,
     ⟨(blockIndex 20), (blockIndex 56), mark20, mark56, template67, [
       (EN.Certificate.SharedKeys.v01771, maskMove23)]⟩,
     ⟨(blockIndex 20), (blockIndex 57), mark20, mark57, template67, [
       (EN.Certificate.SharedKeys.v01767, maskMove24)]⟩,
     ⟨(blockIndex 20), (blockIndex 58), mark20, mark58, template67, [
       (EN.Certificate.SharedKeys.v01767, maskMove25)]⟩,
     ⟨(blockIndex 20), (blockIndex 59), mark20, mark59, template68, [
       (EN.Certificate.SharedKeys.v03304, maskMove26)]⟩,
     ⟨(blockIndex 20), (blockIndex 60), mark20, mark60, template68, [
       (EN.Certificate.SharedKeys.v03299, maskMove27)]⟩,
     ⟨(blockIndex 20), (blockIndex 61), mark20, mark61, template68, [
       (EN.Certificate.SharedKeys.v03332, maskMove29)]⟩,
     ⟨(blockIndex 20), (blockIndex 62), mark20, mark62, template68, [
       (EN.Certificate.SharedKeys.v03283, maskMove29)]⟩,
     ⟨(blockIndex 20), (blockIndex 63), mark20, mark63, template68, [
       (EN.Certificate.SharedKeys.v03320, maskMove28)]⟩,
     ⟨(blockIndex 20), (blockIndex 64), mark20, mark64, template68, [
       (EN.Certificate.SharedKeys.v03303, maskMove28)]⟩,
     ⟨(blockIndex 20), (blockIndex 65), mark20, mark65, template68, [
       (EN.Certificate.SharedKeys.v03316, maskMove29)]⟩,
     ⟨(blockIndex 20), (blockIndex 66), mark20, mark66, template68, [
       (EN.Certificate.SharedKeys.v03298, maskMove29)]⟩,
     ⟨(blockIndex 20), (blockIndex 67), mark20, mark67, template69, [
       (EN.Certificate.SharedKeys.v00564, maskMove0)]⟩,
     ⟨(blockIndex 20), (blockIndex 68), mark20, mark68, template70, [
       (EN.Certificate.SharedKeys.v02230, maskMove30)]⟩,
     ⟨(blockIndex 20), (blockIndex 69), mark20, mark69, template69, [
       (EN.Certificate.SharedKeys.v00554, maskMove1)]⟩,
     ⟨(blockIndex 20), (blockIndex 70), mark20, mark70, template70, [
       (EN.Certificate.SharedKeys.v02226, maskMove31)]⟩,
     ⟨(blockIndex 20), (blockIndex 71), mark20, mark71, template69, [
       (EN.Certificate.SharedKeys.v00533, maskMove1)]⟩,
     ⟨(blockIndex 20), (blockIndex 72), mark20, mark72, template70, [
       (EN.Certificate.SharedKeys.v02210, maskMove31)]⟩,
     ⟨(blockIndex 20), (blockIndex 73), mark20, mark73, template69, [
       (EN.Certificate.SharedKeys.v00564, maskMove2)]⟩,
     ⟨(blockIndex 20), (blockIndex 74), mark20, mark74, template70, [
       (EN.Certificate.SharedKeys.v02098, maskMove30)]⟩,
     ⟨(blockIndex 20), (blockIndex 75), mark20, mark75, template69, [
       (EN.Certificate.SharedKeys.v00554, maskMove3)]⟩,
     ⟨(blockIndex 20), (blockIndex 76), mark20, mark76, template70, [
       (EN.Certificate.SharedKeys.v02094, maskMove31)]⟩,
     ⟨(blockIndex 20), (blockIndex 77), mark20, mark77, template70, [
       (EN.Certificate.SharedKeys.v02173, maskMove31)]⟩] (by checked_rfl)

end Representatives1568

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives1600


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 78), mark20, mark78, template71, [
      (EN.Certificate.SharedKeys.v03215, maskMove32)]⟩,
     ⟨(blockIndex 20), (blockIndex 79), mark20, mark79, template71, [
       (EN.Certificate.SharedKeys.v03214, maskMove33)]⟩,
     ⟨(blockIndex 20), (blockIndex 80), mark20, mark80, template71, [
       (EN.Certificate.SharedKeys.v03259, maskMove33)]⟩,
     ⟨(blockIndex 20), (blockIndex 81), mark20, mark81, template71, [
       (EN.Certificate.SharedKeys.v03271, maskMove35)]⟩,
     ⟨(blockIndex 20), (blockIndex 82), mark20, mark82, template71, [
       (EN.Certificate.SharedKeys.v03210, maskMove34)]⟩,
     ⟨(blockIndex 20), (blockIndex 83), mark20, mark83, template71, [
       (EN.Certificate.SharedKeys.v03209, maskMove35)]⟩,
     ⟨(blockIndex 20), (blockIndex 84), mark20, mark84, template71, [
       (EN.Certificate.SharedKeys.v03255, maskMove35)]⟩,
     ⟨(blockIndex 20), (blockIndex 85), mark20, mark85, template72, [
       (EN.Certificate.SharedKeys.v02856, maskMove37)]⟩,
     ⟨(blockIndex 20), (blockIndex 86), mark20, mark86, template72, [
       (EN.Certificate.SharedKeys.v02898, maskMove37)]⟩,
     ⟨(blockIndex 20), (blockIndex 87), mark20, mark87, template72, [
       (EN.Certificate.SharedKeys.v02801, maskMove37)]⟩,
     ⟨(blockIndex 20), (blockIndex 88), mark20, mark88, template72, [
       (EN.Certificate.SharedKeys.v02816, maskMove37)]⟩,
     ⟨(blockIndex 20), (blockIndex 89), mark20, mark89, template72, [
       (EN.Certificate.SharedKeys.v02835, maskMove37)]⟩,
     ⟨(blockIndex 20), (blockIndex 90), mark20, mark90, template72, [
       (EN.Certificate.SharedKeys.v02877, maskMove37)]⟩,
     ⟨(blockIndex 20), (blockIndex 91), mark20, mark91, template72, [
       (EN.Certificate.SharedKeys.v02919, maskMove37)]⟩,
     ⟨(blockIndex 20), (blockIndex 92), mark20, mark92, template73, [
       (EN.Certificate.SharedKeys.v03559, maskMove42)]⟩,
     ⟨(blockIndex 20), (blockIndex 93), mark20, mark93, template73, [
       (EN.Certificate.SharedKeys.v03578, maskMove42)]⟩,
     ⟨(blockIndex 20), (blockIndex 94), mark20, mark94, template73, [
       (EN.Certificate.SharedKeys.v03599, maskMove42)]⟩,
     ⟨(blockIndex 20), (blockIndex 95), mark20, mark95, template73, [
       (EN.Certificate.SharedKeys.v03532, maskMove44)]⟩,
     ⟨(blockIndex 20), (blockIndex 96), mark20, mark96, template73, [
       (EN.Certificate.SharedKeys.v03558, maskMove44)]⟩,
     ⟨(blockIndex 20), (blockIndex 97), mark20, mark97, template73, [
       (EN.Certificate.SharedKeys.v03545, maskMove45)]⟩,
     ⟨(blockIndex 20), (blockIndex 98), mark20, mark98, template73, [
       (EN.Certificate.SharedKeys.v03577, maskMove44)]⟩,
     ⟨(blockIndex 20), (blockIndex 99), mark20, mark99, template73, [
       (EN.Certificate.SharedKeys.v03598, maskMove44)]⟩,
     ⟨(blockIndex 20), (blockIndex 100), mark20, mark100, template74, [
       (EN.Certificate.SharedKeys.v02893, maskMove47)]⟩,
     ⟨(blockIndex 20), (blockIndex 101), mark20, mark101, template74, [
       (EN.Certificate.SharedKeys.v02851, maskMove47)]⟩,
     ⟨(blockIndex 20), (blockIndex 102), mark20, mark102, template74, [
       (EN.Certificate.SharedKeys.v02796, maskMove47)]⟩,
     ⟨(blockIndex 20), (blockIndex 103), mark20, mark103, template74, [
       (EN.Certificate.SharedKeys.v02872, maskMove47)]⟩,
     ⟨(blockIndex 20), (blockIndex 104), mark20, mark104, template74, [
       (EN.Certificate.SharedKeys.v02812, maskMove46)]⟩,
     ⟨(blockIndex 20), (blockIndex 105), mark20, mark105, template74, [
       (EN.Certificate.SharedKeys.v02830, maskMove47)]⟩,
     ⟨(blockIndex 20), (blockIndex 106), mark20, mark106, template74, [
       (EN.Certificate.SharedKeys.v02914, maskMove47)]⟩,
     ⟨(blockIndex 20), (blockIndex 107), mark20, mark107, template75, [
       (EN.Certificate.SharedKeys.v03573, maskMove52)]⟩,
     ⟨(blockIndex 20), (blockIndex 108), mark20, mark108, template75, [
       (EN.Certificate.SharedKeys.v03556, maskMove48)]⟩,
     ⟨(blockIndex 20), (blockIndex 109), mark20, mark109, template75, [
       (EN.Certificate.SharedKeys.v03594, maskMove52)]⟩] (by checked_rfl)

end Representatives1600

namespace Representatives1632


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 110), mark20, mark110, template75, [
      (EN.Certificate.SharedKeys.v03528, maskMove54)]⟩,
     ⟨(blockIndex 20), (blockIndex 111), mark20, mark111, template75, [
       (EN.Certificate.SharedKeys.v03572, maskMove54)]⟩,
     ⟨(blockIndex 20), (blockIndex 112), mark20, mark112, template75, [
       (EN.Certificate.SharedKeys.v03555, maskMove50)]⟩,
     ⟨(blockIndex 20), (blockIndex 113), mark20, mark113, template75, [
       (EN.Certificate.SharedKeys.v03541, maskMove55)]⟩,
     ⟨(blockIndex 20), (blockIndex 114), mark20, mark114, template75, [
       (EN.Certificate.SharedKeys.v03593, maskMove54)]⟩,
     ⟨(blockIndex 20), (blockIndex 115), mark20, mark115, template76, [
       (EN.Certificate.SharedKeys.v03319, maskMove56)]⟩,
     ⟨(blockIndex 20), (blockIndex 116), mark20, mark116, template76, [
       (EN.Certificate.SharedKeys.v03315, maskMove58)]⟩,
     ⟨(blockIndex 20), (blockIndex 117), mark20, mark117, template76, [
       (EN.Certificate.SharedKeys.v03282, maskMove58)]⟩,
     ⟨(blockIndex 20), (blockIndex 118), mark20, mark118, template76, [
       (EN.Certificate.SharedKeys.v03302, maskMove56)]⟩,
     ⟨(blockIndex 20), (blockIndex 119), mark20, mark119, template76, [
       (EN.Certificate.SharedKeys.v03302, maskMove57)]⟩,
     ⟨(blockIndex 20), (blockIndex 120), mark20, mark120, template76, [
       (EN.Certificate.SharedKeys.v03297, maskMove58)]⟩,
     ⟨(blockIndex 20), (blockIndex 121), mark20, mark121, template76, [
       (EN.Certificate.SharedKeys.v03297, maskMove59)]⟩,
     ⟨(blockIndex 20), (blockIndex 122), mark20, mark122, template76, [
       (EN.Certificate.SharedKeys.v03331, maskMove58)]⟩,
     ⟨(blockIndex 20), (blockIndex 123), mark20, mark123, template77, [
       (EN.Certificate.SharedKeys.v03682, maskMove60)]⟩,
     ⟨(blockIndex 20), (blockIndex 124), mark20, mark124, template77, [
       (EN.Certificate.SharedKeys.v03677, maskMove62)]⟩,
     ⟨(blockIndex 20), (blockIndex 125), mark20, mark125, template77, [
       (EN.Certificate.SharedKeys.v03698, maskMove62)]⟩,
     ⟨(blockIndex 20), (blockIndex 126), mark20, mark126, template77, [
       (EN.Certificate.SharedKeys.v03649, maskMove68)]⟩,
     ⟨(blockIndex 20), (blockIndex 127), mark20, mark127, template77, [
       (EN.Certificate.SharedKeys.v03681, maskMove66)]⟩,
     ⟨(blockIndex 20), (blockIndex 128), mark20, mark128, template77, [
       (EN.Certificate.SharedKeys.v03662, maskMove66)]⟩,
     ⟨(blockIndex 20), (blockIndex 129), mark20, mark129, template77, [
       (EN.Certificate.SharedKeys.v03676, maskMove68)]⟩,
     ⟨(blockIndex 20), (blockIndex 130), mark20, mark130, template77, [
       (EN.Certificate.SharedKeys.v03658, maskMove70)]⟩,
     ⟨(blockIndex 20), (blockIndex 131), mark20, mark131, template77, [
       (EN.Certificate.SharedKeys.v03697, maskMove68)]⟩,
     ⟨(blockIndex 20), (blockIndex 132), mark20, mark132, template78, [
       (EN.Certificate.SharedKeys.v00563, maskMove0)]⟩,
     ⟨(blockIndex 20), (blockIndex 133), mark20, mark133, template78, [
       (EN.Certificate.SharedKeys.v00553, maskMove1)]⟩,
     ⟨(blockIndex 20), (blockIndex 134), mark20, mark134, template78, [
       (EN.Certificate.SharedKeys.v00531, maskMove3)]⟩,
     ⟨(blockIndex 20), (blockIndex 135), mark20, mark135, template78, [
       (EN.Certificate.SharedKeys.v00561, maskMove2)]⟩,
     ⟨(blockIndex 20), (blockIndex 136), mark20, mark136, template78, [
       (EN.Certificate.SharedKeys.v00551, maskMove3)]⟩,
     ⟨(blockIndex 21), (blockIndex 21), mark21, mark21, template79, [
       (EN.Certificate.SharedKeys.v04129, maskMove78), (EN.Certificate.SharedKeys.v07298,
       maskMove347)]⟩,
     ⟨(blockIndex 21), (blockIndex 22), mark21, mark22, template80, [
       (EN.Certificate.SharedKeys.v01479, maskMove7)]⟩,
     ⟨(blockIndex 21), (blockIndex 23), mark21, mark23, template79, [
       (EN.Certificate.SharedKeys.v04134, maskMove78), (EN.Certificate.SharedKeys.v07309,
       maskMove347)]⟩,
     ⟨(blockIndex 21), (blockIndex 24), mark21, mark24, template79, [
       (EN.Certificate.SharedKeys.v04141, maskMove79), (EN.Certificate.SharedKeys.v07303,
       maskMove348)]⟩,
     ⟨(blockIndex 21), (blockIndex 25), mark21, mark25, template80, [
       (EN.Certificate.SharedKeys.v01516, maskMove7)]⟩] (by checked_rfl)

end Representatives1632

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives1664


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 26), mark21, mark26, template79, [
      (EN.Certificate.SharedKeys.v04146, maskMove78), (EN.Certificate.SharedKeys.v07315,
      maskMove347)]⟩,
     ⟨(blockIndex 21), (blockIndex 27), mark21, mark27, template81, [
       (EN.Certificate.SharedKeys.v05696, maskMove81), (EN.Certificate.SharedKeys.v10066,
       maskMove349)]⟩,
     ⟨(blockIndex 21), (blockIndex 28), mark21, mark28, template81, [
       (EN.Certificate.SharedKeys.v05723, maskMove81), (EN.Certificate.SharedKeys.v10087,
       maskMove349)]⟩,
     ⟨(blockIndex 21), (blockIndex 29), mark21, mark29, template81, [
       (EN.Certificate.SharedKeys.v05737, maskMove81), (EN.Certificate.SharedKeys.v10101,
       maskMove349)]⟩,
     ⟨(blockIndex 21), (blockIndex 30), mark21, mark30, template81, [
       (EN.Certificate.SharedKeys.v05690, maskMove81), (EN.Certificate.SharedKeys.v10054,
       maskMove349)]⟩,
     ⟨(blockIndex 21), (blockIndex 31), mark21, mark31, template81, [
       (EN.Certificate.SharedKeys.v05709, maskMove81), (EN.Certificate.SharedKeys.v10080,
       maskMove349)]⟩,
     ⟨(blockIndex 21), (blockIndex 32), mark21, mark32, template81, [
       (EN.Certificate.SharedKeys.v05702, maskMove81), (EN.Certificate.SharedKeys.v10060,
       maskMove349)]⟩,
     ⟨(blockIndex 21), (blockIndex 33), mark21, mark33, template81, [
       (EN.Certificate.SharedKeys.v05730, maskMove81), (EN.Certificate.SharedKeys.v10094,
       maskMove349)]⟩,
     ⟨(blockIndex 21), (blockIndex 39), mark21, mark39, template83, [
       (EN.Certificate.SharedKeys.v04257, maskMove88), (EN.Certificate.SharedKeys.v07628,
       maskMove358)]⟩,
     ⟨(blockIndex 21), (blockIndex 40), mark21, mark40, template82, [
       (EN.Certificate.SharedKeys.v01474, maskMove7)]⟩,
     ⟨(blockIndex 21), (blockIndex 41), mark21, mark41, template83, [
       (EN.Certificate.SharedKeys.v04262, maskMove88), (EN.Certificate.SharedKeys.v07638,
       maskMove358)]⟩,
     ⟨(blockIndex 21), (blockIndex 42), mark21, mark42, template82, [
       (EN.Certificate.SharedKeys.v01511, maskMove7)]⟩,
     ⟨(blockIndex 21), (blockIndex 43), mark21, mark43, template83, [
       (EN.Certificate.SharedKeys.v04262, maskMove89), (EN.Certificate.SharedKeys.v07638,
       maskMove359)]⟩,
     ⟨(blockIndex 21), (blockIndex 44), mark21, mark44, template83, [
       (EN.Certificate.SharedKeys.v04269, maskMove89), (EN.Certificate.SharedKeys.v07632,
       maskMove359)]⟩,
     ⟨(blockIndex 21), (blockIndex 45), mark21, mark45, template84, [
       (EN.Certificate.SharedKeys.v06414, maskMove90), (EN.Certificate.SharedKeys.v10421,
       maskMove360)]⟩,
     ⟨(blockIndex 21), (blockIndex 46), mark21, mark46, template84, [
       (EN.Certificate.SharedKeys.v06435, maskMove90), (EN.Certificate.SharedKeys.v10449,
       maskMove360)]⟩,
     ⟨(blockIndex 21), (blockIndex 47), mark21, mark47, template84, [
       (EN.Certificate.SharedKeys.v06456, maskMove90), (EN.Certificate.SharedKeys.v10463,
       maskMove360)]⟩,
     ⟨(blockIndex 21), (blockIndex 48), mark21, mark48, template84, [
       (EN.Certificate.SharedKeys.v06407, maskMove90), (EN.Certificate.SharedKeys.v10414,
       maskMove360)]⟩,
     ⟨(blockIndex 21), (blockIndex 49), mark21, mark49, template84, [
       (EN.Certificate.SharedKeys.v06421, maskMove90), (EN.Certificate.SharedKeys.v10435,
       maskMove360)]⟩,
     ⟨(blockIndex 21), (blockIndex 50), mark21, mark50, template84, [
       (EN.Certificate.SharedKeys.v06449, maskMove90), (EN.Certificate.SharedKeys.v10456,
       maskMove360)]⟩,
     ⟨(blockIndex 21), (blockIndex 51), mark21, mark51, template84, [
       (EN.Certificate.SharedKeys.v06442, maskMove90), (EN.Certificate.SharedKeys.v10442,
       maskMove360)]⟩,
     ⟨(blockIndex 21), (blockIndex 52), mark21, mark52, template85, [
       (EN.Certificate.SharedKeys.v04380, maskMove102), (EN.Certificate.SharedKeys.v07887,
       maskMove373)]⟩,
     ⟨(blockIndex 21), (blockIndex 53), mark21, mark53, template85, [
       (EN.Certificate.SharedKeys.v04391, maskMove102), (EN.Certificate.SharedKeys.v07900,
       maskMove373)]⟩,
     ⟨(blockIndex 21), (blockIndex 54), mark21, mark54, template85, [
       (EN.Certificate.SharedKeys.v04374, maskMove107), (EN.Certificate.SharedKeys.v07868,
       maskMove374)]⟩,
     ⟨(blockIndex 21), (blockIndex 55), mark21, mark55, template85, [
       (EN.Certificate.SharedKeys.v04379, maskMove106), (EN.Certificate.SharedKeys.v07886,
       maskMove374)]⟩,
     ⟨(blockIndex 21), (blockIndex 56), mark21, mark56, template85, [
       (EN.Certificate.SharedKeys.v04379, maskMove107), (EN.Certificate.SharedKeys.v07874,
       maskMove374)]⟩,
     ⟨(blockIndex 21), (blockIndex 57), mark21, mark57, template85, [
       (EN.Certificate.SharedKeys.v04390, maskMove106), (EN.Certificate.SharedKeys.v07899,
       maskMove374)]⟩,
     ⟨(blockIndex 21), (blockIndex 58), mark21, mark58, template85, [
       (EN.Certificate.SharedKeys.v04390, maskMove107), (EN.Certificate.SharedKeys.v07893,
       maskMove374)]⟩,
     ⟨(blockIndex 21), (blockIndex 59), mark21, mark59, template86, [
       (EN.Certificate.SharedKeys.v06821, maskMove110), (EN.Certificate.SharedKeys.v10741,
       maskMove377)]⟩,
     ⟨(blockIndex 21), (blockIndex 60), mark21, mark60, template86, [
       (EN.Certificate.SharedKeys.v06840, maskMove110), (EN.Certificate.SharedKeys.v10769,
       maskMove377)]⟩,
     ⟨(blockIndex 21), (blockIndex 61), mark21, mark61, template86, [
       (EN.Certificate.SharedKeys.v06852, maskMove111), (EN.Certificate.SharedKeys.v10783,
       maskMove377)]⟩,
     ⟨(blockIndex 21), (blockIndex 62), mark21, mark62, template86, [
       (EN.Certificate.SharedKeys.v06814, maskMove111), (EN.Certificate.SharedKeys.v10729,
       maskMove377)]⟩] (by checked_rfl)

end Representatives1664

namespace Representatives1696


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 63), mark21, mark63, template86, [
      (EN.Certificate.SharedKeys.v06827, maskMove111), (EN.Certificate.SharedKeys.v10755,
      maskMove377)]⟩,
     ⟨(blockIndex 21), (blockIndex 64), mark21, mark64, template86, [
       (EN.Certificate.SharedKeys.v06820, maskMove111), (EN.Certificate.SharedKeys.v10735,
       maskMove377)]⟩,
     ⟨(blockIndex 21), (blockIndex 65), mark21, mark65, template86, [
       (EN.Certificate.SharedKeys.v06846, maskMove111), (EN.Certificate.SharedKeys.v10776,
       maskMove377)]⟩,
     ⟨(blockIndex 21), (blockIndex 66), mark21, mark66, template86, [
       (EN.Certificate.SharedKeys.v06839, maskMove111), (EN.Certificate.SharedKeys.v10762,
       maskMove377)]⟩,
     ⟨(blockIndex 21), (blockIndex 67), mark21, mark67, template87, [
       (EN.Certificate.SharedKeys.v01470, maskMove6)]⟩,
     ⟨(blockIndex 21), (blockIndex 68), mark21, mark68, template88, [
       (EN.Certificate.SharedKeys.v05272, maskMove139), (EN.Certificate.SharedKeys.v09821,
       maskMove405)]⟩,
     ⟨(blockIndex 21), (blockIndex 69), mark21, mark69, template87, [
       (EN.Certificate.SharedKeys.v01507, maskMove6)]⟩,
     ⟨(blockIndex 21), (blockIndex 70), mark21, mark70, template88, [
       (EN.Certificate.SharedKeys.v05300, maskMove139), (EN.Certificate.SharedKeys.v09835,
       maskMove405)]⟩,
     ⟨(blockIndex 21), (blockIndex 71), mark21, mark71, template87, [
       (EN.Certificate.SharedKeys.v01452, maskMove6)]⟩,
     ⟨(blockIndex 21), (blockIndex 72), mark21, mark72, template88, [
       (EN.Certificate.SharedKeys.v05265, maskMove139), (EN.Certificate.SharedKeys.v09800,
       maskMove405)]⟩,
     ⟨(blockIndex 21), (blockIndex 73), mark21, mark73, template87, [
       (EN.Certificate.SharedKeys.v01470, maskMove7)]⟩,
     ⟨(blockIndex 21), (blockIndex 74), mark21, mark74, template88, [
       (EN.Certificate.SharedKeys.v05223, maskMove139), (EN.Certificate.SharedKeys.v09807,
       maskMove405)]⟩,
     ⟨(blockIndex 21), (blockIndex 75), mark21, mark75, template87, [
       (EN.Certificate.SharedKeys.v01507, maskMove7)]⟩,
     ⟨(blockIndex 21), (blockIndex 76), mark21, mark76, template88, [
       (EN.Certificate.SharedKeys.v05286, maskMove139), (EN.Certificate.SharedKeys.v09828,
       maskMove405)]⟩,
     ⟨(blockIndex 21), (blockIndex 77), mark21, mark77, template88, [
       (EN.Certificate.SharedKeys.v05293, maskMove139), (EN.Certificate.SharedKeys.v09842,
       maskMove405)]⟩,
     ⟨(blockIndex 21), (blockIndex 78), mark21, mark78, template89, [
       (EN.Certificate.SharedKeys.v08355, maskMove141), (EN.Certificate.SharedKeys.v11085,
       maskMove408)]⟩,
     ⟨(blockIndex 21), (blockIndex 79), mark21, mark79, template89, [
       (EN.Certificate.SharedKeys.v08409, maskMove141), (EN.Certificate.SharedKeys.v11111,
       maskMove408)]⟩,
     ⟨(blockIndex 21), (blockIndex 80), mark21, mark80, template89, [
       (EN.Certificate.SharedKeys.v08416, maskMove141), (EN.Certificate.SharedKeys.v11098,
       maskMove408)]⟩,
     ⟨(blockIndex 21), (blockIndex 81), mark21, mark81, template89, [
       (EN.Certificate.SharedKeys.v08396, maskMove142), (EN.Certificate.SharedKeys.v11078,
       maskMove409)]⟩,
     ⟨(blockIndex 21), (blockIndex 82), mark21, mark82, template89, [
       (EN.Certificate.SharedKeys.v08354, maskMove142), (EN.Certificate.SharedKeys.v11084,
       maskMove409)]⟩,
     ⟨(blockIndex 21), (blockIndex 83), mark21, mark83, template89, [
       (EN.Certificate.SharedKeys.v08408, maskMove142), (EN.Certificate.SharedKeys.v11110,
       maskMove409)]⟩,
     ⟨(blockIndex 21), (blockIndex 84), mark21, mark84, template89, [
       (EN.Certificate.SharedKeys.v08415, maskMove142), (EN.Certificate.SharedKeys.v11097,
       maskMove409)]⟩,
     ⟨(blockIndex 21), (blockIndex 85), mark21, mark85, template90, [
       (EN.Certificate.SharedKeys.v05707, maskMove148), (EN.Certificate.SharedKeys.v10078,
       maskMove417)]⟩,
     ⟨(blockIndex 21), (blockIndex 86), mark21, mark86, template90, [
       (EN.Certificate.SharedKeys.v05728, maskMove148), (EN.Certificate.SharedKeys.v10092,
       maskMove417)]⟩,
     ⟨(blockIndex 21), (blockIndex 87), mark21, mark87, template90, [
       (EN.Certificate.SharedKeys.v05688, maskMove148), (EN.Certificate.SharedKeys.v10052,
       maskMove417)]⟩,
     ⟨(blockIndex 21), (blockIndex 88), mark21, mark88, template90, [
       (EN.Certificate.SharedKeys.v05695, maskMove148), (EN.Certificate.SharedKeys.v10064,
       maskMove417)]⟩,
     ⟨(blockIndex 21), (blockIndex 89), mark21, mark89, template90, [
       (EN.Certificate.SharedKeys.v05700, maskMove148), (EN.Certificate.SharedKeys.v10059,
       maskMove417)]⟩,
     ⟨(blockIndex 21), (blockIndex 90), mark21, mark90, template90, [
       (EN.Certificate.SharedKeys.v05721, maskMove148), (EN.Certificate.SharedKeys.v10085,
       maskMove417)]⟩,
     ⟨(blockIndex 21), (blockIndex 91), mark21, mark91, template90, [
       (EN.Certificate.SharedKeys.v05735, maskMove148), (EN.Certificate.SharedKeys.v10099,
       maskMove417)]⟩,
     ⟨(blockIndex 21), (blockIndex 92), mark21, mark92, template91, [
       (EN.Certificate.SharedKeys.v08492, maskMove155), (EN.Certificate.SharedKeys.v11310,
       maskMove428)]⟩,
     ⟨(blockIndex 21), (blockIndex 93), mark21, mark93, template91, [
       (EN.Certificate.SharedKeys.v08503, maskMove155), (EN.Certificate.SharedKeys.v11336,
       maskMove428)]⟩,
     ⟨(blockIndex 21), (blockIndex 94), mark21, mark94, template91, [
       (EN.Certificate.SharedKeys.v08510, maskMove155), (EN.Certificate.SharedKeys.v11323,
       maskMove428)]⟩] (by checked_rfl)

end Representatives1696

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives1728


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 95), mark21, mark95, template91, [
      (EN.Certificate.SharedKeys.v08480, maskMove157), (EN.Certificate.SharedKeys.v11303,
      maskMove429)]⟩,
     ⟨(blockIndex 21), (blockIndex 96), mark21, mark96, template91, [
       (EN.Certificate.SharedKeys.v08491, maskMove157), (EN.Certificate.SharedKeys.v11309,
       maskMove429)]⟩,
     ⟨(blockIndex 21), (blockIndex 97), mark21, mark97, template91, [
       (EN.Certificate.SharedKeys.v08486, maskMove158), (EN.Certificate.SharedKeys.v11264,
       maskMove429)]⟩,
     ⟨(blockIndex 21), (blockIndex 98), mark21, mark98, template91, [
       (EN.Certificate.SharedKeys.v08502, maskMove157), (EN.Certificate.SharedKeys.v11335,
       maskMove429)]⟩,
     ⟨(blockIndex 21), (blockIndex 99), mark21, mark99, template91, [
       (EN.Certificate.SharedKeys.v08509, maskMove157), (EN.Certificate.SharedKeys.v11322,
       maskMove429)]⟩,
     ⟨(blockIndex 21), (blockIndex 100), mark21, mark100, template92, [
       (EN.Certificate.SharedKeys.v06419, maskMove186), (EN.Certificate.SharedKeys.v10433,
       maskMove470)]⟩,
     ⟨(blockIndex 21), (blockIndex 101), mark21, mark101, template92, [
       (EN.Certificate.SharedKeys.v06447, maskMove186), (EN.Certificate.SharedKeys.v10454,
       maskMove470)]⟩,
     ⟨(blockIndex 21), (blockIndex 102), mark21, mark102, template92, [
       (EN.Certificate.SharedKeys.v06405, maskMove186), (EN.Certificate.SharedKeys.v10412,
       maskMove470)]⟩,
     ⟨(blockIndex 21), (blockIndex 103), mark21, mark103, template92, [
       (EN.Certificate.SharedKeys.v06412, maskMove186), (EN.Certificate.SharedKeys.v10419,
       maskMove470)]⟩,
     ⟨(blockIndex 21), (blockIndex 104), mark21, mark104, template92, [
       (EN.Certificate.SharedKeys.v06433, maskMove186), (EN.Certificate.SharedKeys.v10447,
       maskMove470)]⟩,
     ⟨(blockIndex 21), (blockIndex 105), mark21, mark105, template92, [
       (EN.Certificate.SharedKeys.v06440, maskMove186), (EN.Certificate.SharedKeys.v10440,
       maskMove470)]⟩,
     ⟨(blockIndex 21), (blockIndex 106), mark21, mark106, template92, [
       (EN.Certificate.SharedKeys.v06454, maskMove186), (EN.Certificate.SharedKeys.v10461,
       maskMove470)]⟩,
     ⟨(blockIndex 21), (blockIndex 107), mark21, mark107, template93, [
       (EN.Certificate.SharedKeys.v09187, maskMove189), (EN.Certificate.SharedKeys.v11490,
       maskMove473)]⟩,
     ⟨(blockIndex 21), (blockIndex 108), mark21, mark108, template93, [
       (EN.Certificate.SharedKeys.v09206, maskMove189), (EN.Certificate.SharedKeys.v11521,
       maskMove473)]⟩,
     ⟨(blockIndex 21), (blockIndex 109), mark21, mark109, template93, [
       (EN.Certificate.SharedKeys.v09213, maskMove189), (EN.Certificate.SharedKeys.v11508,
       maskMove473)]⟩,
     ⟨(blockIndex 21), (blockIndex 110), mark21, mark110, template93, [
       (EN.Certificate.SharedKeys.v09180, maskMove190), (EN.Certificate.SharedKeys.v11483,
       maskMove475)]⟩,
     ⟨(blockIndex 21), (blockIndex 111), mark21, mark111, template93, [
       (EN.Certificate.SharedKeys.v09186, maskMove190), (EN.Certificate.SharedKeys.v11489,
       maskMove475)]⟩,
     ⟨(blockIndex 21), (blockIndex 112), mark21, mark112, template93, [
       (EN.Certificate.SharedKeys.v09205, maskMove190), (EN.Certificate.SharedKeys.v11520,
       maskMove475)]⟩,
     ⟨(blockIndex 21), (blockIndex 113), mark21, mark113, template93, [
       (EN.Certificate.SharedKeys.v09199, maskMove190), (EN.Certificate.SharedKeys.v11502,
       maskMove475)]⟩,
     ⟨(blockIndex 21), (blockIndex 114), mark21, mark114, template93, [
       (EN.Certificate.SharedKeys.v09212, maskMove190), (EN.Certificate.SharedKeys.v11507,
       maskMove475)]⟩,
     ⟨(blockIndex 21), (blockIndex 115), mark21, mark115, template94, [
       (EN.Certificate.SharedKeys.v06826, maskMove201), (EN.Certificate.SharedKeys.v10753,
       maskMove486)]⟩,
     ⟨(blockIndex 21), (blockIndex 116), mark21, mark116, template94, [
       (EN.Certificate.SharedKeys.v06845, maskMove201), (EN.Certificate.SharedKeys.v10774,
       maskMove486)]⟩,
     ⟨(blockIndex 21), (blockIndex 117), mark21, mark117, template94, [
       (EN.Certificate.SharedKeys.v06813, maskMove201), (EN.Certificate.SharedKeys.v10727,
       maskMove486)]⟩,
     ⟨(blockIndex 21), (blockIndex 118), mark21, mark118, template94, [
       (EN.Certificate.SharedKeys.v06819, maskMove201), (EN.Certificate.SharedKeys.v10739,
       maskMove486)]⟩,
     ⟨(blockIndex 21), (blockIndex 119), mark21, mark119, template94, [
       (EN.Certificate.SharedKeys.v06819, maskMove202), (EN.Certificate.SharedKeys.v10734,
       maskMove486)]⟩,
     ⟨(blockIndex 21), (blockIndex 120), mark21, mark120, template94, [
       (EN.Certificate.SharedKeys.v06838, maskMove201), (EN.Certificate.SharedKeys.v10767,
       maskMove486)]⟩,
     ⟨(blockIndex 21), (blockIndex 121), mark21, mark121, template94, [
       (EN.Certificate.SharedKeys.v06838, maskMove202), (EN.Certificate.SharedKeys.v10760,
       maskMove486)]⟩,
     ⟨(blockIndex 21), (blockIndex 122), mark21, mark122, template94, [
       (EN.Certificate.SharedKeys.v06851, maskMove201), (EN.Certificate.SharedKeys.v10781,
       maskMove486)]⟩,
     ⟨(blockIndex 21), (blockIndex 123), mark21, mark123, template95, [
       (EN.Certificate.SharedKeys.v09372, maskMove205), (EN.Certificate.SharedKeys.v11645,
       maskMove489)]⟩,
     ⟨(blockIndex 21), (blockIndex 124), mark21, mark124, template95, [
       (EN.Certificate.SharedKeys.v09391, maskMove205), (EN.Certificate.SharedKeys.v11676,
       maskMove489)]⟩,
     ⟨(blockIndex 21), (blockIndex 125), mark21, mark125, template95, [
       (EN.Certificate.SharedKeys.v09398, maskMove205), (EN.Certificate.SharedKeys.v11663,
       maskMove489)]⟩,
     ⟨(blockIndex 21), (blockIndex 126), mark21, mark126, template95, [
       (EN.Certificate.SharedKeys.v09360, maskMove207), (EN.Certificate.SharedKeys.v11638,
       maskMove491)]⟩] (by checked_rfl)

end Representatives1728

namespace Representatives1760


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 127), mark21, mark127, template95, [
      (EN.Certificate.SharedKeys.v09371, maskMove207), (EN.Certificate.SharedKeys.v11644,
      maskMove491)]⟩,
     ⟨(blockIndex 21), (blockIndex 128), mark21, mark128, template95, [
       (EN.Certificate.SharedKeys.v09366, maskMove207), (EN.Certificate.SharedKeys.v11613,
       maskMove491)]⟩,
     ⟨(blockIndex 21), (blockIndex 129), mark21, mark129, template95, [
       (EN.Certificate.SharedKeys.v09390, maskMove207), (EN.Certificate.SharedKeys.v11675,
       maskMove491)]⟩,
     ⟨(blockIndex 21), (blockIndex 130), mark21, mark130, template95, [
       (EN.Certificate.SharedKeys.v09384, maskMove207), (EN.Certificate.SharedKeys.v11657,
       maskMove491)]⟩,
     ⟨(blockIndex 21), (blockIndex 131), mark21, mark131, template95, [
       (EN.Certificate.SharedKeys.v09397, maskMove207), (EN.Certificate.SharedKeys.v11662,
       maskMove491)]⟩,
     ⟨(blockIndex 21), (blockIndex 132), mark21, mark132, template96, [
       (EN.Certificate.SharedKeys.v01468, maskMove6)]⟩,
     ⟨(blockIndex 21), (blockIndex 133), mark21, mark133, template96, [
       (EN.Certificate.SharedKeys.v01505, maskMove6)]⟩,
     ⟨(blockIndex 21), (blockIndex 134), mark21, mark134, template96, [
       (EN.Certificate.SharedKeys.v01449, maskMove7)]⟩,
     ⟨(blockIndex 21), (blockIndex 135), mark21, mark135, template96, [
       (EN.Certificate.SharedKeys.v01465, maskMove7)]⟩,
     ⟨(blockIndex 21), (blockIndex 136), mark21, mark136, template96, [
       (EN.Certificate.SharedKeys.v01502, maskMove7)]⟩,
     ⟨(blockIndex 22), (blockIndex 22), mark22, mark22, template61, [
       (EN.Certificate.SharedKeys.v00606, maskMove2)]⟩,
     ⟨(blockIndex 22), (blockIndex 23), mark22, mark23, template62, [
       (EN.Certificate.SharedKeys.v01537, maskMove7)]⟩,
     ⟨(blockIndex 22), (blockIndex 24), mark22, mark24, template62, [
       (EN.Certificate.SharedKeys.v01574, maskMove7)]⟩,
     ⟨(blockIndex 22), (blockIndex 25), mark22, mark25, template61, [
       (EN.Certificate.SharedKeys.v00651, maskMove3)]⟩,
     ⟨(blockIndex 22), (blockIndex 26), mark22, mark26, template62, [
       (EN.Certificate.SharedKeys.v01595, maskMove7)]⟩,
     ⟨(blockIndex 22), (blockIndex 27), mark22, mark27, template63, [
       (EN.Certificate.SharedKeys.v02838, maskMove8)]⟩,
     ⟨(blockIndex 22), (blockIndex 28), mark22, mark28, template63, [
       (EN.Certificate.SharedKeys.v02977, maskMove8)]⟩,
     ⟨(blockIndex 22), (blockIndex 29), mark22, mark29, template63, [
       (EN.Certificate.SharedKeys.v02998, maskMove8)]⟩,
     ⟨(blockIndex 22), (blockIndex 30), mark22, mark30, template63, [
       (EN.Certificate.SharedKeys.v02858, maskMove9)]⟩,
     ⟨(blockIndex 22), (blockIndex 31), mark22, mark31, template63, [
       (EN.Certificate.SharedKeys.v02943, maskMove8)]⟩,
     ⟨(blockIndex 22), (blockIndex 32), mark22, mark32, template63, [
       (EN.Certificate.SharedKeys.v02956, maskMove9)]⟩,
     ⟨(blockIndex 22), (blockIndex 33), mark22, mark33, template63, [
       (EN.Certificate.SharedKeys.v03019, maskMove8)]⟩,
     ⟨(blockIndex 22), (blockIndex 40), mark22, mark40, template64, [
       (EN.Certificate.SharedKeys.v00602, maskMove2)]⟩,
     ⟨(blockIndex 22), (blockIndex 41), mark22, mark41, template65, [
       (EN.Certificate.SharedKeys.v01669, maskMove11)]⟩,
     ⟨(blockIndex 22), (blockIndex 42), mark22, mark42, template64, [
       (EN.Certificate.SharedKeys.v00655, maskMove2)]⟩,
     ⟨(blockIndex 22), (blockIndex 43), mark22, mark43, template65, [
       (EN.Certificate.SharedKeys.v01590, maskMove11)]⟩,
     ⟨(blockIndex 22), (blockIndex 44), mark22, mark44, template65, [
       (EN.Certificate.SharedKeys.v01648, maskMove11)]⟩,
     ⟨(blockIndex 22), (blockIndex 45), mark22, mark45, template66, [
       (EN.Certificate.SharedKeys.v03047, maskMove13)]⟩,
     ⟨(blockIndex 22), (blockIndex 46), mark22, mark46, template66, [
       (EN.Certificate.SharedKeys.v02916, maskMove12)]⟩,
     ⟨(blockIndex 22), (blockIndex 47), mark22, mark47, template66, [
       (EN.Certificate.SharedKeys.v03084, maskMove13)]⟩,
     ⟨(blockIndex 22), (blockIndex 48), mark22, mark48, template66, [
       (EN.Certificate.SharedKeys.v02895, maskMove13)]⟩,
     ⟨(blockIndex 22), (blockIndex 49), mark22, mark49, template66, [
       (EN.Certificate.SharedKeys.v03068, maskMove13)]⟩] (by checked_rfl)

end Representatives1760

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives1792


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 50), mark22, mark50, template66, [
      (EN.Certificate.SharedKeys.v03013, maskMove12)]⟩,
     ⟨(blockIndex 22), (blockIndex 51), mark22, mark51, template66, [
       (EN.Certificate.SharedKeys.v02992, maskMove13)]⟩,
     ⟨(blockIndex 22), (blockIndex 52), mark22, mark52, template67, [
       (EN.Certificate.SharedKeys.v01804, maskMove18)]⟩,
     ⟨(blockIndex 22), (blockIndex 53), mark22, mark53, template67, [
       (EN.Certificate.SharedKeys.v01829, maskMove16)]⟩,
     ⟨(blockIndex 22), (blockIndex 54), mark22, mark54, template67, [
       (EN.Certificate.SharedKeys.v01771, maskMove22)]⟩,
     ⟨(blockIndex 22), (blockIndex 55), mark22, mark55, template67, [
       (EN.Certificate.SharedKeys.v01787, maskMove22)]⟩,
     ⟨(blockIndex 22), (blockIndex 56), mark22, mark56, template67, [
       (EN.Certificate.SharedKeys.v01803, maskMove23)]⟩,
     ⟨(blockIndex 22), (blockIndex 57), mark22, mark57, template67, [
       (EN.Certificate.SharedKeys.v01815, maskMove24)]⟩,
     ⟨(blockIndex 22), (blockIndex 58), mark22, mark58, template67, [
       (EN.Certificate.SharedKeys.v01827, maskMove25)]⟩,
     ⟨(blockIndex 22), (blockIndex 59), mark22, mark59, template68, [
       (EN.Certificate.SharedKeys.v03390, maskMove26)]⟩,
     ⟨(blockIndex 22), (blockIndex 60), mark22, mark60, template68, [
       (EN.Certificate.SharedKeys.v03435, maskMove27)]⟩,
     ⟨(blockIndex 22), (blockIndex 61), mark22, mark61, template68, [
       (EN.Certificate.SharedKeys.v03505, maskMove28)]⟩,
     ⟨(blockIndex 22), (blockIndex 62), mark22, mark62, template68, [
       (EN.Certificate.SharedKeys.v03320, maskMove28)]⟩,
     ⟨(blockIndex 22), (blockIndex 63), mark22, mark63, template68, [
       (EN.Certificate.SharedKeys.v03477, maskMove28)]⟩,
     ⟨(blockIndex 22), (blockIndex 64), mark22, mark64, template68, [
       (EN.Certificate.SharedKeys.v03389, maskMove28)]⟩,
     ⟨(blockIndex 22), (blockIndex 65), mark22, mark65, template68, [
       (EN.Certificate.SharedKeys.v03489, maskMove29)]⟩,
     ⟨(blockIndex 22), (blockIndex 66), mark22, mark66, template68, [
       (EN.Certificate.SharedKeys.v03434, maskMove29)]⟩,
     ⟨(blockIndex 22), (blockIndex 67), mark22, mark67, template69, [
       (EN.Certificate.SharedKeys.v00626, maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 68), mark22, mark68, template70, [
       (EN.Certificate.SharedKeys.v02119, maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 69), mark22, mark69, template69, [
       (EN.Certificate.SharedKeys.v00668, maskMove1)]⟩,
     ⟨(blockIndex 22), (blockIndex 70), mark22, mark70, template70, [
       (EN.Certificate.SharedKeys.v02140, maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 71), mark22, mark71, template69, [
       (EN.Certificate.SharedKeys.v00564, maskMove2)]⟩,
     ⟨(blockIndex 22), (blockIndex 72), mark22, mark72, template70, [
       (EN.Certificate.SharedKeys.v02098, maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 73), mark22, mark73, template69, [
       (EN.Certificate.SharedKeys.v00599, maskMove2)]⟩,
     ⟨(blockIndex 22), (blockIndex 74), mark22, mark74, template70, [
       (EN.Certificate.SharedKeys.v02040, maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 75), mark22, mark75, template69, [
       (EN.Certificate.SharedKeys.v00648, maskMove3)]⟩,
     ⟨(blockIndex 22), (blockIndex 76), mark22, mark76, template70, [
       (EN.Certificate.SharedKeys.v02057, maskMove31)]⟩,
     ⟨(blockIndex 22), (blockIndex 77), mark22, mark77, template70, [
       (EN.Certificate.SharedKeys.v02077, maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 78), mark22, mark78, template71, [
       (EN.Certificate.SharedKeys.v03160, maskMove34)]⟩,
     ⟨(blockIndex 22), (blockIndex 79), mark22, mark79, template71, [
       (EN.Certificate.SharedKeys.v03173, maskMove34)]⟩,
     ⟨(blockIndex 22), (blockIndex 80), mark22, mark80, template71, [
       (EN.Certificate.SharedKeys.v03189, maskMove34)]⟩,
     ⟨(blockIndex 22), (blockIndex 81), mark22, mark81, template71, [
       (EN.Certificate.SharedKeys.v03210, maskMove34)]⟩] (by checked_rfl)

end Representatives1792

namespace Representatives1824


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 82), mark22, mark82, template71, [
      (EN.Certificate.SharedKeys.v03102, maskMove34)]⟩,
     ⟨(blockIndex 22), (blockIndex 83), mark22, mark83, template71, [
       (EN.Certificate.SharedKeys.v03119, maskMove35)]⟩,
     ⟨(blockIndex 22), (blockIndex 84), mark22, mark84, template71, [
       (EN.Certificate.SharedKeys.v03139, maskMove34)]⟩,
     ⟨(blockIndex 22), (blockIndex 85), mark22, mark85, template72, [
       (EN.Certificate.SharedKeys.v02836, maskMove36)]⟩,
     ⟨(blockIndex 22), (blockIndex 86), mark22, mark86, template72, [
       (EN.Certificate.SharedKeys.v02920, maskMove36)]⟩,
     ⟨(blockIndex 22), (blockIndex 87), mark22, mark87, template72, [
       (EN.Certificate.SharedKeys.v02816, maskMove37)]⟩,
     ⟨(blockIndex 22), (blockIndex 88), mark22, mark88, template72, [
       (EN.Certificate.SharedKeys.v02802, maskMove36)]⟩,
     ⟨(blockIndex 22), (blockIndex 89), mark22, mark89, template72, [
       (EN.Certificate.SharedKeys.v02857, maskMove36)]⟩,
     ⟨(blockIndex 22), (blockIndex 90), mark22, mark90, template72, [
       (EN.Certificate.SharedKeys.v02878, maskMove36)]⟩,
     ⟨(blockIndex 22), (blockIndex 91), mark22, mark91, template72, [
       (EN.Certificate.SharedKeys.v02899, maskMove36)]⟩,
     ⟨(blockIndex 22), (blockIndex 92), mark22, mark92, template73, [
       (EN.Certificate.SharedKeys.v03546, maskMove40)]⟩,
     ⟨(blockIndex 22), (blockIndex 93), mark22, mark93, template73, [
       (EN.Certificate.SharedKeys.v03600, maskMove40)]⟩,
     ⟨(blockIndex 22), (blockIndex 94), mark22, mark94, template73, [
       (EN.Certificate.SharedKeys.v03600, maskMove41)]⟩,
     ⟨(blockIndex 22), (blockIndex 95), mark22, mark95, template73, [
       (EN.Certificate.SharedKeys.v03558, maskMove44)]⟩,
     ⟨(blockIndex 22), (blockIndex 96), mark22, mark96, template73, [
       (EN.Certificate.SharedKeys.v03533, maskMove40)]⟩,
     ⟨(blockIndex 22), (blockIndex 97), mark22, mark97, template73, [
       (EN.Certificate.SharedKeys.v03558, maskMove45)]⟩,
     ⟨(blockIndex 22), (blockIndex 98), mark22, mark98, template73, [
       (EN.Certificate.SharedKeys.v03579, maskMove40)]⟩,
     ⟨(blockIndex 22), (blockIndex 99), mark22, mark99, template73, [
       (EN.Certificate.SharedKeys.v03579, maskMove41)]⟩,
     ⟨(blockIndex 22), (blockIndex 100), mark22, mark100, template74, [
       (EN.Certificate.SharedKeys.v03045, maskMove47)]⟩,
     ⟨(blockIndex 22), (blockIndex 101), mark22, mark101, template74, [
       (EN.Certificate.SharedKeys.v02966, maskMove46)]⟩,
     ⟨(blockIndex 22), (blockIndex 102), mark22, mark102, template74, [
       (EN.Certificate.SharedKeys.v02872, maskMove47)]⟩,
     ⟨(blockIndex 22), (blockIndex 103), mark22, mark103, template74, [
       (EN.Certificate.SharedKeys.v03027, maskMove46)]⟩,
     ⟨(blockIndex 22), (blockIndex 104), mark22, mark104, template74, [
       (EN.Certificate.SharedKeys.v02869, maskMove46)]⟩,
     ⟨(blockIndex 22), (blockIndex 105), mark22, mark105, template74, [
       (EN.Certificate.SharedKeys.v02969, maskMove47)]⟩,
     ⟨(blockIndex 22), (blockIndex 106), mark22, mark106, template74, [
       (EN.Certificate.SharedKeys.v03042, maskMove46)]⟩,
     ⟨(blockIndex 22), (blockIndex 107), mark22, mark107, template75, [
       (EN.Certificate.SharedKeys.v03624, maskMove54)]⟩,
     ⟨(blockIndex 22), (blockIndex 108), mark22, mark108, template75, [
       (EN.Certificate.SharedKeys.v03594, maskMove48)]⟩,
     ⟨(blockIndex 22), (blockIndex 109), mark22, mark109, template75, [
       (EN.Certificate.SharedKeys.v03637, maskMove50)]⟩,
     ⟨(blockIndex 22), (blockIndex 110), mark22, mark110, template75, [
       (EN.Certificate.SharedKeys.v03572, maskMove54)]⟩,
     ⟨(blockIndex 22), (blockIndex 111), mark22, mark111, template75, [
       (EN.Certificate.SharedKeys.v03610, maskMove50)]⟩,
     ⟨(blockIndex 22), (blockIndex 112), mark22, mark112, template75, [
       (EN.Certificate.SharedKeys.v03569, maskMove50)]⟩,
     ⟨(blockIndex 22), (blockIndex 113), mark22, mark113, template75, [
       (EN.Certificate.SharedKeys.v03589, maskMove55)]⟩] (by checked_rfl)

end Representatives1824

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives1856


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 114), mark22, mark114, template75, [
      (EN.Certificate.SharedKeys.v03621, maskMove51)]⟩,
     ⟨(blockIndex 22), (blockIndex 115), mark22, mark115, template76, [
       (EN.Certificate.SharedKeys.v03388, maskMove56)]⟩,
     ⟨(blockIndex 22), (blockIndex 116), mark22, mark116, template76, [
       (EN.Certificate.SharedKeys.v03438, maskMove56)]⟩,
     ⟨(blockIndex 22), (blockIndex 117), mark22, mark117, template76, [
       (EN.Certificate.SharedKeys.v03302, maskMove56)]⟩,
     ⟨(blockIndex 22), (blockIndex 118), mark22, mark118, template76, [
       (EN.Certificate.SharedKeys.v03351, maskMove56)]⟩,
     ⟨(blockIndex 22), (blockIndex 119), mark22, mark119, template76, [
       (EN.Certificate.SharedKeys.v03368, maskMove56)]⟩,
     ⟨(blockIndex 22), (blockIndex 120), mark22, mark120, template76, [
       (EN.Certificate.SharedKeys.v03404, maskMove58)]⟩,
     ⟨(blockIndex 22), (blockIndex 121), mark22, mark121, template76, [
       (EN.Certificate.SharedKeys.v03417, maskMove59)]⟩,
     ⟨(blockIndex 22), (blockIndex 122), mark22, mark122, template76, [
       (EN.Certificate.SharedKeys.v03459, maskMove56)]⟩,
     ⟨(blockIndex 22), (blockIndex 123), mark22, mark123, template77, [
       (EN.Certificate.SharedKeys.v03727, maskMove66)]⟩,
     ⟨(blockIndex 22), (blockIndex 124), mark22, mark124, template77, [
       (EN.Certificate.SharedKeys.v03755, maskMove62)]⟩,
     ⟨(blockIndex 22), (blockIndex 125), mark22, mark125, template77, [
       (EN.Certificate.SharedKeys.v03755, maskMove63)]⟩,
     ⟨(blockIndex 22), (blockIndex 126), mark22, mark126, template77, [
       (EN.Certificate.SharedKeys.v03681, maskMove66)]⟩,
     ⟨(blockIndex 22), (blockIndex 127), mark22, mark127, template77, [
       (EN.Certificate.SharedKeys.v03714, maskMove66)]⟩,
     ⟨(blockIndex 22), (blockIndex 128), mark22, mark128, template77, [
       (EN.Certificate.SharedKeys.v03681, maskMove67)]⟩,
     ⟨(blockIndex 22), (blockIndex 129), mark22, mark129, template77, [
       (EN.Certificate.SharedKeys.v03741, maskMove68)]⟩,
     ⟨(blockIndex 22), (blockIndex 130), mark22, mark130, template77, [
       (EN.Certificate.SharedKeys.v03693, maskMove71)]⟩,
     ⟨(blockIndex 22), (blockIndex 131), mark22, mark131, template77, [
       (EN.Certificate.SharedKeys.v03741, maskMove69)]⟩,
     ⟨(blockIndex 22), (blockIndex 132), mark22, mark132, template78, [
       (EN.Certificate.SharedKeys.v00624, maskMove2)]⟩,
     ⟨(blockIndex 22), (blockIndex 133), mark22, mark133, template78, [
       (EN.Certificate.SharedKeys.v00667, maskMove1)]⟩,
     ⟨(blockIndex 22), (blockIndex 134), mark22, mark134, template78, [
       (EN.Certificate.SharedKeys.v00561, maskMove2)]⟩,
     ⟨(blockIndex 22), (blockIndex 135), mark22, mark135, template78, [
       (EN.Certificate.SharedKeys.v00596, maskMove2)]⟩,
     ⟨(blockIndex 22), (blockIndex 136), mark22, mark136, template78, [
       (EN.Certificate.SharedKeys.v00645, maskMove3)]⟩,
     ⟨(blockIndex 23), (blockIndex 23), mark23, mark23, template79, [
       (EN.Certificate.SharedKeys.v04152, maskMove78), (EN.Certificate.SharedKeys.v07357,
       maskMove347)]⟩,
     ⟨(blockIndex 23), (blockIndex 24), mark23, mark24, template79, [
       (EN.Certificate.SharedKeys.v04164, maskMove79), (EN.Certificate.SharedKeys.v07337,
       maskMove348)]⟩,
     ⟨(blockIndex 23), (blockIndex 25), mark23, mark25, template80, [
       (EN.Certificate.SharedKeys.v01595, maskMove7)]⟩,
     ⟨(blockIndex 23), (blockIndex 26), mark23, mark26, template79, [
       (EN.Certificate.SharedKeys.v04170, maskMove78), (EN.Certificate.SharedKeys.v07368,
       maskMove347)]⟩,
     ⟨(blockIndex 23), (blockIndex 27), mark23, mark27, template81, [
       (EN.Certificate.SharedKeys.v05703, maskMove80), (EN.Certificate.SharedKeys.v10120,
       maskMove350)]⟩,
     ⟨(blockIndex 23), (blockIndex 28), mark23, mark28, template81, [
       (EN.Certificate.SharedKeys.v05764, maskMove80), (EN.Certificate.SharedKeys.v10167,
       maskMove350)]⟩,
     ⟨(blockIndex 23), (blockIndex 29), mark23, mark29, template81, [
       (EN.Certificate.SharedKeys.v05771, maskMove80), (EN.Certificate.SharedKeys.v10153,
       maskMove350)]⟩,
     ⟨(blockIndex 23), (blockIndex 30), mark23, mark30, template81, [
       (EN.Certificate.SharedKeys.v05709, maskMove81), (EN.Certificate.SharedKeys.v10080,
       maskMove349)]⟩,
     ⟨(blockIndex 23), (blockIndex 31), mark23, mark31, template81, [
       (EN.Certificate.SharedKeys.v05745, maskMove80), (EN.Certificate.SharedKeys.v10141,
       maskMove350)]⟩] (by checked_rfl)

end Representatives1856

namespace Representatives1888


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 32), mark23, mark32, template81, [
      (EN.Certificate.SharedKeys.v05750, maskMove81), (EN.Certificate.SharedKeys.v10073,
      maskMove350)]⟩,
     ⟨(blockIndex 23), (blockIndex 33), mark23, mark33, template81, [
       (EN.Certificate.SharedKeys.v05778, maskMove80), (EN.Certificate.SharedKeys.v10174,
       maskMove350)]⟩,
     ⟨(blockIndex 23), (blockIndex 40), mark23, mark40, template82, [
       (EN.Certificate.SharedKeys.v01532, maskMove7)]⟩,
     ⟨(blockIndex 23), (blockIndex 41), mark23, mark41, template83, [
       (EN.Certificate.SharedKeys.v04275, maskMove88), (EN.Certificate.SharedKeys.v07679,
       maskMove358)]⟩,
     ⟨(blockIndex 23), (blockIndex 43), mark23, mark43, template83, [
       (EN.Certificate.SharedKeys.v04294, maskMove88), (EN.Certificate.SharedKeys.v07692,
       maskMove358)]⟩,
     ⟨(blockIndex 23), (blockIndex 44), mark23, mark44, template83, [
       (EN.Certificate.SharedKeys.v04304, maskMove88), (EN.Certificate.SharedKeys.v07666,
       maskMove359)]⟩,
     ⟨(blockIndex 23), (blockIndex 45), mark23, mark45, template84, [
       (EN.Certificate.SharedKeys.v06470, maskMove90), (EN.Certificate.SharedKeys.v10491,
       maskMove360)]⟩,
     ⟨(blockIndex 23), (blockIndex 46), mark23, mark46, template84, [
       (EN.Certificate.SharedKeys.v06526, maskMove90), (EN.Certificate.SharedKeys.v10596,
       maskMove360)]⟩,
     ⟨(blockIndex 23), (blockIndex 47), mark23, mark47, template84, [
       (EN.Certificate.SharedKeys.v06547, maskMove90), (EN.Certificate.SharedKeys.v10610,
       maskMove360)]⟩,
     ⟨(blockIndex 23), (blockIndex 48), mark23, mark48, template84, [
       (EN.Certificate.SharedKeys.v06421, maskMove90), (EN.Certificate.SharedKeys.v10435,
       maskMove360)]⟩,
     ⟨(blockIndex 23), (blockIndex 49), mark23, mark49, template84, [
       (EN.Certificate.SharedKeys.v06512, maskMove90), (EN.Certificate.SharedKeys.v10582,
       maskMove360)]⟩,
     ⟨(blockIndex 23), (blockIndex 50), mark23, mark50, template84, [
       (EN.Certificate.SharedKeys.v06540, maskMove90), (EN.Certificate.SharedKeys.v10603,
       maskMove360)]⟩,
     ⟨(blockIndex 23), (blockIndex 51), mark23, mark51, template84, [
       (EN.Certificate.SharedKeys.v06533, maskMove90), (EN.Certificate.SharedKeys.v10589,
       maskMove360)]⟩,
     ⟨(blockIndex 23), (blockIndex 52), mark23, mark52, template85, [
       (EN.Certificate.SharedKeys.v04403, maskMove104), (EN.Certificate.SharedKeys.v07989,
       maskMove374)]⟩,
     ⟨(blockIndex 23), (blockIndex 53), mark23, mark53, template85, [
       (EN.Certificate.SharedKeys.v04421, maskMove104), (EN.Certificate.SharedKeys.v08009,
       maskMove374)]⟩,
     ⟨(blockIndex 23), (blockIndex 54), mark23, mark54, template85, [
       (EN.Certificate.SharedKeys.v04379, maskMove106), (EN.Certificate.SharedKeys.v07886,
       maskMove374)]⟩,
     ⟨(blockIndex 23), (blockIndex 55), mark23, mark55, template85, [
       (EN.Certificate.SharedKeys.v04396, maskMove106), (EN.Certificate.SharedKeys.v07982,
       maskMove374)]⟩,
     ⟨(blockIndex 23), (blockIndex 56), mark23, mark56, template85, [
       (EN.Certificate.SharedKeys.v04402, maskMove107), (EN.Certificate.SharedKeys.v07924,
       maskMove374)]⟩,
     ⟨(blockIndex 23), (blockIndex 57), mark23, mark57, template85, [
       (EN.Certificate.SharedKeys.v04414, maskMove106), (EN.Certificate.SharedKeys.v08002,
       maskMove374)]⟩,
     ⟨(blockIndex 23), (blockIndex 58), mark23, mark58, template85, [
       (EN.Certificate.SharedKeys.v04420, maskMove106), (EN.Certificate.SharedKeys.v07995,
       maskMove374)]⟩,
     ⟨(blockIndex 23), (blockIndex 59), mark23, mark59, template86, [
       (EN.Certificate.SharedKeys.v06872, maskMove110), (EN.Certificate.SharedKeys.v10802,
       maskMove378)]⟩,
     ⟨(blockIndex 23), (blockIndex 60), mark23, mark60, template86, [
       (EN.Certificate.SharedKeys.v06926, maskMove110), (EN.Certificate.SharedKeys.v10861,
       maskMove378)]⟩,
     ⟨(blockIndex 23), (blockIndex 61), mark23, mark61, template86, [
       (EN.Certificate.SharedKeys.v06938, maskMove111), (EN.Certificate.SharedKeys.v10847,
       maskMove378)]⟩,
     ⟨(blockIndex 23), (blockIndex 62), mark23, mark62, template86, [
       (EN.Certificate.SharedKeys.v06827, maskMove111), (EN.Certificate.SharedKeys.v10755,
       maskMove377)]⟩,
     ⟨(blockIndex 23), (blockIndex 63), mark23, mark63, template86, [
       (EN.Certificate.SharedKeys.v06913, maskMove111), (EN.Certificate.SharedKeys.v10828,
       maskMove378)]⟩,
     ⟨(blockIndex 23), (blockIndex 64), mark23, mark64, template86, [
       (EN.Certificate.SharedKeys.v06871, maskMove111), (EN.Certificate.SharedKeys.v10748,
       maskMove378)]⟩,
     ⟨(blockIndex 23), (blockIndex 65), mark23, mark65, template86, [
       (EN.Certificate.SharedKeys.v06932, maskMove111), (EN.Certificate.SharedKeys.v10868,
       maskMove378)]⟩,
     ⟨(blockIndex 23), (blockIndex 66), mark23, mark66, template86, [
       (EN.Certificate.SharedKeys.v06925, maskMove111), (EN.Certificate.SharedKeys.v10840,
       maskMove378)]⟩,
     ⟨(blockIndex 23), (blockIndex 67), mark23, mark67, template87, [
       (EN.Certificate.SharedKeys.v01547, maskMove6)]⟩,
     ⟨(blockIndex 23), (blockIndex 68), mark23, mark68, template88, [
       (EN.Certificate.SharedKeys.v05230, maskMove139), (EN.Certificate.SharedKeys.v09870,
       maskMove405)]⟩,
     ⟨(blockIndex 23), (blockIndex 69), mark23, mark69, template87, [
       (EN.Certificate.SharedKeys.v01607, maskMove7)]⟩,
     ⟨(blockIndex 23), (blockIndex 70), mark23, mark70, template88, [
       (EN.Certificate.SharedKeys.v05258, maskMove139), (EN.Certificate.SharedKeys.v09884,
       maskMove405)]⟩] (by checked_rfl)

end Representatives1888

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives1920


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 71), mark23, mark71, template87, [
      (EN.Certificate.SharedKeys.v01470, maskMove7)]⟩,
     ⟨(blockIndex 23), (blockIndex 72), mark23, mark72, template88, [
       (EN.Certificate.SharedKeys.v05223, maskMove139), (EN.Certificate.SharedKeys.v09807,
       maskMove405)]⟩,
     ⟨(blockIndex 23), (blockIndex 73), mark23, mark73, template87, [
       (EN.Certificate.SharedKeys.v01528, maskMove7)]⟩,
     ⟨(blockIndex 23), (blockIndex 74), mark23, mark74, template88, [
       (EN.Certificate.SharedKeys.v05216, maskMove139), (EN.Certificate.SharedKeys.v09856,
       maskMove405)]⟩,
     ⟨(blockIndex 23), (blockIndex 75), mark23, mark75, template87, [
       (EN.Certificate.SharedKeys.v01586, maskMove7)]⟩,
     ⟨(blockIndex 23), (blockIndex 76), mark23, mark76, template88, [
       (EN.Certificate.SharedKeys.v05244, maskMove139), (EN.Certificate.SharedKeys.v09877,
       maskMove405)]⟩,
     ⟨(blockIndex 23), (blockIndex 77), mark23, mark77, template88, [
       (EN.Certificate.SharedKeys.v05251, maskMove139), (EN.Certificate.SharedKeys.v09891,
       maskMove405)]⟩,
     ⟨(blockIndex 23), (blockIndex 78), mark23, mark78, template89, [
       (EN.Certificate.SharedKeys.v08348, maskMove142), (EN.Certificate.SharedKeys.v11124,
       maskMove409)]⟩,
     ⟨(blockIndex 23), (blockIndex 79), mark23, mark79, template89, [
       (EN.Certificate.SharedKeys.v08382, maskMove142), (EN.Certificate.SharedKeys.v11165,
       maskMove409)]⟩,
     ⟨(blockIndex 23), (blockIndex 80), mark23, mark80, template89, [
       (EN.Certificate.SharedKeys.v08389, maskMove142), (EN.Certificate.SharedKeys.v11144,
       maskMove409)]⟩,
     ⟨(blockIndex 23), (blockIndex 81), mark23, mark81, template89, [
       (EN.Certificate.SharedKeys.v08354, maskMove142), (EN.Certificate.SharedKeys.v11084,
       maskMove409)]⟩,
     ⟨(blockIndex 23), (blockIndex 82), mark23, mark82, template89, [
       (EN.Certificate.SharedKeys.v08341, maskMove142), (EN.Certificate.SharedKeys.v11117,
       maskMove409)]⟩,
     ⟨(blockIndex 23), (blockIndex 83), mark23, mark83, template89, [
       (EN.Certificate.SharedKeys.v08368, maskMove142), (EN.Certificate.SharedKeys.v11158,
       maskMove409)]⟩,
     ⟨(blockIndex 23), (blockIndex 84), mark23, mark84, template89, [
       (EN.Certificate.SharedKeys.v08375, maskMove142), (EN.Certificate.SharedKeys.v11137,
       maskMove409)]⟩,
     ⟨(blockIndex 23), (blockIndex 85), mark23, mark85, template90, [
       (EN.Certificate.SharedKeys.v05701, maskMove147), (EN.Certificate.SharedKeys.v10119,
       maskMove416)]⟩,
     ⟨(blockIndex 23), (blockIndex 86), mark23, mark86, template90, [
       (EN.Certificate.SharedKeys.v05736, maskMove147), (EN.Certificate.SharedKeys.v10132,
       maskMove417)]⟩,
     ⟨(blockIndex 23), (blockIndex 87), mark23, mark87, template90, [
       (EN.Certificate.SharedKeys.v05695, maskMove148), (EN.Certificate.SharedKeys.v10064,
       maskMove417)]⟩,
     ⟨(blockIndex 23), (blockIndex 88), mark23, mark88, template90, [
       (EN.Certificate.SharedKeys.v05689, maskMove147), (EN.Certificate.SharedKeys.v10113,
       maskMove417)]⟩,
     ⟨(blockIndex 23), (blockIndex 89), mark23, mark89, template90, [
       (EN.Certificate.SharedKeys.v05708, maskMove147), (EN.Certificate.SharedKeys.v10065,
       maskMove416)]⟩,
     ⟨(blockIndex 23), (blockIndex 90), mark23, mark90, template90, [
       (EN.Certificate.SharedKeys.v05722, maskMove147), (EN.Certificate.SharedKeys.v10125,
       maskMove417)]⟩,
     ⟨(blockIndex 23), (blockIndex 91), mark23, mark91, template90, [
       (EN.Certificate.SharedKeys.v05729, maskMove147), (EN.Certificate.SharedKeys.v10126,
       maskMove416)]⟩,
     ⟨(blockIndex 23), (blockIndex 92), mark23, mark92, template91, [
       (EN.Certificate.SharedKeys.v08487, maskMove153), (EN.Certificate.SharedKeys.v11349,
       maskMove429)]⟩,
     ⟨(blockIndex 23), (blockIndex 93), mark23, mark93, template91, [
       (EN.Certificate.SharedKeys.v08511, maskMove153), (EN.Certificate.SharedKeys.v11390,
       maskMove429)]⟩,
     ⟨(blockIndex 23), (blockIndex 94), mark23, mark94, template91, [
       (EN.Certificate.SharedKeys.v08511, maskMove154), (EN.Certificate.SharedKeys.v11369,
       maskMove429)]⟩,
     ⟨(blockIndex 23), (blockIndex 95), mark23, mark95, template91, [
       (EN.Certificate.SharedKeys.v08491, maskMove157), (EN.Certificate.SharedKeys.v11309,
       maskMove429)]⟩,
     ⟨(blockIndex 23), (blockIndex 96), mark23, mark96, template91, [
       (EN.Certificate.SharedKeys.v08481, maskMove153), (EN.Certificate.SharedKeys.v11342,
       maskMove429)]⟩,
     ⟨(blockIndex 23), (blockIndex 97), mark23, mark97, template91, [
       (EN.Certificate.SharedKeys.v08491, maskMove158), (EN.Certificate.SharedKeys.v11270,
       maskMove429)]⟩,
     ⟨(blockIndex 23), (blockIndex 98), mark23, mark98, template91, [
       (EN.Certificate.SharedKeys.v08504, maskMove153), (EN.Certificate.SharedKeys.v11383,
       maskMove429)]⟩,
     ⟨(blockIndex 23), (blockIndex 99), mark23, mark99, template91, [
       (EN.Certificate.SharedKeys.v08504, maskMove154), (EN.Certificate.SharedKeys.v11362,
       maskMove429)]⟩,
     ⟨(blockIndex 23), (blockIndex 100), mark23, mark100, template92, [
       (EN.Certificate.SharedKeys.v06468, maskMove186), (EN.Certificate.SharedKeys.v10489,
       maskMove470)]⟩,
     ⟨(blockIndex 23), (blockIndex 101), mark23, mark101, template92, [
       (EN.Certificate.SharedKeys.v06496, maskMove186), (EN.Certificate.SharedKeys.v10510,
       maskMove470)]⟩,
     ⟨(blockIndex 23), (blockIndex 102), mark23, mark102, template92, [
       (EN.Certificate.SharedKeys.v06412, maskMove186), (EN.Certificate.SharedKeys.v10419,
       maskMove470)]⟩] (by checked_rfl)

end Representatives1920

namespace Representatives1952


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 103), mark23, mark103, template92, [
      (EN.Certificate.SharedKeys.v06461, maskMove186), (EN.Certificate.SharedKeys.v10475,
      maskMove470)]⟩,
     ⟨(blockIndex 23), (blockIndex 104), mark23, mark104, template92, [
       (EN.Certificate.SharedKeys.v06482, maskMove186), (EN.Certificate.SharedKeys.v10503,
       maskMove470)]⟩,
     ⟨(blockIndex 23), (blockIndex 105), mark23, mark105, template92, [
       (EN.Certificate.SharedKeys.v06489, maskMove186), (EN.Certificate.SharedKeys.v10496,
       maskMove470)]⟩,
     ⟨(blockIndex 23), (blockIndex 106), mark23, mark106, template92, [
       (EN.Certificate.SharedKeys.v06503, maskMove186), (EN.Certificate.SharedKeys.v10517,
       maskMove470)]⟩,
     ⟨(blockIndex 23), (blockIndex 107), mark23, mark107, template93, [
       (EN.Certificate.SharedKeys.v09226, maskMove190), (EN.Certificate.SharedKeys.v11534,
       maskMove475)]⟩,
     ⟨(blockIndex 23), (blockIndex 108), mark23, mark108, template93, [
       (EN.Certificate.SharedKeys.v09253, maskMove190), (EN.Certificate.SharedKeys.v11572,
       maskMove475)]⟩,
     ⟨(blockIndex 23), (blockIndex 109), mark23, mark109, template93, [
       (EN.Certificate.SharedKeys.v09267, maskMove190), (EN.Certificate.SharedKeys.v11553,
       maskMove475)]⟩,
     ⟨(blockIndex 23), (blockIndex 110), mark23, mark110, template93, [
       (EN.Certificate.SharedKeys.v09186, maskMove190), (EN.Certificate.SharedKeys.v11489,
       maskMove475)]⟩,
     ⟨(blockIndex 23), (blockIndex 111), mark23, mark111, template93, [
       (EN.Certificate.SharedKeys.v09219, maskMove190), (EN.Certificate.SharedKeys.v11527,
       maskMove475)]⟩,
     ⟨(blockIndex 23), (blockIndex 112), mark23, mark112, template93, [
       (EN.Certificate.SharedKeys.v09246, maskMove190), (EN.Certificate.SharedKeys.v11565,
       maskMove475)]⟩,
     ⟨(blockIndex 23), (blockIndex 113), mark23, mark113, template93, [
       (EN.Certificate.SharedKeys.v09239, maskMove190), (EN.Certificate.SharedKeys.v11507,
       maskMove476)]⟩,
     ⟨(blockIndex 23), (blockIndex 114), mark23, mark114, template93, [
       (EN.Certificate.SharedKeys.v09260, maskMove190), (EN.Certificate.SharedKeys.v11547,
       maskMove475)]⟩,
     ⟨(blockIndex 23), (blockIndex 115), mark23, mark115, template94, [
       (EN.Certificate.SharedKeys.v06870, maskMove201), (EN.Certificate.SharedKeys.v10801,
       maskMove485)]⟩,
     ⟨(blockIndex 23), (blockIndex 116), mark23, mark116, template94, [
       (EN.Certificate.SharedKeys.v06898, maskMove201), (EN.Certificate.SharedKeys.v10819,
       maskMove486)]⟩,
     ⟨(blockIndex 23), (blockIndex 117), mark23, mark117, template94, [
       (EN.Certificate.SharedKeys.v06819, maskMove201), (EN.Certificate.SharedKeys.v10739,
       maskMove486)]⟩,
     ⟨(blockIndex 23), (blockIndex 118), mark23, mark118, template94, [
       (EN.Certificate.SharedKeys.v06857, maskMove201), (EN.Certificate.SharedKeys.v10795,
       maskMove486)]⟩,
     ⟨(blockIndex 23), (blockIndex 119), mark23, mark119, template94, [
       (EN.Certificate.SharedKeys.v06864, maskMove201), (EN.Certificate.SharedKeys.v10740,
       maskMove485)]⟩,
     ⟨(blockIndex 23), (blockIndex 120), mark23, mark120, template94, [
       (EN.Certificate.SharedKeys.v06884, maskMove201), (EN.Certificate.SharedKeys.v10812,
       maskMove486)]⟩,
     ⟨(blockIndex 23), (blockIndex 121), mark23, mark121, template94, [
       (EN.Certificate.SharedKeys.v06891, maskMove201), (EN.Certificate.SharedKeys.v10807,
       maskMove486)]⟩,
     ⟨(blockIndex 23), (blockIndex 122), mark23, mark122, template94, [
       (EN.Certificate.SharedKeys.v06905, maskMove201), (EN.Certificate.SharedKeys.v10813,
       maskMove485)]⟩,
     ⟨(blockIndex 23), (blockIndex 123), mark23, mark123, template95, [
       (EN.Certificate.SharedKeys.v09410, maskMove207), (EN.Certificate.SharedKeys.v11689,
       maskMove491)]⟩,
     ⟨(blockIndex 23), (blockIndex 124), mark23, mark124, template95, [
       (EN.Certificate.SharedKeys.v09434, maskMove207), (EN.Certificate.SharedKeys.v11727,
       maskMove491)]⟩,
     ⟨(blockIndex 23), (blockIndex 125), mark23, mark125, template95, [
       (EN.Certificate.SharedKeys.v09434, maskMove208), (EN.Certificate.SharedKeys.v11708,
       maskMove491)]⟩,
     ⟨(blockIndex 23), (blockIndex 126), mark23, mark126, template95, [
       (EN.Certificate.SharedKeys.v09371, maskMove207), (EN.Certificate.SharedKeys.v11644,
       maskMove491)]⟩,
     ⟨(blockIndex 23), (blockIndex 127), mark23, mark127, template95, [
       (EN.Certificate.SharedKeys.v09404, maskMove207), (EN.Certificate.SharedKeys.v11682,
       maskMove491)]⟩,
     ⟨(blockIndex 23), (blockIndex 128), mark23, mark128, template95, [
       (EN.Certificate.SharedKeys.v09371, maskMove208), (EN.Certificate.SharedKeys.v11619,
       maskMove491)]⟩,
     ⟨(blockIndex 23), (blockIndex 129), mark23, mark129, template95, [
       (EN.Certificate.SharedKeys.v09427, maskMove207), (EN.Certificate.SharedKeys.v11720,
       maskMove491)]⟩,
     ⟨(blockIndex 23), (blockIndex 130), mark23, mark130, template95, [
       (EN.Certificate.SharedKeys.v09421, maskMove207), (EN.Certificate.SharedKeys.v11662,
       maskMove492)]⟩,
     ⟨(blockIndex 23), (blockIndex 131), mark23, mark131, template95, [
       (EN.Certificate.SharedKeys.v09427, maskMove208), (EN.Certificate.SharedKeys.v11702,
       maskMove491)]⟩,
     ⟨(blockIndex 23), (blockIndex 132), mark23, mark132, template96, [
       (EN.Certificate.SharedKeys.v01544, maskMove7)]⟩,
     ⟨(blockIndex 23), (blockIndex 133), mark23, mark133, template96, [
       (EN.Certificate.SharedKeys.v01602, maskMove7)]⟩,
     ⟨(blockIndex 23), (blockIndex 134), mark23, mark134, template96, [
       (EN.Certificate.SharedKeys.v01465, maskMove7)]⟩] (by checked_rfl)

end Representatives1952

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives1984


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 135), mark23, mark135, template96, [
      (EN.Certificate.SharedKeys.v01523, maskMove7)]⟩,
     ⟨(blockIndex 23), (blockIndex 136), mark23, mark136, template96, [
       (EN.Certificate.SharedKeys.v01581, maskMove7)]⟩,
     ⟨(blockIndex 24), (blockIndex 24), mark24, mark24, template79, [
       (EN.Certificate.SharedKeys.v04188, maskMove78), (EN.Certificate.SharedKeys.v07332,
       maskMove347)]⟩,
     ⟨(blockIndex 24), (blockIndex 25), mark24, mark25, template80, [
       (EN.Certificate.SharedKeys.v01653, maskMove7)]⟩,
     ⟨(blockIndex 24), (blockIndex 26), mark24, mark26, template79, [
       (EN.Certificate.SharedKeys.v04194, maskMove78), (EN.Certificate.SharedKeys.v07344,
       maskMove347)]⟩,
     ⟨(blockIndex 24), (blockIndex 27), mark24, mark27, template81, [
       (EN.Certificate.SharedKeys.v05717, maskMove80), (EN.Certificate.SharedKeys.v10120,
       maskMove349)]⟩,
     ⟨(blockIndex 24), (blockIndex 28), mark24, mark28, template81, [
       (EN.Certificate.SharedKeys.v05788, maskMove81), (EN.Certificate.SharedKeys.v10153,
       maskMove349)]⟩,
     ⟨(blockIndex 24), (blockIndex 29), mark24, mark29, template81, [
       (EN.Certificate.SharedKeys.v05795, maskMove80), (EN.Certificate.SharedKeys.v10167,
       maskMove349)]⟩,
     ⟨(blockIndex 24), (blockIndex 30), mark24, mark30, template81, [
       (EN.Certificate.SharedKeys.v05716, maskMove81), (EN.Certificate.SharedKeys.v10073,
       maskMove349)]⟩,
     ⟨(blockIndex 24), (blockIndex 31), mark24, mark31, template81, [
       (EN.Certificate.SharedKeys.v05757, maskMove80), (EN.Certificate.SharedKeys.v10147,
       maskMove349)]⟩,
     ⟨(blockIndex 24), (blockIndex 32), mark24, mark32, template81, [
       (EN.Certificate.SharedKeys.v05756, maskMove81), (EN.Certificate.SharedKeys.v10080,
       maskMove350)]⟩,
     ⟨(blockIndex 24), (blockIndex 33), mark24, mark33, template81, [
       (EN.Certificate.SharedKeys.v05794, maskMove81), (EN.Certificate.SharedKeys.v10160,
       maskMove349)]⟩,
     ⟨(blockIndex 24), (blockIndex 40), mark24, mark40, template82, [
       (EN.Certificate.SharedKeys.v01569, maskMove7)]⟩,
     ⟨(blockIndex 24), (blockIndex 41), mark24, mark41, template83, [
       (EN.Certificate.SharedKeys.v04288, maskMove88), (EN.Certificate.SharedKeys.v07655,
       maskMove358)]⟩,
     ⟨(blockIndex 24), (blockIndex 44), mark24, mark44, template83, [
       (EN.Certificate.SharedKeys.v04316, maskMove88), (EN.Certificate.SharedKeys.v07662,
       maskMove358)]⟩,
     ⟨(blockIndex 24), (blockIndex 45), mark24, mark45, template84, [
       (EN.Certificate.SharedKeys.v06477, maskMove90), (EN.Certificate.SharedKeys.v10484,
       maskMove360)]⟩,
     ⟨(blockIndex 24), (blockIndex 46), mark24, mark46, template84, [
       (EN.Certificate.SharedKeys.v06561, maskMove90), (EN.Certificate.SharedKeys.v10554,
       maskMove360)]⟩,
     ⟨(blockIndex 24), (blockIndex 47), mark24, mark47, template84, [
       (EN.Certificate.SharedKeys.v06582, maskMove90), (EN.Certificate.SharedKeys.v10568,
       maskMove360)]⟩,
     ⟨(blockIndex 24), (blockIndex 48), mark24, mark48, template84, [
       (EN.Certificate.SharedKeys.v06428, maskMove90), (EN.Certificate.SharedKeys.v10428,
       maskMove360)]⟩,
     ⟨(blockIndex 24), (blockIndex 49), mark24, mark49, template84, [
       (EN.Certificate.SharedKeys.v06519, maskMove90), (EN.Certificate.SharedKeys.v10540,
       maskMove360)]⟩,
     ⟨(blockIndex 24), (blockIndex 50), mark24, mark50, template84, [
       (EN.Certificate.SharedKeys.v06575, maskMove90), (EN.Certificate.SharedKeys.v10561,
       maskMove360)]⟩,
     ⟨(blockIndex 24), (blockIndex 51), mark24, mark51, template84, [
       (EN.Certificate.SharedKeys.v06568, maskMove90), (EN.Certificate.SharedKeys.v10547,
       maskMove360)]⟩,
     ⟨(blockIndex 24), (blockIndex 52), mark24, mark52, template85, [
       (EN.Certificate.SharedKeys.v04409, maskMove102), (EN.Certificate.SharedKeys.v07957,
       maskMove373)]⟩,
     ⟨(blockIndex 24), (blockIndex 53), mark24, mark53, template85, [
       (EN.Certificate.SharedKeys.v04433, maskMove102), (EN.Certificate.SharedKeys.v07970,
       maskMove373)]⟩,
     ⟨(blockIndex 24), (blockIndex 54), mark24, mark54, template85, [
       (EN.Certificate.SharedKeys.v04385, maskMove107), (EN.Certificate.SharedKeys.v07880,
       maskMove374)]⟩,
     ⟨(blockIndex 24), (blockIndex 55), mark24, mark55, template85, [
       (EN.Certificate.SharedKeys.v04408, maskMove106), (EN.Certificate.SharedKeys.v07956,
       maskMove374)]⟩,
     ⟨(blockIndex 24), (blockIndex 56), mark24, mark56, template85, [
       (EN.Certificate.SharedKeys.v04408, maskMove107), (EN.Certificate.SharedKeys.v07918,
       maskMove374)]⟩,
     ⟨(blockIndex 24), (blockIndex 57), mark24, mark57, template85, [
       (EN.Certificate.SharedKeys.v04432, maskMove106), (EN.Certificate.SharedKeys.v07969,
       maskMove374)]⟩,
     ⟨(blockIndex 24), (blockIndex 58), mark24, mark58, template85, [
       (EN.Certificate.SharedKeys.v04432, maskMove107), (EN.Certificate.SharedKeys.v07963,
       maskMove374)]⟩,
     ⟨(blockIndex 24), (blockIndex 59), mark24, mark59, template86, [
       (EN.Certificate.SharedKeys.v06879, maskMove110), (EN.Certificate.SharedKeys.v10802,
       maskMove377)]⟩,
     ⟨(blockIndex 24), (blockIndex 60), mark24, mark60, template86, [
       (EN.Certificate.SharedKeys.v06951, maskMove110), (EN.Certificate.SharedKeys.v10847,
       maskMove377)]⟩,
     ⟨(blockIndex 24), (blockIndex 61), mark24, mark61, template86, [
       (EN.Certificate.SharedKeys.v06963, maskMove111), (EN.Certificate.SharedKeys.v10861,
       maskMove377)]⟩] (by checked_rfl)

end Representatives1984

namespace Representatives2016


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 62), mark24, mark62, template86, [
      (EN.Certificate.SharedKeys.v06833, maskMove111), (EN.Certificate.SharedKeys.v10748,
      maskMove377)]⟩,
     ⟨(blockIndex 24), (blockIndex 63), mark24, mark63, template86, [
       (EN.Certificate.SharedKeys.v06919, maskMove111), (EN.Certificate.SharedKeys.v10834,
       maskMove377)]⟩,
     ⟨(blockIndex 24), (blockIndex 64), mark24, mark64, template86, [
       (EN.Certificate.SharedKeys.v06878, maskMove111), (EN.Certificate.SharedKeys.v10755,
       maskMove378)]⟩,
     ⟨(blockIndex 24), (blockIndex 65), mark24, mark65, template86, [
       (EN.Certificate.SharedKeys.v06957, maskMove111), (EN.Certificate.SharedKeys.v10854,
       maskMove377)]⟩,
     ⟨(blockIndex 24), (blockIndex 66), mark24, mark66, template86, [
       (EN.Certificate.SharedKeys.v06950, maskMove111), (EN.Certificate.SharedKeys.v10840,
       maskMove377)]⟩,
     ⟨(blockIndex 24), (blockIndex 67), mark24, mark67, template87, [
       (EN.Certificate.SharedKeys.v01565, maskMove6)]⟩,
     ⟨(blockIndex 24), (blockIndex 68), mark24, mark68, template88, [
       (EN.Certificate.SharedKeys.v05314, maskMove139), (EN.Certificate.SharedKeys.v09912,
       maskMove405)]⟩,
     ⟨(blockIndex 24), (blockIndex 69), mark24, mark69, template87, [
       (EN.Certificate.SharedKeys.v01644, maskMove6)]⟩,
     ⟨(blockIndex 24), (blockIndex 70), mark24, mark70, template88, [
       (EN.Certificate.SharedKeys.v05363, maskMove139), (EN.Certificate.SharedKeys.v09926,
       maskMove405)]⟩,
     ⟨(blockIndex 24), (blockIndex 71), mark24, mark71, template87, [
       (EN.Certificate.SharedKeys.v01489, maskMove6)]⟩,
     ⟨(blockIndex 24), (blockIndex 72), mark24, mark72, template88, [
       (EN.Certificate.SharedKeys.v05279, maskMove139), (EN.Certificate.SharedKeys.v09814,
       maskMove405)]⟩,
     ⟨(blockIndex 24), (blockIndex 73), mark24, mark73, template87, [
       (EN.Certificate.SharedKeys.v01565, maskMove7)]⟩,
     ⟨(blockIndex 24), (blockIndex 74), mark24, mark74, template88, [
       (EN.Certificate.SharedKeys.v05237, maskMove139), (EN.Certificate.SharedKeys.v09863,
       maskMove405)]⟩,
     ⟨(blockIndex 24), (blockIndex 75), mark24, mark75, template87, [
       (EN.Certificate.SharedKeys.v01644, maskMove7)]⟩,
     ⟨(blockIndex 24), (blockIndex 76), mark24, mark76, template88, [
       (EN.Certificate.SharedKeys.v05349, maskMove139), (EN.Certificate.SharedKeys.v09919,
       maskMove405)]⟩,
     ⟨(blockIndex 24), (blockIndex 77), mark24, mark77, template88, [
       (EN.Certificate.SharedKeys.v05356, maskMove139), (EN.Certificate.SharedKeys.v09933,
       maskMove405)]⟩,
     ⟨(blockIndex 24), (blockIndex 78), mark24, mark78, template89, [
       (EN.Certificate.SharedKeys.v08362, maskMove141), (EN.Certificate.SharedKeys.v11131,
       maskMove408)]⟩,
     ⟨(blockIndex 24), (blockIndex 79), mark24, mark79, template89, [
       (EN.Certificate.SharedKeys.v08429, maskMove141), (EN.Certificate.SharedKeys.v11192,
       maskMove408)]⟩,
     ⟨(blockIndex 24), (blockIndex 80), mark24, mark80, template89, [
       (EN.Certificate.SharedKeys.v08436, maskMove141), (EN.Certificate.SharedKeys.v11179,
       maskMove408)]⟩,
     ⟨(blockIndex 24), (blockIndex 81), mark24, mark81, template89, [
       (EN.Certificate.SharedKeys.v08402, maskMove142), (EN.Certificate.SharedKeys.v11091,
       maskMove409)]⟩,
     ⟨(blockIndex 24), (blockIndex 82), mark24, mark82, template89, [
       (EN.Certificate.SharedKeys.v08361, maskMove142), (EN.Certificate.SharedKeys.v11130,
       maskMove409)]⟩,
     ⟨(blockIndex 24), (blockIndex 83), mark24, mark83, template89, [
       (EN.Certificate.SharedKeys.v08428, maskMove142), (EN.Certificate.SharedKeys.v11191,
       maskMove409)]⟩,
     ⟨(blockIndex 24), (blockIndex 84), mark24, mark84, template89, [
       (EN.Certificate.SharedKeys.v08435, maskMove142), (EN.Certificate.SharedKeys.v11178,
       maskMove409)]⟩,
     ⟨(blockIndex 24), (blockIndex 85), mark24, mark85, template90, [
       (EN.Certificate.SharedKeys.v05755, maskMove147), (EN.Certificate.SharedKeys.v10146,
       maskMove417)]⟩,
     ⟨(blockIndex 24), (blockIndex 86), mark24, mark86, template90, [
       (EN.Certificate.SharedKeys.v05792, maskMove148), (EN.Certificate.SharedKeys.v10158,
       maskMove417)]⟩,
     ⟨(blockIndex 24), (blockIndex 87), mark24, mark87, template90, [
       (EN.Certificate.SharedKeys.v05714, maskMove148), (EN.Certificate.SharedKeys.v10071,
       maskMove417)]⟩,
     ⟨(blockIndex 24), (blockIndex 88), mark24, mark88, template90, [
       (EN.Certificate.SharedKeys.v05715, maskMove147), (EN.Certificate.SharedKeys.v10118,
       maskMove417)]⟩,
     ⟨(blockIndex 24), (blockIndex 89), mark24, mark89, template90, [
       (EN.Certificate.SharedKeys.v05754, maskMove148), (EN.Certificate.SharedKeys.v10079,
       maskMove416)]⟩,
     ⟨(blockIndex 24), (blockIndex 90), mark24, mark90, template90, [
       (EN.Certificate.SharedKeys.v05787, maskMove148), (EN.Certificate.SharedKeys.v10151,
       maskMove417)]⟩,
     ⟨(blockIndex 24), (blockIndex 91), mark24, mark91, template90, [
       (EN.Certificate.SharedKeys.v05793, maskMove147), (EN.Certificate.SharedKeys.v10165,
       maskMove417)]⟩,
     ⟨(blockIndex 24), (blockIndex 92), mark24, mark92, template91, [
       (EN.Certificate.SharedKeys.v08498, maskMove151), (EN.Certificate.SharedKeys.v11356,
       maskMove428)]⟩,
     ⟨(blockIndex 24), (blockIndex 93), mark24, mark93, template91, [
       (EN.Certificate.SharedKeys.v08521, maskMove155), (EN.Certificate.SharedKeys.v11417,
       maskMove428)]⟩] (by checked_rfl)

end Representatives2016

end EN.Certificate.ReplayFlagActions.Block338
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives2048


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 94), mark24, mark94, template91, [
      (EN.Certificate.SharedKeys.v08521, maskMove156), (EN.Certificate.SharedKeys.v11404,
      maskMove428)]⟩,
     ⟨(blockIndex 24), (blockIndex 95), mark24, mark95, template91, [
       (EN.Certificate.SharedKeys.v08496, maskMove157), (EN.Certificate.SharedKeys.v11316,
       maskMove429)]⟩,
     ⟨(blockIndex 24), (blockIndex 96), mark24, mark96, template91, [
       (EN.Certificate.SharedKeys.v08497, maskMove153), (EN.Certificate.SharedKeys.v11355,
       maskMove429)]⟩,
     ⟨(blockIndex 24), (blockIndex 97), mark24, mark97, template91, [
       (EN.Certificate.SharedKeys.v08496, maskMove158), (EN.Certificate.SharedKeys.v11277,
       maskMove429)]⟩,
     ⟨(blockIndex 24), (blockIndex 98), mark24, mark98, template91, [
       (EN.Certificate.SharedKeys.v08520, maskMove157), (EN.Certificate.SharedKeys.v11416,
       maskMove429)]⟩,
     ⟨(blockIndex 24), (blockIndex 99), mark24, mark99, template91, [
       (EN.Certificate.SharedKeys.v08520, maskMove158), (EN.Certificate.SharedKeys.v11403,
       maskMove429)]⟩,
     ⟨(blockIndex 24), (blockIndex 100), mark24, mark100, template92, [
       (EN.Certificate.SharedKeys.v06517, maskMove186), (EN.Certificate.SharedKeys.v10538,
       maskMove470)]⟩,
     ⟨(blockIndex 24), (blockIndex 101), mark24, mark101, template92, [
       (EN.Certificate.SharedKeys.v06573, maskMove186), (EN.Certificate.SharedKeys.v10559,
       maskMove470)]⟩,
     ⟨(blockIndex 24), (blockIndex 102), mark24, mark102, template92, [
       (EN.Certificate.SharedKeys.v06426, maskMove186), (EN.Certificate.SharedKeys.v10426,
       maskMove470)]⟩,
     ⟨(blockIndex 24), (blockIndex 103), mark24, mark103, template92, [
       (EN.Certificate.SharedKeys.v06475, maskMove186), (EN.Certificate.SharedKeys.v10482,
       maskMove470)]⟩,
     ⟨(blockIndex 24), (blockIndex 104), mark24, mark104, template92, [
       (EN.Certificate.SharedKeys.v06559, maskMove186), (EN.Certificate.SharedKeys.v10552,
       maskMove470)]⟩,
     ⟨(blockIndex 24), (blockIndex 105), mark24, mark105, template92, [
       (EN.Certificate.SharedKeys.v06566, maskMove186), (EN.Certificate.SharedKeys.v10545,
       maskMove470)]⟩,
     ⟨(blockIndex 24), (blockIndex 106), mark24, mark106, template92, [
       (EN.Certificate.SharedKeys.v06580, maskMove186), (EN.Certificate.SharedKeys.v10566,
       maskMove470)]⟩,
     ⟨(blockIndex 24), (blockIndex 107), mark24, mark107, template93, [
       (EN.Certificate.SharedKeys.v09233, maskMove189), (EN.Certificate.SharedKeys.v11541,
       maskMove473)]⟩,
     ⟨(blockIndex 24), (blockIndex 108), mark24, mark108, template93, [
       (EN.Certificate.SharedKeys.v09287, maskMove189), (EN.Certificate.SharedKeys.v11591,
       maskMove473)]⟩,
     ⟨(blockIndex 24), (blockIndex 109), mark24, mark109, template93, [
       (EN.Certificate.SharedKeys.v09294, maskMove189), (EN.Certificate.SharedKeys.v11559,
       maskMove474)]⟩,
     ⟨(blockIndex 24), (blockIndex 110), mark24, mark110, template93, [
       (EN.Certificate.SharedKeys.v09193, maskMove190), (EN.Certificate.SharedKeys.v11496,
       maskMove475)]⟩,
     ⟨(blockIndex 24), (blockIndex 111), mark24, mark111, template93, [
       (EN.Certificate.SharedKeys.v09232, maskMove190), (EN.Certificate.SharedKeys.v11540,
       maskMove475)]⟩,
     ⟨(blockIndex 24), (blockIndex 112), mark24, mark112, template93, [
       (EN.Certificate.SharedKeys.v09286, maskMove190), (EN.Certificate.SharedKeys.v11590,
       maskMove475)]⟩,
     ⟨(blockIndex 24), (blockIndex 113), mark24, mark113, template93, [
       (EN.Certificate.SharedKeys.v09280, maskMove190), (EN.Certificate.SharedKeys.v11514,
       maskMove476)]⟩,
     ⟨(blockIndex 24), (blockIndex 114), mark24, mark114, template93, [
       (EN.Certificate.SharedKeys.v09293, maskMove190), (EN.Certificate.SharedKeys.v11558,
       maskMove476)]⟩,
     ⟨(blockIndex 24), (blockIndex 115), mark24, mark115, template94, [
       (EN.Certificate.SharedKeys.v06918, maskMove201), (EN.Certificate.SharedKeys.v10833,
       maskMove486)]⟩,
     ⟨(blockIndex 24), (blockIndex 116), mark24, mark116, template94, [
       (EN.Certificate.SharedKeys.v06956, maskMove201), (EN.Certificate.SharedKeys.v10852,
       maskMove486)]⟩,
     ⟨(blockIndex 24), (blockIndex 117), mark24, mark117, template94, [
       (EN.Certificate.SharedKeys.v06832, maskMove201), (EN.Certificate.SharedKeys.v10746,
       maskMove486)]⟩,
     ⟨(blockIndex 24), (blockIndex 118), mark24, mark118, template94, [
       (EN.Certificate.SharedKeys.v06877, maskMove201), (EN.Certificate.SharedKeys.v10800,
       maskMove486)]⟩,
     ⟨(blockIndex 24), (blockIndex 119), mark24, mark119, template94, [
       (EN.Certificate.SharedKeys.v06877, maskMove202), (EN.Certificate.SharedKeys.v10754,
       maskMove485)]⟩,
     ⟨(blockIndex 24), (blockIndex 120), mark24, mark120, template94, [
       (EN.Certificate.SharedKeys.v06949, maskMove201), (EN.Certificate.SharedKeys.v10845,
       maskMove486)]⟩,
     ⟨(blockIndex 24), (blockIndex 121), mark24, mark121, template94, [
       (EN.Certificate.SharedKeys.v06949, maskMove202), (EN.Certificate.SharedKeys.v10838,
       maskMove486)]⟩,
     ⟨(blockIndex 24), (blockIndex 122), mark24, mark122, template94, [
       (EN.Certificate.SharedKeys.v06962, maskMove201), (EN.Certificate.SharedKeys.v10859,
       maskMove486)]⟩,
     ⟨(blockIndex 24), (blockIndex 123), mark24, mark123, template95, [
       (EN.Certificate.SharedKeys.v09416, maskMove205), (EN.Certificate.SharedKeys.v11696,
       maskMove489)]⟩,
     ⟨(blockIndex 24), (blockIndex 124), mark24, mark124, template95, [
       (EN.Certificate.SharedKeys.v09452, maskMove205), (EN.Certificate.SharedKeys.v11746,
       maskMove489)]⟩,
     ⟨(blockIndex 24), (blockIndex 125), mark24, mark125, template95, [
       (EN.Certificate.SharedKeys.v09452, maskMove206), (EN.Certificate.SharedKeys.v11714,
       maskMove490)]⟩] (by checked_rfl)

end Representatives2048

namespace Representatives2080


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 126), mark24, mark126, template95, [
      (EN.Certificate.SharedKeys.v09378, maskMove207), (EN.Certificate.SharedKeys.v11651,
      maskMove491)]⟩,
     ⟨(blockIndex 24), (blockIndex 127), mark24, mark127, template95, [
       (EN.Certificate.SharedKeys.v09415, maskMove207), (EN.Certificate.SharedKeys.v11695,
       maskMove491)]⟩,
     ⟨(blockIndex 24), (blockIndex 128), mark24, mark128, template95, [
       (EN.Certificate.SharedKeys.v09378, maskMove208), (EN.Certificate.SharedKeys.v11626,
       maskMove491)]⟩,
     ⟨(blockIndex 24), (blockIndex 129), mark24, mark129, template95, [
       (EN.Certificate.SharedKeys.v09451, maskMove207), (EN.Certificate.SharedKeys.v11745,
       maskMove491)]⟩,
     ⟨(blockIndex 24), (blockIndex 130), mark24, mark130, template95, [
       (EN.Certificate.SharedKeys.v09446, maskMove207), (EN.Certificate.SharedKeys.v11669,
       maskMove492)]⟩,
     ⟨(blockIndex 24), (blockIndex 131), mark24, mark131, template95, [
       (EN.Certificate.SharedKeys.v09451, maskMove208), (EN.Certificate.SharedKeys.v11713,
       maskMove492)]⟩,
     ⟨(blockIndex 24), (blockIndex 132), mark24, mark132, template96, [
       (EN.Certificate.SharedKeys.v01563, maskMove6)]⟩,
     ⟨(blockIndex 24), (blockIndex 133), mark24, mark133, template96, [
       (EN.Certificate.SharedKeys.v01642, maskMove6)]⟩,
     ⟨(blockIndex 24), (blockIndex 134), mark24, mark134, template96, [
       (EN.Certificate.SharedKeys.v01486, maskMove7)]⟩,
     ⟨(blockIndex 24), (blockIndex 135), mark24, mark135, template96, [
       (EN.Certificate.SharedKeys.v01560, maskMove7)]⟩,
     ⟨(blockIndex 24), (blockIndex 136), mark24, mark136, template96, [
       (EN.Certificate.SharedKeys.v01639, maskMove7)]⟩,
     ⟨(blockIndex 25), (blockIndex 25), mark25, mark25, template61, [
       (EN.Certificate.SharedKeys.v00592, maskMove3)]⟩,
     ⟨(blockIndex 25), (blockIndex 26), mark25, mark26, template62, [
       (EN.Certificate.SharedKeys.v01674, maskMove7)]⟩,
     ⟨(blockIndex 25), (blockIndex 27), mark25, mark27, template63, [
       (EN.Certificate.SharedKeys.v02922, maskMove8)]⟩,
     ⟨(blockIndex 25), (blockIndex 28), mark25, mark28, template63, [
       (EN.Certificate.SharedKeys.v03052, maskMove9)]⟩,
     ⟨(blockIndex 25), (blockIndex 29), mark25, mark29, template63, [
       (EN.Certificate.SharedKeys.v03087, maskMove9)]⟩,
     ⟨(blockIndex 25), (blockIndex 30), mark25, mark30, template63, [
       (EN.Certificate.SharedKeys.v02900, maskMove9)]⟩,
     ⟨(blockIndex 25), (blockIndex 31), mark25, mark31, template63, [
       (EN.Certificate.SharedKeys.v03019, maskMove8)]⟩,
     ⟨(blockIndex 25), (blockIndex 32), mark25, mark32, template63, [
       (EN.Certificate.SharedKeys.v02997, maskMove9)]⟩,
     ⟨(blockIndex 25), (blockIndex 33), mark25, mark33, template63, [
       (EN.Certificate.SharedKeys.v03073, maskMove9)]⟩,
     ⟨(blockIndex 25), (blockIndex 40), mark25, mark40, template64, [
       (EN.Certificate.SharedKeys.v00655, maskMove2)]⟩,
     ⟨(blockIndex 25), (blockIndex 41), mark25, mark41, template65, [
       (EN.Certificate.SharedKeys.v01590, maskMove11)]⟩,
     ⟨(blockIndex 25), (blockIndex 45), mark25, mark45, template66, [
       (EN.Certificate.SharedKeys.v02971, maskMove12)]⟩,
     ⟨(blockIndex 25), (blockIndex 46), mark25, mark46, template66, [
       (EN.Certificate.SharedKeys.v02832, maskMove12)]⟩,
     ⟨(blockIndex 25), (blockIndex 47), mark25, mark47, template66, [
       (EN.Certificate.SharedKeys.v02992, maskMove12)]⟩,
     ⟨(blockIndex 25), (blockIndex 48), mark25, mark48, template66, [
       (EN.Certificate.SharedKeys.v02853, maskMove13)]⟩,
     ⟨(blockIndex 25), (blockIndex 49), mark25, mark49, template66, [
       (EN.Certificate.SharedKeys.v03013, maskMove12)]⟩,
     ⟨(blockIndex 25), (blockIndex 50), mark25, mark50, template66, [
       (EN.Certificate.SharedKeys.v02937, maskMove12)]⟩,
     ⟨(blockIndex 25), (blockIndex 51), mark25, mark51, template66, [
       (EN.Certificate.SharedKeys.v02953, maskMove13)]⟩,
     ⟨(blockIndex 25), (blockIndex 52), mark25, mark52, template67, [
       (EN.Certificate.SharedKeys.v01828, maskMove20)]⟩,
     ⟨(blockIndex 25), (blockIndex 53), mark25, mark53, template67, [
       (EN.Certificate.SharedKeys.v01800, maskMove20)]⟩,
     ⟨(blockIndex 25), (blockIndex 54), mark25, mark54, template67, [
       (EN.Certificate.SharedKeys.v01767, maskMove24)]⟩] (by checked_rfl)

end Representatives2080

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives2112


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 55), mark25, mark55, template67, [
      (EN.Certificate.SharedKeys.v01815, maskMove24)]⟩,
     ⟨(blockIndex 25), (blockIndex 56), mark25, mark56, template67, [
       (EN.Certificate.SharedKeys.v01827, maskMove24)]⟩,
     ⟨(blockIndex 25), (blockIndex 57), mark25, mark57, template67, [
       (EN.Certificate.SharedKeys.v01783, maskMove24)]⟩,
     ⟨(blockIndex 25), (blockIndex 58), mark25, mark58, template67, [
       (EN.Certificate.SharedKeys.v01799, maskMove25)]⟩,
     ⟨(blockIndex 25), (blockIndex 59), mark25, mark59, template68, [
       (EN.Certificate.SharedKeys.v03440, maskMove26)]⟩,
     ⟨(blockIndex 25), (blockIndex 60), mark25, mark60, template68, [
       (EN.Certificate.SharedKeys.v03385, maskMove27)]⟩,
     ⟨(blockIndex 25), (blockIndex 61), mark25, mark61, template68, [
       (EN.Certificate.SharedKeys.v03501, maskMove29)]⟩,
     ⟨(blockIndex 25), (blockIndex 62), mark25, mark62, template68, [
       (EN.Certificate.SharedKeys.v03316, maskMove29)]⟩,
     ⟨(blockIndex 25), (blockIndex 63), mark25, mark63, template68, [
       (EN.Certificate.SharedKeys.v03489, maskMove29)]⟩,
     ⟨(blockIndex 25), (blockIndex 64), mark25, mark64, template68, [
       (EN.Certificate.SharedKeys.v03439, maskMove28)]⟩,
     ⟨(blockIndex 25), (blockIndex 65), mark25, mark65, template68, [
       (EN.Certificate.SharedKeys.v03473, maskMove29)]⟩,
     ⟨(blockIndex 25), (blockIndex 66), mark25, mark66, template68, [
       (EN.Certificate.SharedKeys.v03384, maskMove29)]⟩,
     ⟨(blockIndex 25), (blockIndex 67), mark25, mark67, template69, [
       (EN.Certificate.SharedKeys.v00668, maskMove3)]⟩,
     ⟨(blockIndex 25), (blockIndex 68), mark25, mark68, template70, [
       (EN.Certificate.SharedKeys.v02136, maskMove31)]⟩,
     ⟨(blockIndex 25), (blockIndex 69), mark25, mark69, template69, [
       (EN.Certificate.SharedKeys.v00619, maskMove1)]⟩,
     ⟨(blockIndex 25), (blockIndex 70), mark25, mark70, template70, [
       (EN.Certificate.SharedKeys.v02115, maskMove31)]⟩,
     ⟨(blockIndex 25), (blockIndex 71), mark25, mark71, template69, [
       (EN.Certificate.SharedKeys.v00554, maskMove3)]⟩,
     ⟨(blockIndex 25), (blockIndex 72), mark25, mark72, template70, [
       (EN.Certificate.SharedKeys.v02094, maskMove31)]⟩,
     ⟨(blockIndex 25), (blockIndex 73), mark25, mark73, template69, [
       (EN.Certificate.SharedKeys.v00648, maskMove3)]⟩,
     ⟨(blockIndex 25), (blockIndex 74), mark25, mark74, template70, [
       (EN.Certificate.SharedKeys.v02057, maskMove31)]⟩,
     ⟨(blockIndex 25), (blockIndex 75), mark25, mark75, template69, [
       (EN.Certificate.SharedKeys.v00589, maskMove3)]⟩,
     ⟨(blockIndex 25), (blockIndex 76), mark25, mark76, template70, [
       (EN.Certificate.SharedKeys.v02036, maskMove31)]⟩,
     ⟨(blockIndex 25), (blockIndex 77), mark25, mark77, template70, [
       (EN.Certificate.SharedKeys.v02073, maskMove31)]⟩,
     ⟨(blockIndex 25), (blockIndex 78), mark25, mark78, template71, [
       (EN.Certificate.SharedKeys.v03172, maskMove35)]⟩,
     ⟨(blockIndex 25), (blockIndex 79), mark25, mark79, template71, [
       (EN.Certificate.SharedKeys.v03159, maskMove35)]⟩,
     ⟨(blockIndex 25), (blockIndex 80), mark25, mark80, template71, [
       (EN.Certificate.SharedKeys.v03188, maskMove35)]⟩,
     ⟨(blockIndex 25), (blockIndex 81), mark25, mark81, template71, [
       (EN.Certificate.SharedKeys.v03209, maskMove35)]⟩,
     ⟨(blockIndex 25), (blockIndex 82), mark25, mark82, template71, [
       (EN.Certificate.SharedKeys.v03119, maskMove35)]⟩,
     ⟨(blockIndex 25), (blockIndex 83), mark25, mark83, template71, [
       (EN.Certificate.SharedKeys.v03101, maskMove35)]⟩,
     ⟨(blockIndex 25), (blockIndex 84), mark25, mark84, template71, [
       (EN.Certificate.SharedKeys.v03138, maskMove35)]⟩,
     ⟨(blockIndex 25), (blockIndex 85), mark25, mark85, template72, [
       (EN.Certificate.SharedKeys.v02975, maskMove36)]⟩,
     ⟨(blockIndex 25), (blockIndex 86), mark25, mark86, template72, [
       (EN.Certificate.SharedKeys.v03050, maskMove37)]⟩] (by checked_rfl)

end Representatives2112

namespace Representatives2144


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 87), mark25, mark87, template72, [
      (EN.Certificate.SharedKeys.v02877, maskMove37)]⟩,
     ⟨(blockIndex 25), (blockIndex 88), mark25, mark88, template72, [
       (EN.Certificate.SharedKeys.v02878, maskMove36)]⟩,
     ⟨(blockIndex 25), (blockIndex 89), mark25, mark89, template72, [
       (EN.Certificate.SharedKeys.v02974, maskMove37)]⟩,
     ⟨(blockIndex 25), (blockIndex 90), mark25, mark90, template72, [
       (EN.Certificate.SharedKeys.v03031, maskMove37)]⟩,
     ⟨(blockIndex 25), (blockIndex 91), mark25, mark91, template72, [
       (EN.Certificate.SharedKeys.v03051, maskMove36)]⟩,
     ⟨(blockIndex 25), (blockIndex 92), mark25, mark92, template73, [
       (EN.Certificate.SharedKeys.v03601, maskMove38)]⟩,
     ⟨(blockIndex 25), (blockIndex 93), mark25, mark93, template73, [
       (EN.Certificate.SharedKeys.v03628, maskMove44)]⟩,
     ⟨(blockIndex 25), (blockIndex 94), mark25, mark94, template73, [
       (EN.Certificate.SharedKeys.v03639, maskMove44)]⟩,
     ⟨(blockIndex 25), (blockIndex 95), mark25, mark95, template73, [
       (EN.Certificate.SharedKeys.v03577, maskMove44)]⟩,
     ⟨(blockIndex 25), (blockIndex 96), mark25, mark96, template73, [
       (EN.Certificate.SharedKeys.v03579, maskMove40)]⟩,
     ⟨(blockIndex 25), (blockIndex 97), mark25, mark97, template73, [
       (EN.Certificate.SharedKeys.v03598, maskMove45)]⟩,
     ⟨(blockIndex 25), (blockIndex 98), mark25, mark98, template73, [
       (EN.Certificate.SharedKeys.v03613, maskMove44)]⟩,
     ⟨(blockIndex 25), (blockIndex 99), mark25, mark99, template73, [
       (EN.Certificate.SharedKeys.v03629, maskMove40)]⟩,
     ⟨(blockIndex 25), (blockIndex 100), mark25, mark100, template74, [
       (EN.Certificate.SharedKeys.v02911, maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 101), mark25, mark101, template74, [
       (EN.Certificate.SharedKeys.v02827, maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 102), mark25, mark102, template74, [
       (EN.Certificate.SharedKeys.v02812, maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 103), mark25, mark103, template74, [
       (EN.Certificate.SharedKeys.v02869, maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 104), mark25, mark104, template74, [
       (EN.Certificate.SharedKeys.v02793, maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 105), mark25, mark105, template74, [
       (EN.Certificate.SharedKeys.v02848, maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 106), mark25, mark106, template74, [
       (EN.Certificate.SharedKeys.v02890, maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 107), mark25, mark107, template75, [
       (EN.Certificate.SharedKeys.v03590, maskMove50)]⟩,
     ⟨(blockIndex 25), (blockIndex 108), mark25, mark108, template75, [
       (EN.Certificate.SharedKeys.v03541, maskMove51)]⟩,
     ⟨(blockIndex 25), (blockIndex 109), mark25, mark109, template75, [
       (EN.Certificate.SharedKeys.v03589, maskMove51)]⟩,
     ⟨(blockIndex 25), (blockIndex 110), mark25, mark110, template75, [
       (EN.Certificate.SharedKeys.v03555, maskMove50)]⟩,
     ⟨(blockIndex 25), (blockIndex 111), mark25, mark111, template75, [
       (EN.Certificate.SharedKeys.v03569, maskMove50)]⟩,
     ⟨(blockIndex 25), (blockIndex 112), mark25, mark112, template75, [
       (EN.Certificate.SharedKeys.v03525, maskMove51)]⟩,
     ⟨(blockIndex 25), (blockIndex 113), mark25, mark113, template75, [
       (EN.Certificate.SharedKeys.v03554, maskMove51)]⟩,
     ⟨(blockIndex 25), (blockIndex 114), mark25, mark114, template75, [
       (EN.Certificate.SharedKeys.v03568, maskMove51)]⟩,
     ⟨(blockIndex 25), (blockIndex 115), mark25, mark115, template76, [
       (EN.Certificate.SharedKeys.v03433, maskMove58)]⟩,
     ⟨(blockIndex 25), (blockIndex 116), mark25, mark116, template76, [
       (EN.Certificate.SharedKeys.v03383, maskMove58)]⟩,
     ⟨(blockIndex 25), (blockIndex 117), mark25, mark117, template76, [
       (EN.Certificate.SharedKeys.v03297, maskMove58)]⟩,
     ⟨(blockIndex 25), (blockIndex 118), mark25, mark118, template76, [
       (EN.Certificate.SharedKeys.v03404, maskMove58)]⟩] (by checked_rfl)

end Representatives2144

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives2176


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 119), mark25, mark119, template76, [
      (EN.Certificate.SharedKeys.v03417, maskMove58)]⟩,
     ⟨(blockIndex 25), (blockIndex 120), mark25, mark120, template76, [
       (EN.Certificate.SharedKeys.v03346, maskMove58)]⟩,
     ⟨(blockIndex 25), (blockIndex 121), mark25, mark121, template76, [
       (EN.Certificate.SharedKeys.v03364, maskMove58)]⟩,
     ⟨(blockIndex 25), (blockIndex 122), mark25, mark122, template76, [
       (EN.Certificate.SharedKeys.v03454, maskMove58)]⟩,
     ⟨(blockIndex 25), (blockIndex 123), mark25, mark123, template77, [
       (EN.Certificate.SharedKeys.v03754, maskMove68)]⟩,
     ⟨(blockIndex 25), (blockIndex 124), mark25, mark124, template77, [
       (EN.Certificate.SharedKeys.v03723, maskMove70)]⟩,
     ⟨(blockIndex 25), (blockIndex 125), mark25, mark125, template77, [
       (EN.Certificate.SharedKeys.v03751, maskMove70)]⟩,
     ⟨(blockIndex 25), (blockIndex 126), mark25, mark126, template77, [
       (EN.Certificate.SharedKeys.v03676, maskMove68)]⟩,
     ⟨(blockIndex 25), (blockIndex 127), mark25, mark127, template77, [
       (EN.Certificate.SharedKeys.v03741, maskMove68)]⟩,
     ⟨(blockIndex 25), (blockIndex 128), mark25, mark128, template77, [
       (EN.Certificate.SharedKeys.v03697, maskMove69)]⟩,
     ⟨(blockIndex 25), (blockIndex 129), mark25, mark129, template77, [
       (EN.Certificate.SharedKeys.v03709, maskMove70)]⟩,
     ⟨(blockIndex 25), (blockIndex 130), mark25, mark130, template77, [
       (EN.Certificate.SharedKeys.v03672, maskMove70)]⟩,
     ⟨(blockIndex 25), (blockIndex 131), mark25, mark131, template77, [
       (EN.Certificate.SharedKeys.v03737, maskMove71)]⟩,
     ⟨(blockIndex 25), (blockIndex 132), mark25, mark132, template78, [
       (EN.Certificate.SharedKeys.v00665, maskMove3)]⟩,
     ⟨(blockIndex 25), (blockIndex 133), mark25, mark133, template78, [
       (EN.Certificate.SharedKeys.v00617, maskMove3)]⟩,
     ⟨(blockIndex 25), (blockIndex 134), mark25, mark134, template78, [
       (EN.Certificate.SharedKeys.v00551, maskMove3)]⟩,
     ⟨(blockIndex 25), (blockIndex 135), mark25, mark135, template78, [
       (EN.Certificate.SharedKeys.v00645, maskMove3)]⟩,
     ⟨(blockIndex 25), (blockIndex 136), mark25, mark136, template78, [
       (EN.Certificate.SharedKeys.v00586, maskMove3)]⟩,
     ⟨(blockIndex 26), (blockIndex 26), mark26, mark26, template79, [
       (EN.Certificate.SharedKeys.v04200, maskMove78), (EN.Certificate.SharedKeys.v07386,
       maskMove347)]⟩,
     ⟨(blockIndex 26), (blockIndex 27), mark26, mark27, template81, [
       (EN.Certificate.SharedKeys.v05738, maskMove80), (EN.Certificate.SharedKeys.v10134,
       maskMove349)]⟩,
     ⟨(blockIndex 26), (blockIndex 28), mark26, mark28, template81, [
       (EN.Certificate.SharedKeys.v05806, maskMove81), (EN.Certificate.SharedKeys.v10188,
       maskMove349)]⟩,
     ⟨(blockIndex 26), (blockIndex 29), mark26, mark29, template81, [
       (EN.Certificate.SharedKeys.v05819, maskMove81), (EN.Certificate.SharedKeys.v10200,
       maskMove350)]⟩,
     ⟨(blockIndex 26), (blockIndex 30), mark26, mark30, template81, [
       (EN.Certificate.SharedKeys.v05730, maskMove81), (EN.Certificate.SharedKeys.v10094,
       maskMove349)]⟩,
     ⟨(blockIndex 26), (blockIndex 31), mark26, mark31, template81, [
       (EN.Certificate.SharedKeys.v05778, maskMove80), (EN.Certificate.SharedKeys.v10174,
       maskMove350)]⟩,
     ⟨(blockIndex 26), (blockIndex 32), mark26, mark32, template81, [
       (EN.Certificate.SharedKeys.v05770, maskMove81), (EN.Certificate.SharedKeys.v10108,
       maskMove350)]⟩,
     ⟨(blockIndex 26), (blockIndex 33), mark26, mark33, template81, [
       (EN.Certificate.SharedKeys.v05813, maskMove81), (EN.Certificate.SharedKeys.v10207,
       maskMove349)]⟩,
     ⟨(blockIndex 26), (blockIndex 41), mark26, mark41, template83, [
       (EN.Certificate.SharedKeys.v04294, maskMove88), (EN.Certificate.SharedKeys.v07692,
       maskMove358)]⟩,
     ⟨(blockIndex 26), (blockIndex 45), mark26, mark45, template84, [
       (EN.Certificate.SharedKeys.v06498, maskMove90), (EN.Certificate.SharedKeys.v10512,
       maskMove360)]⟩,
     ⟨(blockIndex 26), (blockIndex 46), mark26, mark46, template84, [
       (EN.Certificate.SharedKeys.v06603, maskMove90), (EN.Certificate.SharedKeys.v10666,
       maskMove360)]⟩,
     ⟨(blockIndex 26), (blockIndex 47), mark26, mark47, template84, [
       (EN.Certificate.SharedKeys.v06645, maskMove90), (EN.Certificate.SharedKeys.v10694,
       maskMove360)]⟩,
     ⟨(blockIndex 26), (blockIndex 48), mark26, mark48, template84, [
       (EN.Certificate.SharedKeys.v06449, maskMove90), (EN.Certificate.SharedKeys.v10456,
       maskMove360)]⟩,
     ⟨(blockIndex 26), (blockIndex 49), mark26, mark49, template84, [
       (EN.Certificate.SharedKeys.v06540, maskMove90), (EN.Certificate.SharedKeys.v10603,
       maskMove360)]⟩] (by checked_rfl)

end Representatives2176

namespace Representatives2208


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 50), mark26, mark50, template84, [
      (EN.Certificate.SharedKeys.v06638, maskMove90), (EN.Certificate.SharedKeys.v10687,
      maskMove360)]⟩,
     ⟨(blockIndex 26), (blockIndex 51), mark26, mark51, template84, [
       (EN.Certificate.SharedKeys.v06624, maskMove90), (EN.Certificate.SharedKeys.v10638,
       maskMove360)]⟩,
     ⟨(blockIndex 26), (blockIndex 52), mark26, mark52, template85, [
       (EN.Certificate.SharedKeys.v04422, maskMove102), (EN.Certificate.SharedKeys.v08010,
       maskMove373)]⟩,
     ⟨(blockIndex 26), (blockIndex 53), mark26, mark53, template85, [
       (EN.Certificate.SharedKeys.v04445, maskMove104), (EN.Certificate.SharedKeys.v08049,
       maskMove374)]⟩,
     ⟨(blockIndex 26), (blockIndex 54), mark26, mark54, template85, [
       (EN.Certificate.SharedKeys.v04390, maskMove106), (EN.Certificate.SharedKeys.v07899,
       maskMove374)]⟩,
     ⟨(blockIndex 26), (blockIndex 55), mark26, mark55, template85, [
       (EN.Certificate.SharedKeys.v04414, maskMove106), (EN.Certificate.SharedKeys.v08002,
       maskMove374)]⟩,
     ⟨(blockIndex 26), (blockIndex 56), mark26, mark56, template85, [
       (EN.Certificate.SharedKeys.v04420, maskMove107), (EN.Certificate.SharedKeys.v07937,
       maskMove374)]⟩,
     ⟨(blockIndex 26), (blockIndex 57), mark26, mark57, template85, [
       (EN.Certificate.SharedKeys.v04438, maskMove106), (EN.Certificate.SharedKeys.v08042,
       maskMove374)]⟩,
     ⟨(blockIndex 26), (blockIndex 58), mark26, mark58, template85, [
       (EN.Certificate.SharedKeys.v04444, maskMove107), (EN.Certificate.SharedKeys.v08029,
       maskMove374)]⟩,
     ⟨(blockIndex 26), (blockIndex 59), mark26, mark59, template86, [
       (EN.Certificate.SharedKeys.v06900, maskMove110), (EN.Certificate.SharedKeys.v10821,
       maskMove377)]⟩,
     ⟨(blockIndex 26), (blockIndex 60), mark26, mark60, template86, [
       (EN.Certificate.SharedKeys.v06983, maskMove110), (EN.Certificate.SharedKeys.v10901,
       maskMove377)]⟩,
     ⟨(blockIndex 26), (blockIndex 61), mark26, mark61, template86, [
       (EN.Certificate.SharedKeys.v07002, maskMove111), (EN.Certificate.SharedKeys.v10913,
       maskMove378)]⟩,
     ⟨(blockIndex 26), (blockIndex 62), mark26, mark62, template86, [
       (EN.Certificate.SharedKeys.v06846, maskMove111), (EN.Certificate.SharedKeys.v10776,
       maskMove377)]⟩,
     ⟨(blockIndex 26), (blockIndex 63), mark26, mark63, template86, [
       (EN.Certificate.SharedKeys.v06932, maskMove111), (EN.Certificate.SharedKeys.v10868,
       maskMove378)]⟩,
     ⟨(blockIndex 26), (blockIndex 64), mark26, mark64, template86, [
       (EN.Certificate.SharedKeys.v06899, maskMove111), (EN.Certificate.SharedKeys.v10790,
       maskMove378)]⟩,
     ⟨(blockIndex 26), (blockIndex 65), mark26, mark65, template86, [
       (EN.Certificate.SharedKeys.v06996, maskMove111), (EN.Certificate.SharedKeys.v10920,
       maskMove377)]⟩,
     ⟨(blockIndex 26), (blockIndex 66), mark26, mark66, template86, [
       (EN.Certificate.SharedKeys.v06982, maskMove111), (EN.Certificate.SharedKeys.v10887,
       maskMove377)]⟩,
     ⟨(blockIndex 26), (blockIndex 67), mark26, mark67, template87, [
       (EN.Certificate.SharedKeys.v01607, maskMove6)]⟩,
     ⟨(blockIndex 26), (blockIndex 68), mark26, mark68, template88, [
       (EN.Certificate.SharedKeys.v05321, maskMove139), (EN.Certificate.SharedKeys.v09954,
       maskMove405)]⟩,
     ⟨(blockIndex 26), (blockIndex 69), mark26, mark69, template87, [
       (EN.Certificate.SharedKeys.v01684, maskMove6)]⟩,
     ⟨(blockIndex 26), (blockIndex 70), mark26, mark70, template88, [
       (EN.Certificate.SharedKeys.v05384, maskMove139), (EN.Certificate.SharedKeys.v09989,
       maskMove405)]⟩,
     ⟨(blockIndex 26), (blockIndex 71), mark26, mark71, template87, [
       (EN.Certificate.SharedKeys.v01507, maskMove7)]⟩,
     ⟨(blockIndex 26), (blockIndex 72), mark26, mark72, template88, [
       (EN.Certificate.SharedKeys.v05286, maskMove139), (EN.Certificate.SharedKeys.v09828,
       maskMove405)]⟩,
     ⟨(blockIndex 26), (blockIndex 73), mark26, mark73, template87, [
       (EN.Certificate.SharedKeys.v01586, maskMove7)]⟩,
     ⟨(blockIndex 26), (blockIndex 74), mark26, mark74, template88, [
       (EN.Certificate.SharedKeys.v05244, maskMove139), (EN.Certificate.SharedKeys.v09877,
       maskMove405)]⟩,
     ⟨(blockIndex 26), (blockIndex 75), mark26, mark75, template87, [
       (EN.Certificate.SharedKeys.v01665, maskMove7)]⟩,
     ⟨(blockIndex 26), (blockIndex 76), mark26, mark76, template88, [
       (EN.Certificate.SharedKeys.v05370, maskMove139), (EN.Certificate.SharedKeys.v09982,
       maskMove405)]⟩,
     ⟨(blockIndex 26), (blockIndex 77), mark26, mark77, template88, [
       (EN.Certificate.SharedKeys.v05377, maskMove139), (EN.Certificate.SharedKeys.v09996,
       maskMove405)]⟩,
     ⟨(blockIndex 26), (blockIndex 78), mark26, mark78, template89, [
       (EN.Certificate.SharedKeys.v08383, maskMove141), (EN.Certificate.SharedKeys.v11166,
       maskMove408)]⟩,
     ⟨(blockIndex 26), (blockIndex 79), mark26, mark79, template89, [
       (EN.Certificate.SharedKeys.v08456, maskMove142), (EN.Certificate.SharedKeys.v11252,
       maskMove409)]⟩,
     ⟨(blockIndex 26), (blockIndex 80), mark26, mark80, template89, [
       (EN.Certificate.SharedKeys.v08462, maskMove142), (EN.Certificate.SharedKeys.v11226,
       maskMove408)]⟩,
     ⟨(blockIndex 26), (blockIndex 81), mark26, mark81, template89, [
       (EN.Certificate.SharedKeys.v08408, maskMove142), (EN.Certificate.SharedKeys.v11110,
       maskMove409)]⟩] (by checked_rfl)

end Representatives2208

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives2240


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 82), mark26, mark82, template89, [
      (EN.Certificate.SharedKeys.v08368, maskMove142), (EN.Certificate.SharedKeys.v11158,
      maskMove409)]⟩,
     ⟨(blockIndex 26), (blockIndex 83), mark26, mark83, template89, [
       (EN.Certificate.SharedKeys.v08442, maskMove142), (EN.Certificate.SharedKeys.v11245,
       maskMove409)]⟩,
     ⟨(blockIndex 26), (blockIndex 84), mark26, mark84, template89, [
       (EN.Certificate.SharedKeys.v08449, maskMove142), (EN.Certificate.SharedKeys.v11218,
       maskMove409)]⟩,
     ⟨(blockIndex 26), (blockIndex 85), mark26, mark85, template90, [
       (EN.Certificate.SharedKeys.v05762, maskMove147), (EN.Certificate.SharedKeys.v10166,
       maskMove416)]⟩,
     ⟨(blockIndex 26), (blockIndex 86), mark26, mark86, template90, [
       (EN.Certificate.SharedKeys.v05804, maskMove148), (EN.Certificate.SharedKeys.v10186,
       maskMove417)]⟩,
     ⟨(blockIndex 26), (blockIndex 87), mark26, mark87, template90, [
       (EN.Certificate.SharedKeys.v05721, maskMove148), (EN.Certificate.SharedKeys.v10085,
       maskMove417)]⟩,
     ⟨(blockIndex 26), (blockIndex 88), mark26, mark88, template90, [
       (EN.Certificate.SharedKeys.v05722, maskMove147), (EN.Certificate.SharedKeys.v10125,
       maskMove417)]⟩,
     ⟨(blockIndex 26), (blockIndex 89), mark26, mark89, template90, [
       (EN.Certificate.SharedKeys.v05761, maskMove148), (EN.Certificate.SharedKeys.v10100,
       maskMove416)]⟩,
     ⟨(blockIndex 26), (blockIndex 90), mark26, mark90, template90, [
       (EN.Certificate.SharedKeys.v05799, maskMove148), (EN.Certificate.SharedKeys.v10179,
       maskMove417)]⟩,
     ⟨(blockIndex 26), (blockIndex 91), mark26, mark91, template90, [
       (EN.Certificate.SharedKeys.v05805, maskMove147), (EN.Certificate.SharedKeys.v10193,
       maskMove417)]⟩,
     ⟨(blockIndex 26), (blockIndex 92), mark26, mark92, template91, [
       (EN.Certificate.SharedKeys.v08512, maskMove151), (EN.Certificate.SharedKeys.v11391,
       maskMove428)]⟩,
     ⟨(blockIndex 26), (blockIndex 93), mark26, mark93, template91, [
       (EN.Certificate.SharedKeys.v08530, maskMove157), (EN.Certificate.SharedKeys.v11477,
       maskMove429)]⟩,
     ⟨(blockIndex 26), (blockIndex 94), mark26, mark94, template91, [
       (EN.Certificate.SharedKeys.v08536, maskMove157), (EN.Certificate.SharedKeys.v11451,
       maskMove428)]⟩,
     ⟨(blockIndex 26), (blockIndex 95), mark26, mark95, template91, [
       (EN.Certificate.SharedKeys.v08502, maskMove157), (EN.Certificate.SharedKeys.v11335,
       maskMove429)]⟩,
     ⟨(blockIndex 26), (blockIndex 96), mark26, mark96, template91, [
       (EN.Certificate.SharedKeys.v08504, maskMove153), (EN.Certificate.SharedKeys.v11383,
       maskMove429)]⟩,
     ⟨(blockIndex 26), (blockIndex 97), mark26, mark97, template91, [
       (EN.Certificate.SharedKeys.v08509, maskMove158), (EN.Certificate.SharedKeys.v11296,
       maskMove429)]⟩,
     ⟨(blockIndex 26), (blockIndex 98), mark26, mark98, template91, [
       (EN.Certificate.SharedKeys.v08525, maskMove157), (EN.Certificate.SharedKeys.v11470,
       maskMove429)]⟩,
     ⟨(blockIndex 26), (blockIndex 99), mark26, mark99, template91, [
       (EN.Certificate.SharedKeys.v08531, maskMove153), (EN.Certificate.SharedKeys.v11443,
       maskMove429)]⟩,
     ⟨(blockIndex 26), (blockIndex 100), mark26, mark100, template92, [
       (EN.Certificate.SharedKeys.v06524, maskMove186), (EN.Certificate.SharedKeys.v10594,
       maskMove470)]⟩,
     ⟨(blockIndex 26), (blockIndex 101), mark26, mark101, template92, [
       (EN.Certificate.SharedKeys.v06601, maskMove186), (EN.Certificate.SharedKeys.v10664,
       maskMove470)]⟩,
     ⟨(blockIndex 26), (blockIndex 102), mark26, mark102, template92, [
       (EN.Certificate.SharedKeys.v06433, maskMove186), (EN.Certificate.SharedKeys.v10447,
       maskMove470)]⟩,
     ⟨(blockIndex 26), (blockIndex 103), mark26, mark103, template92, [
       (EN.Certificate.SharedKeys.v06482, maskMove186), (EN.Certificate.SharedKeys.v10503,
       maskMove470)]⟩,
     ⟨(blockIndex 26), (blockIndex 104), mark26, mark104, template92, [
       (EN.Certificate.SharedKeys.v06587, maskMove186), (EN.Certificate.SharedKeys.v10657,
       maskMove470)]⟩,
     ⟨(blockIndex 26), (blockIndex 105), mark26, mark105, template92, [
       (EN.Certificate.SharedKeys.v06594, maskMove186), (EN.Certificate.SharedKeys.v10629,
       maskMove470)]⟩,
     ⟨(blockIndex 26), (blockIndex 106), mark26, mark106, template92, [
       (EN.Certificate.SharedKeys.v06608, maskMove186), (EN.Certificate.SharedKeys.v10671,
       maskMove470)]⟩,
     ⟨(blockIndex 26), (blockIndex 107), mark26, mark107, template93, [
       (EN.Certificate.SharedKeys.v09254, maskMove189), (EN.Certificate.SharedKeys.v11573,
       maskMove473)]⟩,
     ⟨(blockIndex 26), (blockIndex 108), mark26, mark108, template93, [
       (EN.Certificate.SharedKeys.v09327, maskMove190), (EN.Certificate.SharedKeys.v11603,
       maskMove475)]⟩,
     ⟨(blockIndex 26), (blockIndex 109), mark26, mark109, template93, [
       (EN.Certificate.SharedKeys.v09340, maskMove190), (EN.Certificate.SharedKeys.v11573,
       maskMove474)]⟩,
     ⟨(blockIndex 26), (blockIndex 110), mark26, mark110, template93, [
       (EN.Certificate.SharedKeys.v09205, maskMove190), (EN.Certificate.SharedKeys.v11520,
       maskMove475)]⟩,
     ⟨(blockIndex 26), (blockIndex 111), mark26, mark111, template93, [
       (EN.Certificate.SharedKeys.v09246, maskMove190), (EN.Certificate.SharedKeys.v11565,
       maskMove475)]⟩,
     ⟨(blockIndex 26), (blockIndex 112), mark26, mark112, template93, [
       (EN.Certificate.SharedKeys.v09320, maskMove190), (EN.Certificate.SharedKeys.v11597,
       maskMove475)]⟩,
     ⟨(blockIndex 26), (blockIndex 113), mark26, mark113, template93, [
       (EN.Certificate.SharedKeys.v09306, maskMove190), (EN.Certificate.SharedKeys.v11520,
       maskMove476)]⟩] (by checked_rfl)

end Representatives2240

namespace Representatives2272


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 114), mark26, mark114, template93, [
      (EN.Certificate.SharedKeys.v09333, maskMove190), (EN.Certificate.SharedKeys.v11565,
      maskMove476)]⟩,
     ⟨(blockIndex 26), (blockIndex 115), mark26, mark115, template94, [
       (EN.Certificate.SharedKeys.v06924, maskMove201), (EN.Certificate.SharedKeys.v10860,
       maskMove485)]⟩,
     ⟨(blockIndex 26), (blockIndex 116), mark26, mark116, template94, [
       (EN.Certificate.SharedKeys.v06981, maskMove201), (EN.Certificate.SharedKeys.v10899,
       maskMove486)]⟩,
     ⟨(blockIndex 26), (blockIndex 117), mark26, mark117, template94, [
       (EN.Certificate.SharedKeys.v06838, maskMove201), (EN.Certificate.SharedKeys.v10767,
       maskMove486)]⟩,
     ⟨(blockIndex 26), (blockIndex 118), mark26, mark118, template94, [
       (EN.Certificate.SharedKeys.v06884, maskMove201), (EN.Certificate.SharedKeys.v10812,
       maskMove486)]⟩,
     ⟨(blockIndex 26), (blockIndex 119), mark26, mark119, template94, [
       (EN.Certificate.SharedKeys.v06891, maskMove202), (EN.Certificate.SharedKeys.v10782,
       maskMove485)]⟩,
     ⟨(blockIndex 26), (blockIndex 120), mark26, mark120, template94, [
       (EN.Certificate.SharedKeys.v06968, maskMove201), (EN.Certificate.SharedKeys.v10892,
       maskMove486)]⟩,
     ⟨(blockIndex 26), (blockIndex 121), mark26, mark121, template94, [
       (EN.Certificate.SharedKeys.v06975, maskMove201), (EN.Certificate.SharedKeys.v10878,
       maskMove486)]⟩,
     ⟨(blockIndex 26), (blockIndex 122), mark26, mark122, template94, [
       (EN.Certificate.SharedKeys.v06988, maskMove201), (EN.Certificate.SharedKeys.v10906,
       maskMove486)]⟩,
     ⟨(blockIndex 26), (blockIndex 123), mark26, mark123, template95, [
       (EN.Certificate.SharedKeys.v09435, maskMove205), (EN.Certificate.SharedKeys.v11728,
       maskMove489)]⟩,
     ⟨(blockIndex 26), (blockIndex 124), mark26, mark124, template95, [
       (EN.Certificate.SharedKeys.v09477, maskMove207), (EN.Certificate.SharedKeys.v11758,
       maskMove491)]⟩,
     ⟨(blockIndex 26), (blockIndex 125), mark26, mark125, template95, [
       (EN.Certificate.SharedKeys.v09489, maskMove207), (EN.Certificate.SharedKeys.v11728,
       maskMove490)]⟩,
     ⟨(blockIndex 26), (blockIndex 126), mark26, mark126, template95, [
       (EN.Certificate.SharedKeys.v09390, maskMove207), (EN.Certificate.SharedKeys.v11675,
       maskMove491)]⟩,
     ⟨(blockIndex 26), (blockIndex 127), mark26, mark127, template95, [
       (EN.Certificate.SharedKeys.v09427, maskMove207), (EN.Certificate.SharedKeys.v11720,
       maskMove491)]⟩,
     ⟨(blockIndex 26), (blockIndex 128), mark26, mark128, template95, [
       (EN.Certificate.SharedKeys.v09397, maskMove208), (EN.Certificate.SharedKeys.v11632,
       maskMove491)]⟩,
     ⟨(blockIndex 26), (blockIndex 129), mark26, mark129, template95, [
       (EN.Certificate.SharedKeys.v09470, maskMove207), (EN.Certificate.SharedKeys.v11752,
       maskMove491)]⟩,
     ⟨(blockIndex 26), (blockIndex 130), mark26, mark130, template95, [
       (EN.Certificate.SharedKeys.v09463, maskMove207), (EN.Certificate.SharedKeys.v11675,
       maskMove492)]⟩,
     ⟨(blockIndex 26), (blockIndex 131), mark26, mark131, template95, [
       (EN.Certificate.SharedKeys.v09483, maskMove207), (EN.Certificate.SharedKeys.v11720,
       maskMove492)]⟩,
     ⟨(blockIndex 26), (blockIndex 132), mark26, mark132, template96, [
       (EN.Certificate.SharedKeys.v01605, maskMove6)]⟩,
     ⟨(blockIndex 26), (blockIndex 133), mark26, mark133, template96, [
       (EN.Certificate.SharedKeys.v01681, maskMove7)]⟩,
     ⟨(blockIndex 26), (blockIndex 134), mark26, mark134, template96, [
       (EN.Certificate.SharedKeys.v01502, maskMove7)]⟩,
     ⟨(blockIndex 26), (blockIndex 135), mark26, mark135, template96, [
       (EN.Certificate.SharedKeys.v01581, maskMove7)]⟩,
     ⟨(blockIndex 26), (blockIndex 136), mark26, mark136, template96, [
       (EN.Certificate.SharedKeys.v01660, maskMove7)]⟩,
     ⟨(blockIndex 27), (blockIndex 27), mark27, mark27, template97, [
       (EN.Certificate.SharedKeys.v07871, maskMove82), (EN.Certificate.SharedKeys.v13192,
       maskMove351)]⟩,
     ⟨(blockIndex 27), (blockIndex 28), mark27, mark28, template97, [
       (EN.Certificate.SharedKeys.v07896, maskMove82), (EN.Certificate.SharedKeys.v13211,
       maskMove351)]⟩,
     ⟨(blockIndex 27), (blockIndex 29), mark27, mark29, template97, [
       (EN.Certificate.SharedKeys.v07903, maskMove83), (EN.Certificate.SharedKeys.v13224,
       maskMove352)]⟩,
     ⟨(blockIndex 27), (blockIndex 30), mark27, mark30, template97, [
       (EN.Certificate.SharedKeys.v07877, maskMove82), (EN.Certificate.SharedKeys.v13148,
       maskMove351)]⟩,
     ⟨(blockIndex 27), (blockIndex 31), mark27, mark31, template97, [
       (EN.Certificate.SharedKeys.v07883, maskMove82), (EN.Certificate.SharedKeys.v13205,
       maskMove351)]⟩,
     ⟨(blockIndex 27), (blockIndex 32), mark27, mark32, template97, [
       (EN.Certificate.SharedKeys.v07890, maskMove83), (EN.Certificate.SharedKeys.v13199,
       maskMove352)]⟩,
     ⟨(blockIndex 27), (blockIndex 33), mark27, mark33, template97, [
       (EN.Certificate.SharedKeys.v07909, maskMove82), (EN.Certificate.SharedKeys.v13217,
       maskMove351)]⟩,
     ⟨(blockIndex 27), (blockIndex 45), mark27, mark45, template98, [
       (EN.Certificate.SharedKeys.v10220, maskMove93), (EN.Certificate.SharedKeys.v13665,
       maskMove361)]⟩,
     ⟨(blockIndex 27), (blockIndex 46), mark27, mark46, template98, [
       (EN.Certificate.SharedKeys.v10225, maskMove91), (EN.Certificate.SharedKeys.v13685,
       maskMove361)]⟩] (by checked_rfl)

end Representatives2272

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives2304


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 47), mark27, mark47, template98, [
      (EN.Certificate.SharedKeys.v10232, maskMove91), (EN.Certificate.SharedKeys.v13705,
      maskMove361)]⟩,
     ⟨(blockIndex 27), (blockIndex 48), mark27, mark48, template98, [
       (EN.Certificate.SharedKeys.v10224, maskMove95), (EN.Certificate.SharedKeys.v13632,
       maskMove361)]⟩,
     ⟨(blockIndex 27), (blockIndex 49), mark27, mark49, template98, [
       (EN.Certificate.SharedKeys.v10231, maskMove93), (EN.Certificate.SharedKeys.v13679,
       maskMove361)]⟩,
     ⟨(blockIndex 27), (blockIndex 50), mark27, mark50, template98, [
       (EN.Certificate.SharedKeys.v10246, maskMove91), (EN.Certificate.SharedKeys.v13698,
       maskMove361)]⟩,
     ⟨(blockIndex 27), (blockIndex 51), mark27, mark51, template98, [
       (EN.Certificate.SharedKeys.v10245, maskMove93), (EN.Certificate.SharedKeys.v13691,
       maskMove361)]⟩,
     ⟨(blockIndex 27), (blockIndex 52), mark27, mark52, template99, [
       (EN.Certificate.SharedKeys.v07914, maskMove108), (EN.Certificate.SharedKeys.v11343,
       maskMove375)]⟩,
     ⟨(blockIndex 27), (blockIndex 53), mark27, mark53, template99, [
       (EN.Certificate.SharedKeys.v07933, maskMove108), (EN.Certificate.SharedKeys.v11363,
       maskMove375)]⟩,
     ⟨(blockIndex 27), (blockIndex 54), mark27, mark54, template99, [
       (EN.Certificate.SharedKeys.v07876, maskMove108), (EN.Certificate.SharedKeys.v11271,
       maskMove375)]⟩,
     ⟨(blockIndex 27), (blockIndex 55), mark27, mark55, template99, [
       (EN.Certificate.SharedKeys.v07927, maskMove108), (EN.Certificate.SharedKeys.v11356,
       maskMove375)]⟩,
     ⟨(blockIndex 27), (blockIndex 56), mark27, mark56, template99, [
       (EN.Certificate.SharedKeys.v07927, maskMove109), (EN.Certificate.SharedKeys.v11349,
       maskMove376)]⟩,
     ⟨(blockIndex 27), (blockIndex 57), mark27, mark57, template99, [
       (EN.Certificate.SharedKeys.v07940, maskMove108), (EN.Certificate.SharedKeys.v11377,
       maskMove375)]⟩,
     ⟨(blockIndex 27), (blockIndex 58), mark27, mark58, template99, [
       (EN.Certificate.SharedKeys.v07940, maskMove109), (EN.Certificate.SharedKeys.v11370,
       maskMove375)]⟩,
     ⟨(blockIndex 27), (blockIndex 59), mark27, mark59, template100, [
       (EN.Certificate.SharedKeys.v10731, maskMove112), (EN.Certificate.SharedKeys.v14106,
       maskMove379)]⟩,
     ⟨(blockIndex 27), (blockIndex 60), mark27, mark60, template100, [
       (EN.Certificate.SharedKeys.v10764, maskMove112), (EN.Certificate.SharedKeys.v14133,
       maskMove379)]⟩,
     ⟨(blockIndex 27), (blockIndex 61), mark27, mark61, template100, [
       (EN.Certificate.SharedKeys.v10771, maskMove112), (EN.Certificate.SharedKeys.v14154,
       maskMove379)]⟩,
     ⟨(blockIndex 27), (blockIndex 62), mark27, mark62, template100, [
       (EN.Certificate.SharedKeys.v10736, maskMove113), (EN.Certificate.SharedKeys.v14061,
       maskMove379)]⟩,
     ⟨(blockIndex 27), (blockIndex 63), mark27, mark63, template100, [
       (EN.Certificate.SharedKeys.v10750, maskMove112), (EN.Certificate.SharedKeys.v14126,
       maskMove379)]⟩,
     ⟨(blockIndex 27), (blockIndex 64), mark27, mark64, template100, [
       (EN.Certificate.SharedKeys.v10743, maskMove112), (EN.Certificate.SharedKeys.v14112,
       maskMove380)]⟩,
     ⟨(blockIndex 27), (blockIndex 65), mark27, mark65, template100, [
       (EN.Certificate.SharedKeys.v10792, maskMove112), (EN.Certificate.SharedKeys.v14147,
       maskMove379)]⟩,
     ⟨(blockIndex 27), (blockIndex 66), mark27, mark66, template100, [
       (EN.Certificate.SharedKeys.v10785, maskMove112), (EN.Certificate.SharedKeys.v14140,
       maskMove379)]⟩,
     ⟨(blockIndex 27), (blockIndex 67), mark27, mark67, template101, [
       (EN.Certificate.SharedKeys.v02797, maskMove8)]⟩,
     ⟨(blockIndex 27), (blockIndex 68), mark27, mark68, template102, [
       (EN.Certificate.SharedKeys.v08807, maskMove140), (EN.Certificate.SharedKeys.v13602,
       maskMove406)]⟩,
     ⟨(blockIndex 27), (blockIndex 69), mark27, mark69, template101, [
       (EN.Certificate.SharedKeys.v02873, maskMove8)]⟩,
     ⟨(blockIndex 27), (blockIndex 70), mark27, mark70, template102, [
       (EN.Certificate.SharedKeys.v08828, maskMove140), (EN.Certificate.SharedKeys.v13614,
       maskMove406)]⟩,
     ⟨(blockIndex 27), (blockIndex 71), mark27, mark71, template101, [
       (EN.Certificate.SharedKeys.v02811, maskMove9)]⟩,
     ⟨(blockIndex 27), (blockIndex 72), mark27, mark72, template102, [
       (EN.Certificate.SharedKeys.v08814, maskMove140), (EN.Certificate.SharedKeys.v13608,
       maskMove407)]⟩,
     ⟨(blockIndex 27), (blockIndex 73), mark27, mark73, template101, [
       (EN.Certificate.SharedKeys.v02831, maskMove8)]⟩,
     ⟨(blockIndex 27), (blockIndex 74), mark27, mark74, template102, [
       (EN.Certificate.SharedKeys.v08681, maskMove140), (EN.Certificate.SharedKeys.v13501,
       maskMove406)]⟩,
     ⟨(blockIndex 27), (blockIndex 75), mark27, mark75, template101, [
       (EN.Certificate.SharedKeys.v02915, maskMove8)]⟩,
     ⟨(blockIndex 27), (blockIndex 76), mark27, mark76, template102, [
       (EN.Certificate.SharedKeys.v08730, maskMove140), (EN.Certificate.SharedKeys.v13548,
       maskMove406)]⟩,
     ⟨(blockIndex 27), (blockIndex 77), mark27, mark77, template102, [
       (EN.Certificate.SharedKeys.v08772, maskMove140), (EN.Certificate.SharedKeys.v13581,
       maskMove406)]⟩,
     ⟨(blockIndex 27), (blockIndex 78), mark27, mark78, template103, [
       (EN.Certificate.SharedKeys.v10417, maskMove143), (EN.Certificate.SharedKeys.v14687,
       maskMove411)]⟩] (by checked_rfl)

end Representatives2304

namespace Representatives2336


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 79), mark27, mark79, template103, [
      (EN.Certificate.SharedKeys.v10424, maskMove143), (EN.Certificate.SharedKeys.v14708,
      maskMove410)]⟩,
     ⟨(blockIndex 27), (blockIndex 80), mark27, mark80, template103, [
       (EN.Certificate.SharedKeys.v10431, maskMove143), (EN.Certificate.SharedKeys.v14694,
       maskMove410)]⟩,
     ⟨(blockIndex 27), (blockIndex 81), mark27, mark81, template103, [
       (EN.Certificate.SharedKeys.v10452, maskMove143), (EN.Certificate.SharedKeys.v14700,
       maskMove411)]⟩,
     ⟨(blockIndex 27), (blockIndex 82), mark27, mark82, template103, [
       (EN.Certificate.SharedKeys.v10445, maskMove143), (EN.Certificate.SharedKeys.v14693,
       maskMove411)]⟩,
     ⟨(blockIndex 27), (blockIndex 83), mark27, mark83, template103, [
       (EN.Certificate.SharedKeys.v10466, maskMove143), (EN.Certificate.SharedKeys.v14719,
       maskMove410)]⟩,
     ⟨(blockIndex 27), (blockIndex 84), mark27, mark84, template103, [
       (EN.Certificate.SharedKeys.v10473, maskMove143), (EN.Certificate.SharedKeys.v14712,
       maskMove411)]⟩,
     ⟨(blockIndex 27), (blockIndex 85), mark27, mark85, template104, [
       (EN.Certificate.SharedKeys.v10056, maskMove149), (EN.Certificate.SharedKeys.v14603,
       maskMove419)]⟩,
     ⟨(blockIndex 27), (blockIndex 86), mark27, mark86, template104, [
       (EN.Certificate.SharedKeys.v10089, maskMove149), (EN.Certificate.SharedKeys.v14620,
       maskMove418)]⟩,
     ⟨(blockIndex 27), (blockIndex 87), mark27, mark87, template104, [
       (EN.Certificate.SharedKeys.v10068, maskMove149), (EN.Certificate.SharedKeys.v14612,
       maskMove424)]⟩,
     ⟨(blockIndex 27), (blockIndex 88), mark27, mark88, template104, [
       (EN.Certificate.SharedKeys.v10061, maskMove150), (EN.Certificate.SharedKeys.v14608,
       maskMove421)]⟩,
     ⟨(blockIndex 27), (blockIndex 89), mark27, mark89, template104, [
       (EN.Certificate.SharedKeys.v10075, maskMove149), (EN.Certificate.SharedKeys.v14608,
       maskMove420)]⟩,
     ⟨(blockIndex 27), (blockIndex 90), mark27, mark90, template104, [
       (EN.Certificate.SharedKeys.v10103, maskMove149), (EN.Certificate.SharedKeys.v14632,
       maskMove419)]⟩,
     ⟨(blockIndex 27), (blockIndex 91), mark27, mark91, template104, [
       (EN.Certificate.SharedKeys.v10110, maskMove149), (EN.Certificate.SharedKeys.v14625,
       maskMove419)]⟩,
     ⟨(blockIndex 27), (blockIndex 92), mark27, mark92, template105, [
       (EN.Certificate.SharedKeys.v11260, maskMove159), (EN.Certificate.SharedKeys.v14885,
       maskMove430)]⟩,
     ⟨(blockIndex 27), (blockIndex 93), mark27, mark93, template105, [
       (EN.Certificate.SharedKeys.v11286, maskMove159), (EN.Certificate.SharedKeys.v14925,
       maskMove430)]⟩,
     ⟨(blockIndex 27), (blockIndex 94), mark27, mark94, template105, [
       (EN.Certificate.SharedKeys.v11286, maskMove160), (EN.Certificate.SharedKeys.v14918,
       maskMove430)]⟩,
     ⟨(blockIndex 27), (blockIndex 95), mark27, mark95, template105, [
       (EN.Certificate.SharedKeys.v11273, maskMove159), (EN.Certificate.SharedKeys.v14904,
       maskMove430)]⟩,
     ⟨(blockIndex 27), (blockIndex 96), mark27, mark96, template105, [
       (EN.Certificate.SharedKeys.v11266, maskMove159), (EN.Certificate.SharedKeys.v14897,
       maskMove430)]⟩,
     ⟨(blockIndex 27), (blockIndex 97), mark27, mark97, template105, [
       (EN.Certificate.SharedKeys.v11273, maskMove160), (EN.Certificate.SharedKeys.v14890,
       maskMove431)]⟩,
     ⟨(blockIndex 27), (blockIndex 98), mark27, mark98, template105, [
       (EN.Certificate.SharedKeys.v11299, maskMove159), (EN.Certificate.SharedKeys.v14953,
       maskMove430)]⟩,
     ⟨(blockIndex 27), (blockIndex 99), mark27, mark99, template105, [
       (EN.Certificate.SharedKeys.v11299, maskMove160), (EN.Certificate.SharedKeys.v14939,
       maskMove430)]⟩,
     ⟨(blockIndex 27), (blockIndex 100), mark27, mark100, template106, [
       (EN.Certificate.SharedKeys.v12591, maskMove187), (EN.Certificate.SharedKeys.v14782,
       maskMove471)]⟩,
     ⟨(blockIndex 27), (blockIndex 101), mark27, mark101, template106, [
       (EN.Certificate.SharedKeys.v12619, maskMove187), (EN.Certificate.SharedKeys.v14796,
       maskMove471)]⟩,
     ⟨(blockIndex 27), (blockIndex 102), mark27, mark102, template106, [
       (EN.Certificate.SharedKeys.v12598, maskMove187), (EN.Certificate.SharedKeys.v14697,
       maskMove471)]⟩,
     ⟨(blockIndex 27), (blockIndex 103), mark27, mark103, template106, [
       (EN.Certificate.SharedKeys.v12605, maskMove187), (EN.Certificate.SharedKeys.v14789,
       maskMove471)]⟩,
     ⟨(blockIndex 27), (blockIndex 104), mark27, mark104, template106, [
       (EN.Certificate.SharedKeys.v12630, maskMove188), (EN.Certificate.SharedKeys.v14802,
       maskMove472)]⟩,
     ⟨(blockIndex 27), (blockIndex 105), mark27, mark105, template106, [
       (EN.Certificate.SharedKeys.v12637, maskMove187), (EN.Certificate.SharedKeys.v14753,
       maskMove472)]⟩,
     ⟨(blockIndex 27), (blockIndex 106), mark27, mark106, template106, [
       (EN.Certificate.SharedKeys.v12644, maskMove187), (EN.Certificate.SharedKeys.v14814,
       maskMove471)]⟩,
     ⟨(blockIndex 27), (blockIndex 107), mark27, mark107, template107, [
       (EN.Certificate.SharedKeys.v13627, maskMove192), (EN.Certificate.SharedKeys.v15130,
       maskMove477)]⟩,
     ⟨(blockIndex 27), (blockIndex 108), mark27, mark108, template107, [
       (EN.Certificate.SharedKeys.v13634, maskMove191), (EN.Certificate.SharedKeys.v15180,
       maskMove477)]⟩,
     ⟨(blockIndex 27), (blockIndex 109), mark27, mark109, template107, [
       (EN.Certificate.SharedKeys.v13641, maskMove191), (EN.Certificate.SharedKeys.v15156,
       maskMove477)]⟩,
     ⟨(blockIndex 27), (blockIndex 110), mark27, mark110, template107, [
       (EN.Certificate.SharedKeys.v13633, maskMove192), (EN.Certificate.SharedKeys.v15135,
       maskMove479)]⟩] (by checked_rfl)

end Representatives2336

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives2368


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 111), mark27, mark111, template107, [
      (EN.Certificate.SharedKeys.v13640, maskMove192), (EN.Certificate.SharedKeys.v15142,
      maskMove477)]⟩,
     ⟨(blockIndex 27), (blockIndex 112), mark27, mark112, template107, [
       (EN.Certificate.SharedKeys.v13655, maskMove191), (EN.Certificate.SharedKeys.v15194,
       maskMove477)]⟩,
     ⟨(blockIndex 27), (blockIndex 113), mark27, mark113, template107, [
       (EN.Certificate.SharedKeys.v13654, maskMove192), (EN.Certificate.SharedKeys.v15160,
       maskMove480)]⟩,
     ⟨(blockIndex 27), (blockIndex 114), mark27, mark114, template107, [
       (EN.Certificate.SharedKeys.v13660, maskMove192), (EN.Certificate.SharedKeys.v15166,
       maskMove477)]⟩,
     ⟨(blockIndex 27), (blockIndex 115), mark27, mark115, template108, [
       (EN.Certificate.SharedKeys.v13143, maskMove203), (EN.Certificate.SharedKeys.v14958,
       maskMove487)]⟩,
     ⟨(blockIndex 27), (blockIndex 116), mark27, mark116, template108, [
       (EN.Certificate.SharedKeys.v13168, maskMove203), (EN.Certificate.SharedKeys.v14998,
       maskMove487)]⟩,
     ⟨(blockIndex 27), (blockIndex 117), mark27, mark117, template108, [
       (EN.Certificate.SharedKeys.v13149, maskMove203), (EN.Certificate.SharedKeys.v14901,
       maskMove488)]⟩,
     ⟨(blockIndex 27), (blockIndex 118), mark27, mark118, template108, [
       (EN.Certificate.SharedKeys.v13156, maskMove203), (EN.Certificate.SharedKeys.v14970,
       maskMove487)]⟩,
     ⟨(blockIndex 27), (blockIndex 119), mark27, mark119, template108, [
       (EN.Certificate.SharedKeys.v13156, maskMove204), (EN.Certificate.SharedKeys.v14895,
       maskMove487)]⟩,
     ⟨(blockIndex 27), (blockIndex 120), mark27, mark120, template108, [
       (EN.Certificate.SharedKeys.v13181, maskMove203), (EN.Certificate.SharedKeys.v15005,
       maskMove487)]⟩,
     ⟨(blockIndex 27), (blockIndex 121), mark27, mark121, template108, [
       (EN.Certificate.SharedKeys.v13181, maskMove204), (EN.Certificate.SharedKeys.v14977,
       maskMove487)]⟩,
     ⟨(blockIndex 27), (blockIndex 122), mark27, mark122, template108, [
       (EN.Certificate.SharedKeys.v13187, maskMove203), (EN.Certificate.SharedKeys.v14991,
       maskMove487)]⟩,
     ⟨(blockIndex 27), (blockIndex 123), mark27, mark123, template109, [
       (EN.Certificate.SharedKeys.v14055, maskMove209), (EN.Certificate.SharedKeys.v15292,
       maskMove493)]⟩,
     ⟨(blockIndex 27), (blockIndex 124), mark27, mark124, template109, [
       (EN.Certificate.SharedKeys.v14081, maskMove209), (EN.Certificate.SharedKeys.v15342,
       maskMove493)]⟩,
     ⟨(blockIndex 27), (blockIndex 125), mark27, mark125, template109, [
       (EN.Certificate.SharedKeys.v14081, maskMove210), (EN.Certificate.SharedKeys.v15318,
       maskMove493)]⟩,
     ⟨(blockIndex 27), (blockIndex 126), mark27, mark126, template109, [
       (EN.Certificate.SharedKeys.v14062, maskMove209), (EN.Certificate.SharedKeys.v15297,
       maskMove495)]⟩,
     ⟨(blockIndex 27), (blockIndex 127), mark27, mark127, template109, [
       (EN.Certificate.SharedKeys.v14068, maskMove209), (EN.Certificate.SharedKeys.v15304,
       maskMove493)]⟩,
     ⟨(blockIndex 27), (blockIndex 128), mark27, mark128, template109, [
       (EN.Certificate.SharedKeys.v14062, maskMove210), (EN.Certificate.SharedKeys.v15268,
       maskMove493)]⟩,
     ⟨(blockIndex 27), (blockIndex 129), mark27, mark129, template109, [
       (EN.Certificate.SharedKeys.v14100, maskMove209), (EN.Certificate.SharedKeys.v15356,
       maskMove493)]⟩,
     ⟨(blockIndex 27), (blockIndex 130), mark27, mark130, template109, [
       (EN.Certificate.SharedKeys.v14093, maskMove209), (EN.Certificate.SharedKeys.v15322,
       maskMove496)]⟩,
     ⟨(blockIndex 27), (blockIndex 131), mark27, mark131, template109, [
       (EN.Certificate.SharedKeys.v14100, maskMove210), (EN.Certificate.SharedKeys.v15328,
       maskMove493)]⟩,
     ⟨(blockIndex 27), (blockIndex 132), mark27, mark132, template110, [
       (EN.Certificate.SharedKeys.v02795, maskMove8)]⟩,
     ⟨(blockIndex 27), (blockIndex 133), mark27, mark133, template110, [
       (EN.Certificate.SharedKeys.v02871, maskMove8)]⟩,
     ⟨(blockIndex 27), (blockIndex 134), mark27, mark134, template110, [
       (EN.Certificate.SharedKeys.v02810, maskMove9)]⟩,
     ⟨(blockIndex 27), (blockIndex 135), mark27, mark135, template110, [
       (EN.Certificate.SharedKeys.v02829, maskMove8)]⟩,
     ⟨(blockIndex 27), (blockIndex 136), mark27, mark136, template110, [
       (EN.Certificate.SharedKeys.v02913, maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 28), mark28, mark28, template97, [
       (EN.Certificate.SharedKeys.v08026, maskMove82), (EN.Certificate.SharedKeys.v13322,
       maskMove351)]⟩,
     ⟨(blockIndex 28), (blockIndex 29), mark28, mark29, template97, [
       (EN.Certificate.SharedKeys.v08033, maskMove83), (EN.Certificate.SharedKeys.v13335,
       maskMove352)]⟩,
     ⟨(blockIndex 28), (blockIndex 30), mark28, mark30, template97, [
       (EN.Certificate.SharedKeys.v07934, maskMove82), (EN.Certificate.SharedKeys.v13167,
       maskMove351)]⟩,
     ⟨(blockIndex 28), (blockIndex 31), mark28, mark31, template97, [
       (EN.Certificate.SharedKeys.v07966, maskMove82), (EN.Certificate.SharedKeys.v13297,
       maskMove351)]⟩,
     ⟨(blockIndex 28), (blockIndex 32), mark28, mark32, template97, [
       (EN.Certificate.SharedKeys.v07999, maskMove83), (EN.Certificate.SharedKeys.v13257,
       maskMove352)]⟩,
     ⟨(blockIndex 28), (blockIndex 33), mark28, mark33, template97, [
       (EN.Certificate.SharedKeys.v08039, maskMove82), (EN.Certificate.SharedKeys.v13328,
       maskMove351)]⟩] (by checked_rfl)

end Representatives2368

namespace Representatives2400


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 45), mark28, mark45, template98, [
      (EN.Certificate.SharedKeys.v10225, maskMove91), (EN.Certificate.SharedKeys.v13685,
      maskMove361)]⟩,
     ⟨(blockIndex 28), (blockIndex 47), mark28, mark47, template98, [
       (EN.Certificate.SharedKeys.v10239, maskMove92), (EN.Certificate.SharedKeys.v13712,
       maskMove362)]⟩,
     ⟨(blockIndex 28), (blockIndex 48), mark28, mark48, template98, [
       (EN.Certificate.SharedKeys.v10224, maskMove96), (EN.Certificate.SharedKeys.v13632,
       maskMove362)]⟩,
     ⟨(blockIndex 28), (blockIndex 49), mark28, mark49, template98, [
       (EN.Certificate.SharedKeys.v10246, maskMove92), (EN.Certificate.SharedKeys.v13698,
       maskMove362)]⟩,
     ⟨(blockIndex 28), (blockIndex 50), mark28, mark50, template98, [
       (EN.Certificate.SharedKeys.v10231, maskMove94), (EN.Certificate.SharedKeys.v13679,
       maskMove362)]⟩,
     ⟨(blockIndex 28), (blockIndex 51), mark28, mark51, template98, [
       (EN.Certificate.SharedKeys.v10238, maskMove94), (EN.Certificate.SharedKeys.v13672,
       maskMove362)]⟩,
     ⟨(blockIndex 28), (blockIndex 52), mark28, mark52, template99, [
       (EN.Certificate.SharedKeys.v07933, maskMove108), (EN.Certificate.SharedKeys.v11363,
       maskMove375)]⟩,
     ⟨(blockIndex 28), (blockIndex 53), mark28, mark53, template99, [
       (EN.Certificate.SharedKeys.v08025, maskMove108), (EN.Certificate.SharedKeys.v11424,
       maskMove375)]⟩,
     ⟨(blockIndex 28), (blockIndex 54), mark28, mark54, template99, [
       (EN.Certificate.SharedKeys.v07895, maskMove108), (EN.Certificate.SharedKeys.v11284,
       maskMove375)]⟩,
     ⟨(blockIndex 28), (blockIndex 55), mark28, mark55, template99, [
       (EN.Certificate.SharedKeys.v07998, maskMove108), (EN.Certificate.SharedKeys.v11404,
       maskMove375)]⟩,
     ⟨(blockIndex 28), (blockIndex 56), mark28, mark56, template99, [
       (EN.Certificate.SharedKeys.v07998, maskMove109), (EN.Certificate.SharedKeys.v11369,
       maskMove376)]⟩,
     ⟨(blockIndex 28), (blockIndex 57), mark28, mark57, template99, [
       (EN.Certificate.SharedKeys.v08032, maskMove108), (EN.Certificate.SharedKeys.v11437,
       maskMove375)]⟩,
     ⟨(blockIndex 28), (blockIndex 58), mark28, mark58, template99, [
       (EN.Certificate.SharedKeys.v08032, maskMove109), (EN.Certificate.SharedKeys.v11430,
       maskMove376)]⟩,
     ⟨(blockIndex 28), (blockIndex 59), mark28, mark59, template100, [
       (EN.Certificate.SharedKeys.v10764, maskMove112), (EN.Certificate.SharedKeys.v14133,
       maskMove379)]⟩,
     ⟨(blockIndex 28), (blockIndex 60), mark28, mark60, template100, [
       (EN.Certificate.SharedKeys.v10875, maskMove113), (EN.Certificate.SharedKeys.v14245,
       maskMove379)]⟩,
     ⟨(blockIndex 28), (blockIndex 61), mark28, mark61, template100, [
       (EN.Certificate.SharedKeys.v10882, maskMove112), (EN.Certificate.SharedKeys.v14265,
       maskMove379)]⟩,
     ⟨(blockIndex 28), (blockIndex 62), mark28, mark62, template100, [
       (EN.Certificate.SharedKeys.v10763, maskMove113), (EN.Certificate.SharedKeys.v14080,
       maskMove379)]⟩,
     ⟨(blockIndex 28), (blockIndex 63), mark28, mark63, template100, [
       (EN.Certificate.SharedKeys.v10842, maskMove112), (EN.Certificate.SharedKeys.v14219,
       maskMove379)]⟩,
     ⟨(blockIndex 28), (blockIndex 64), mark28, mark64, template100, [
       (EN.Certificate.SharedKeys.v10809, maskMove113), (EN.Certificate.SharedKeys.v14139,
       maskMove380)]⟩,
     ⟨(blockIndex 28), (blockIndex 65), mark28, mark65, template100, [
       (EN.Certificate.SharedKeys.v10888, maskMove113), (EN.Certificate.SharedKeys.v14258,
       maskMove379)]⟩,
     ⟨(blockIndex 28), (blockIndex 66), mark28, mark66, template100, [
       (EN.Certificate.SharedKeys.v10881, maskMove113), (EN.Certificate.SharedKeys.v14251,
       maskMove380)]⟩,
     ⟨(blockIndex 28), (blockIndex 67), mark28, mark67, template101, [
       (EN.Certificate.SharedKeys.v02873, maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 68), mark28, mark68, template102, [
       (EN.Certificate.SharedKeys.v08828, maskMove140), (EN.Certificate.SharedKeys.v13614,
       maskMove406)]⟩,
     ⟨(blockIndex 28), (blockIndex 69), mark28, mark69, template101, [
       (EN.Certificate.SharedKeys.v03026, maskMove9)]⟩,
     ⟨(blockIndex 28), (blockIndex 70), mark28, mark70, template102, [
       (EN.Certificate.SharedKeys.v08891, maskMove140), (EN.Certificate.SharedKeys.v13620,
       maskMove407)]⟩,
     ⟨(blockIndex 28), (blockIndex 71), mark28, mark71, template101, [
       (EN.Certificate.SharedKeys.v02868, maskMove9)]⟩,
     ⟨(blockIndex 28), (blockIndex 72), mark28, mark72, template102, [
       (EN.Certificate.SharedKeys.v08856, maskMove140), (EN.Certificate.SharedKeys.v13613,
       maskMove407)]⟩,
     ⟨(blockIndex 28), (blockIndex 73), mark28, mark73, template101, [
       (EN.Certificate.SharedKeys.v02970, maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 74), mark28, mark74, template102, [
       (EN.Certificate.SharedKeys.v08702, maskMove140), (EN.Certificate.SharedKeys.v13515,
       maskMove406)]⟩,
     ⟨(blockIndex 28), (blockIndex 75), mark28, mark75, template101, [
       (EN.Certificate.SharedKeys.v03041, maskMove9)]⟩,
     ⟨(blockIndex 28), (blockIndex 76), mark28, mark76, template102, [
       (EN.Certificate.SharedKeys.v08751, maskMove140), (EN.Certificate.SharedKeys.v13562,
       maskMove406)]⟩,
     ⟨(blockIndex 28), (blockIndex 77), mark28, mark77, template102, [
       (EN.Certificate.SharedKeys.v08793, maskMove140), (EN.Certificate.SharedKeys.v13595,
       maskMove406)]⟩] (by checked_rfl)

end Representatives2400

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives2432


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 78), mark28, mark78, template103, [
      (EN.Certificate.SharedKeys.v10424, maskMove143), (EN.Certificate.SharedKeys.v14708,
      maskMove410)]⟩,
     ⟨(blockIndex 28), (blockIndex 79), mark28, mark79, template103, [
       (EN.Certificate.SharedKeys.v10480, maskMove143), (EN.Certificate.SharedKeys.v14832,
       maskMove410)]⟩,
     ⟨(blockIndex 28), (blockIndex 80), mark28, mark80, template103, [
       (EN.Certificate.SharedKeys.v10487, maskMove143), (EN.Certificate.SharedKeys.v14740,
       maskMove410)]⟩,
     ⟨(blockIndex 28), (blockIndex 81), mark28, mark81, template103, [
       (EN.Certificate.SharedKeys.v10508, maskMove143), (EN.Certificate.SharedKeys.v14799,
       maskMove411)]⟩,
     ⟨(blockIndex 28), (blockIndex 82), mark28, mark82, template103, [
       (EN.Certificate.SharedKeys.v10501, maskMove143), (EN.Certificate.SharedKeys.v14750,
       maskMove411)]⟩,
     ⟨(blockIndex 28), (blockIndex 83), mark28, mark83, template103, [
       (EN.Certificate.SharedKeys.v10522, maskMove143), (EN.Certificate.SharedKeys.v14850,
       maskMove410)]⟩,
     ⟨(blockIndex 28), (blockIndex 84), mark28, mark84, template103, [
       (EN.Certificate.SharedKeys.v10529, maskMove143), (EN.Certificate.SharedKeys.v14843,
       maskMove410)]⟩,
     ⟨(blockIndex 28), (blockIndex 85), mark28, mark85, template104, [
       (EN.Certificate.SharedKeys.v10089, maskMove149), (EN.Certificate.SharedKeys.v14620,
       maskMove418)]⟩,
     ⟨(blockIndex 28), (blockIndex 86), mark28, mark86, template104, [
       (EN.Certificate.SharedKeys.v10183, maskMove149), (EN.Certificate.SharedKeys.v14636,
       maskMove424)]⟩,
     ⟨(blockIndex 28), (blockIndex 87), mark28, mark87, template104, [
       (EN.Certificate.SharedKeys.v10129, maskMove149), (EN.Certificate.SharedKeys.v14617,
       maskMove424)]⟩,
     ⟨(blockIndex 28), (blockIndex 88), mark28, mark88, template104, [
       (EN.Certificate.SharedKeys.v10102, maskMove150), (EN.Certificate.SharedKeys.v14631,
       maskMove421)]⟩,
     ⟨(blockIndex 28), (blockIndex 89), mark28, mark89, template104, [
       (EN.Certificate.SharedKeys.v10155, maskMove149), (EN.Certificate.SharedKeys.v14624,
       maskMove422)]⟩,
     ⟨(blockIndex 28), (blockIndex 90), mark28, mark90, template104, [
       (EN.Certificate.SharedKeys.v10195, maskMove150), (EN.Certificate.SharedKeys.v14640,
       maskMove426)]⟩,
     ⟨(blockIndex 28), (blockIndex 91), mark28, mark91, template104, [
       (EN.Certificate.SharedKeys.v10202, maskMove149), (EN.Certificate.SharedKeys.v14647,
       maskMove420)]⟩,
     ⟨(blockIndex 28), (blockIndex 92), mark28, mark92, template105, [
       (EN.Certificate.SharedKeys.v11286, maskMove159), (EN.Certificate.SharedKeys.v14925,
       maskMove430)]⟩,
     ⟨(blockIndex 28), (blockIndex 93), mark28, mark93, template105, [
       (EN.Certificate.SharedKeys.v11426, maskMove159), (EN.Certificate.SharedKeys.v15074,
       maskMove430)]⟩,
     ⟨(blockIndex 28), (blockIndex 94), mark28, mark94, template105, [
       (EN.Certificate.SharedKeys.v11432, maskMove159), (EN.Certificate.SharedKeys.v15055,
       maskMove430)]⟩,
     ⟨(blockIndex 28), (blockIndex 95), mark28, mark95, template105, [
       (EN.Certificate.SharedKeys.v11365, maskMove159), (EN.Certificate.SharedKeys.v14999,
       maskMove431)]⟩,
     ⟨(blockIndex 28), (blockIndex 96), mark28, mark96, template105, [
       (EN.Certificate.SharedKeys.v11325, maskMove159), (EN.Certificate.SharedKeys.v14986,
       maskMove430)]⟩,
     ⟨(blockIndex 28), (blockIndex 97), mark28, mark97, template105, [
       (EN.Certificate.SharedKeys.v11372, maskMove160), (EN.Certificate.SharedKeys.v14938,
       maskMove431)]⟩,
     ⟨(blockIndex 28), (blockIndex 98), mark28, mark98, template105, [
       (EN.Certificate.SharedKeys.v11446, maskMove159), (EN.Certificate.SharedKeys.v15100,
       maskMove430)]⟩,
     ⟨(blockIndex 28), (blockIndex 99), mark28, mark99, template105, [
       (EN.Certificate.SharedKeys.v11453, maskMove159), (EN.Certificate.SharedKeys.v15086,
       maskMove431)]⟩,
     ⟨(blockIndex 28), (blockIndex 100), mark28, mark100, template106, [
       (EN.Certificate.SharedKeys.v12619, maskMove187), (EN.Certificate.SharedKeys.v14796,
       maskMove471)]⟩,
     ⟨(blockIndex 28), (blockIndex 101), mark28, mark101, template106, [
       (EN.Certificate.SharedKeys.v12674, maskMove188), (EN.Certificate.SharedKeys.v14827,
       maskMove472)]⟩,
     ⟨(blockIndex 28), (blockIndex 102), mark28, mark102, template106, [
       (EN.Certificate.SharedKeys.v12653, maskMove188), (EN.Certificate.SharedKeys.v14703,
       maskMove472)]⟩,
     ⟨(blockIndex 28), (blockIndex 103), mark28, mark103, template106, [
       (EN.Certificate.SharedKeys.v12687, maskMove188), (EN.Certificate.SharedKeys.v14834,
       maskMove472)]⟩,
     ⟨(blockIndex 28), (blockIndex 104), mark28, mark104, template106, [
       (EN.Certificate.SharedKeys.v12603, maskMove188), (EN.Certificate.SharedKeys.v14788,
       maskMove472)]⟩,
     ⟨(blockIndex 28), (blockIndex 105), mark28, mark105, template106, [
       (EN.Certificate.SharedKeys.v12681, maskMove188), (EN.Certificate.SharedKeys.v14735,
       maskMove472)]⟩,
     ⟨(blockIndex 28), (blockIndex 106), mark28, mark106, template106, [
       (EN.Certificate.SharedKeys.v12692, maskMove188), (EN.Certificate.SharedKeys.v14852,
       maskMove472)]⟩,
     ⟨(blockIndex 28), (blockIndex 107), mark28, mark107, template107, [
       (EN.Certificate.SharedKeys.v13634, maskMove191), (EN.Certificate.SharedKeys.v15180,
       maskMove477)]⟩,
     ⟨(blockIndex 28), (blockIndex 108), mark28, mark108, template107, [
       (EN.Certificate.SharedKeys.v13667, maskMove191), (EN.Certificate.SharedKeys.v15242,
       maskMove479)]⟩,
     ⟨(blockIndex 28), (blockIndex 109), mark28, mark109, template107, [
       (EN.Certificate.SharedKeys.v13674, maskMove191), (EN.Certificate.SharedKeys.v15180,
       maskMove478)]⟩] (by checked_rfl)

end Representatives2432

namespace Representatives2464


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 110), mark28, mark110, template107, [
      (EN.Certificate.SharedKeys.v13686, maskMove192), (EN.Certificate.SharedKeys.v15179,
      maskMove479)]⟩,
     ⟨(blockIndex 28), (blockIndex 111), mark28, mark111, template107, [
       (EN.Certificate.SharedKeys.v13693, maskMove191), (EN.Certificate.SharedKeys.v15223,
       maskMove477)]⟩,
     ⟨(blockIndex 28), (blockIndex 112), mark28, mark112, template107, [
       (EN.Certificate.SharedKeys.v13707, maskMove191), (EN.Certificate.SharedKeys.v15247,
       maskMove479)]⟩,
     ⟨(blockIndex 28), (blockIndex 113), mark28, mark113, template107, [
       (EN.Certificate.SharedKeys.v13714, maskMove191), (EN.Certificate.SharedKeys.v15179,
       maskMove480)]⟩,
     ⟨(blockIndex 28), (blockIndex 114), mark28, mark114, template107, [
       (EN.Certificate.SharedKeys.v13721, maskMove191), (EN.Certificate.SharedKeys.v15223,
       maskMove478)]⟩,
     ⟨(blockIndex 28), (blockIndex 115), mark28, mark115, template108, [
       (EN.Certificate.SharedKeys.v13168, maskMove203), (EN.Certificate.SharedKeys.v14998,
       maskMove487)]⟩,
     ⟨(blockIndex 28), (blockIndex 116), mark28, mark116, template108, [
       (EN.Certificate.SharedKeys.v13323, maskMove203), (EN.Certificate.SharedKeys.v15071,
       maskMove488)]⟩,
     ⟨(blockIndex 28), (blockIndex 117), mark28, mark117, template108, [
       (EN.Certificate.SharedKeys.v13212, maskMove203), (EN.Certificate.SharedKeys.v14922,
       maskMove488)]⟩,
     ⟨(blockIndex 28), (blockIndex 118), mark28, mark118, template108, [
       (EN.Certificate.SharedKeys.v13258, maskMove203), (EN.Certificate.SharedKeys.v15028,
       maskMove488)]⟩,
     ⟨(blockIndex 28), (blockIndex 119), mark28, mark119, template108, [
       (EN.Certificate.SharedKeys.v13258, maskMove204), (EN.Certificate.SharedKeys.v14937,
       maskMove487)]⟩,
     ⟨(blockIndex 28), (blockIndex 120), mark28, mark120, template108, [
       (EN.Certificate.SharedKeys.v13336, maskMove203), (EN.Certificate.SharedKeys.v15078,
       maskMove488)]⟩,
     ⟨(blockIndex 28), (blockIndex 121), mark28, mark121, template108, [
       (EN.Certificate.SharedKeys.v13336, maskMove204), (EN.Certificate.SharedKeys.v15052,
       maskMove488)]⟩,
     ⟨(blockIndex 28), (blockIndex 122), mark28, mark122, template108, [
       (EN.Certificate.SharedKeys.v13342, maskMove203), (EN.Certificate.SharedKeys.v15090,
       maskMove488)]⟩,
     ⟨(blockIndex 28), (blockIndex 123), mark28, mark123, template109, [
       (EN.Certificate.SharedKeys.v14081, maskMove209), (EN.Certificate.SharedKeys.v15342,
       maskMove493)]⟩,
     ⟨(blockIndex 28), (blockIndex 124), mark28, mark124, template109, [
       (EN.Certificate.SharedKeys.v14246, maskMove209), (EN.Certificate.SharedKeys.v15404,
       maskMove495)]⟩,
     ⟨(blockIndex 28), (blockIndex 125), mark28, mark125, template109, [
       (EN.Certificate.SharedKeys.v14252, maskMove209), (EN.Certificate.SharedKeys.v15342,
       maskMove494)]⟩,
     ⟨(blockIndex 28), (blockIndex 126), mark28, mark126, template109, [
       (EN.Certificate.SharedKeys.v14134, maskMove209), (EN.Certificate.SharedKeys.v15341,
       maskMove495)]⟩,
     ⟨(blockIndex 28), (blockIndex 127), mark28, mark127, template109, [
       (EN.Certificate.SharedKeys.v14188, maskMove209), (EN.Certificate.SharedKeys.v15385,
       maskMove493)]⟩,
     ⟨(blockIndex 28), (blockIndex 128), mark28, mark128, template109, [
       (EN.Certificate.SharedKeys.v14141, maskMove210), (EN.Certificate.SharedKeys.v15280,
       maskMove495)]⟩,
     ⟨(blockIndex 28), (blockIndex 129), mark28, mark129, template109, [
       (EN.Certificate.SharedKeys.v14273, maskMove209), (EN.Certificate.SharedKeys.v15409,
       maskMove495)]⟩,
     ⟨(blockIndex 28), (blockIndex 130), mark28, mark130, template109, [
       (EN.Certificate.SharedKeys.v14266, maskMove209), (EN.Certificate.SharedKeys.v15341,
       maskMove496)]⟩,
     ⟨(blockIndex 28), (blockIndex 131), mark28, mark131, template109, [
       (EN.Certificate.SharedKeys.v14280, maskMove209), (EN.Certificate.SharedKeys.v15385,
       maskMove494)]⟩,
     ⟨(blockIndex 28), (blockIndex 132), mark28, mark132, template110, [
       (EN.Certificate.SharedKeys.v02871, maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 133), mark28, mark133, template110, [
       (EN.Certificate.SharedKeys.v03025, maskMove9)]⟩,
     ⟨(blockIndex 28), (blockIndex 134), mark28, mark134, template110, [
       (EN.Certificate.SharedKeys.v02867, maskMove9)]⟩,
     ⟨(blockIndex 28), (blockIndex 135), mark28, mark135, template110, [
       (EN.Certificate.SharedKeys.v02968, maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 136), mark28, mark136, template110, [
       (EN.Certificate.SharedKeys.v03040, maskMove9)]⟩,
     ⟨(blockIndex 29), (blockIndex 29), mark29, mark29, template97, [
       (EN.Certificate.SharedKeys.v08052, maskMove82), (EN.Certificate.SharedKeys.v13373,
       maskMove351)]⟩,
     ⟨(blockIndex 29), (blockIndex 30), mark29, mark30, template97, [
       (EN.Certificate.SharedKeys.v07941, maskMove82), (EN.Certificate.SharedKeys.v13180,
       maskMove351)]⟩,
     ⟨(blockIndex 29), (blockIndex 31), mark29, mark31, template97, [
       (EN.Certificate.SharedKeys.v07973, maskMove82), (EN.Certificate.SharedKeys.v13310,
       maskMove351)]⟩,
     ⟨(blockIndex 29), (blockIndex 32), mark29, mark32, template97, [
       (EN.Certificate.SharedKeys.v08013, maskMove83), (EN.Certificate.SharedKeys.v13278,
       maskMove352)]⟩,
     ⟨(blockIndex 29), (blockIndex 33), mark29, mark33, template97, [
       (EN.Certificate.SharedKeys.v08059, maskMove82), (EN.Certificate.SharedKeys.v13354,
       maskMove351)]⟩] (by checked_rfl)

end Representatives2464

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives2496


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 47), mark29, mark47, template98, [
      (EN.Certificate.SharedKeys.v10258, maskMove91), (EN.Certificate.SharedKeys.v13812,
      maskMove361)]⟩,
     ⟨(blockIndex 29), (blockIndex 48), mark29, mark48, template98, [
       (EN.Certificate.SharedKeys.v10244, maskMove96), (EN.Certificate.SharedKeys.v13653,
       maskMove362)]⟩,
     ⟨(blockIndex 29), (blockIndex 49), mark29, mark49, template98, [
       (EN.Certificate.SharedKeys.v10269, maskMove93), (EN.Certificate.SharedKeys.v13792,
       maskMove361)]⟩,
     ⟨(blockIndex 29), (blockIndex 50), mark29, mark50, template98, [
       (EN.Certificate.SharedKeys.v10263, maskMove94), (EN.Certificate.SharedKeys.v13785,
       maskMove362)]⟩,
     ⟨(blockIndex 29), (blockIndex 51), mark29, mark51, template98, [
       (EN.Certificate.SharedKeys.v10270, maskMove92), (EN.Certificate.SharedKeys.v13752,
       maskMove362)]⟩,
     ⟨(blockIndex 29), (blockIndex 52), mark29, mark52, template99, [
       (EN.Certificate.SharedKeys.v07946, maskMove108), (EN.Certificate.SharedKeys.v11384,
       maskMove375)]⟩,
     ⟨(blockIndex 29), (blockIndex 53), mark29, mark53, template99, [
       (EN.Certificate.SharedKeys.v08038, maskMove108), (EN.Certificate.SharedKeys.v11444,
       maskMove375)]⟩,
     ⟨(blockIndex 29), (blockIndex 54), mark29, mark54, template99, [
       (EN.Certificate.SharedKeys.v07908, maskMove108), (EN.Certificate.SharedKeys.v11297,
       maskMove375)]⟩,
     ⟨(blockIndex 29), (blockIndex 55), mark29, mark55, template99, [
       (EN.Certificate.SharedKeys.v08019, maskMove108), (EN.Certificate.SharedKeys.v11417,
       maskMove375)]⟩,
     ⟨(blockIndex 29), (blockIndex 56), mark29, mark56, template99, [
       (EN.Certificate.SharedKeys.v08019, maskMove109), (EN.Certificate.SharedKeys.v11390,
       maskMove376)]⟩,
     ⟨(blockIndex 29), (blockIndex 57), mark29, mark57, template99, [
       (EN.Certificate.SharedKeys.v08058, maskMove108), (EN.Certificate.SharedKeys.v11464,
       maskMove375)]⟩,
     ⟨(blockIndex 29), (blockIndex 58), mark29, mark58, template99, [
       (EN.Certificate.SharedKeys.v08058, maskMove109), (EN.Certificate.SharedKeys.v11450,
       maskMove376)]⟩,
     ⟨(blockIndex 29), (blockIndex 59), mark29, mark59, template100, [
       (EN.Certificate.SharedKeys.v10778, maskMove112), (EN.Certificate.SharedKeys.v14161,
       maskMove379)]⟩,
     ⟨(blockIndex 29), (blockIndex 60), mark29, mark60, template100, [
       (EN.Certificate.SharedKeys.v10889, maskMove112), (EN.Certificate.SharedKeys.v14272,
       maskMove379)]⟩,
     ⟨(blockIndex 29), (blockIndex 61), mark29, mark61, template100, [
       (EN.Certificate.SharedKeys.v10903, maskMove112), (EN.Certificate.SharedKeys.v14311,
       maskMove379)]⟩,
     ⟨(blockIndex 29), (blockIndex 62), mark29, mark62, template100, [
       (EN.Certificate.SharedKeys.v10791, maskMove113), (EN.Certificate.SharedKeys.v14099,
       maskMove379)]⟩,
     ⟨(blockIndex 29), (blockIndex 63), mark29, mark63, template100, [
       (EN.Certificate.SharedKeys.v10856, maskMove112), (EN.Certificate.SharedKeys.v14238,
       maskMove379)]⟩,
     ⟨(blockIndex 29), (blockIndex 64), mark29, mark64, template100, [
       (EN.Certificate.SharedKeys.v10823, maskMove112), (EN.Certificate.SharedKeys.v14167,
       maskMove380)]⟩,
     ⟨(blockIndex 29), (blockIndex 65), mark29, mark65, template100, [
       (EN.Certificate.SharedKeys.v10927, maskMove113), (EN.Certificate.SharedKeys.v14298,
       maskMove379)]⟩,
     ⟨(blockIndex 29), (blockIndex 66), mark29, mark66, template100, [
       (EN.Certificate.SharedKeys.v10914, maskMove113), (EN.Certificate.SharedKeys.v14278,
       maskMove380)]⟩,
     ⟨(blockIndex 29), (blockIndex 67), mark29, mark67, template101, [
       (EN.Certificate.SharedKeys.v02894, maskMove8)]⟩,
     ⟨(blockIndex 29), (blockIndex 68), mark29, mark68, template102, [
       (EN.Certificate.SharedKeys.v08835, maskMove140), (EN.Certificate.SharedKeys.v13554,
       maskMove407)]⟩,
     ⟨(blockIndex 29), (blockIndex 69), mark29, mark69, template101, [
       (EN.Certificate.SharedKeys.v03046, maskMove8)]⟩,
     ⟨(blockIndex 29), (blockIndex 70), mark29, mark70, template102, [
       (EN.Certificate.SharedKeys.v08898, maskMove140), (EN.Certificate.SharedKeys.v13561,
       maskMove407)]⟩,
     ⟨(blockIndex 29), (blockIndex 71), mark29, mark71, template101, [
       (EN.Certificate.SharedKeys.v02910, maskMove9)]⟩,
     ⟨(blockIndex 29), (blockIndex 72), mark29, mark72, template102, [
       (EN.Certificate.SharedKeys.v08863, maskMove140), (EN.Certificate.SharedKeys.v13547,
       maskMove407)]⟩,
     ⟨(blockIndex 29), (blockIndex 73), mark29, mark73, template101, [
       (EN.Certificate.SharedKeys.v02991, maskMove8)]⟩,
     ⟨(blockIndex 29), (blockIndex 74), mark29, mark74, template102, [
       (EN.Certificate.SharedKeys.v08709, maskMove140), (EN.Certificate.SharedKeys.v13487,
       maskMove406)]⟩,
     ⟨(blockIndex 29), (blockIndex 75), mark29, mark75, template101, [
       (EN.Certificate.SharedKeys.v03081, maskMove9)]⟩,
     ⟨(blockIndex 29), (blockIndex 76), mark29, mark76, template102, [
       (EN.Certificate.SharedKeys.v08758, maskMove140), (EN.Certificate.SharedKeys.v13535,
       maskMove407)]⟩,
     ⟨(blockIndex 29), (blockIndex 77), mark29, mark77, template102, [
       (EN.Certificate.SharedKeys.v08800, maskMove140), (EN.Certificate.SharedKeys.v13540,
       maskMove407)]⟩,
     ⟨(blockIndex 29), (blockIndex 78), mark29, mark78, template103, [
       (EN.Certificate.SharedKeys.v10438, maskMove143), (EN.Certificate.SharedKeys.v14701,
       maskMove410)]⟩] (by checked_rfl)

end Representatives2496

namespace Representatives2528


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 79), mark29, mark79, template103, [
      (EN.Certificate.SharedKeys.v10494, maskMove143), (EN.Certificate.SharedKeys.v14793,
      maskMove410)]⟩,
     ⟨(blockIndex 29), (blockIndex 80), mark29, mark80, template103, [
       (EN.Certificate.SharedKeys.v10543, maskMove143), (EN.Certificate.SharedKeys.v14733,
       maskMove410)]⟩,
     ⟨(blockIndex 29), (blockIndex 81), mark29, mark81, template103, [
       (EN.Certificate.SharedKeys.v10599, maskMove143), (EN.Certificate.SharedKeys.v14804,
       maskMove411)]⟩,
     ⟨(blockIndex 29), (blockIndex 82), mark29, mark82, template103, [
       (EN.Certificate.SharedKeys.v10592, maskMove143), (EN.Certificate.SharedKeys.v14757,
       maskMove411)]⟩,
     ⟨(blockIndex 29), (blockIndex 83), mark29, mark83, template103, [
       (EN.Certificate.SharedKeys.v10613, maskMove143), (EN.Certificate.SharedKeys.v14818,
       maskMove410)]⟩,
     ⟨(blockIndex 29), (blockIndex 84), mark29, mark84, template103, [
       (EN.Certificate.SharedKeys.v10620, maskMove143), (EN.Certificate.SharedKeys.v14811,
       maskMove410)]⟩,
     ⟨(blockIndex 29), (blockIndex 85), mark29, mark85, template104, [
       (EN.Certificate.SharedKeys.v10096, maskMove149), (EN.Certificate.SharedKeys.v14620,
       maskMove419)]⟩,
     ⟨(blockIndex 29), (blockIndex 86), mark29, mark86, template104, [
       (EN.Certificate.SharedKeys.v10190, maskMove149), (EN.Certificate.SharedKeys.v14642,
       maskMove419)]⟩,
     ⟨(blockIndex 29), (blockIndex 87), mark29, mark87, template104, [
       (EN.Certificate.SharedKeys.v10136, maskMove149), (EN.Certificate.SharedKeys.v14628,
       maskMove426)]⟩,
     ⟨(blockIndex 29), (blockIndex 88), mark29, mark88, template104, [
       (EN.Certificate.SharedKeys.v10109, maskMove150), (EN.Certificate.SharedKeys.v14624,
       maskMove423)]⟩,
     ⟨(blockIndex 29), (blockIndex 89), mark29, mark89, template104, [
       (EN.Certificate.SharedKeys.v10162, maskMove149), (EN.Certificate.SharedKeys.v14631,
       maskMove420)]⟩,
     ⟨(blockIndex 29), (blockIndex 90), mark29, mark90, template104, [
       (EN.Certificate.SharedKeys.v10201, maskMove150), (EN.Certificate.SharedKeys.v14646,
       maskMove425)]⟩,
     ⟨(blockIndex 29), (blockIndex 91), mark29, mark91, template104, [
       (EN.Certificate.SharedKeys.v10214, maskMove150), (EN.Certificate.SharedKeys.v14647,
       maskMove421)]⟩,
     ⟨(blockIndex 29), (blockIndex 92), mark29, mark92, template105, [
       (EN.Certificate.SharedKeys.v11292, maskMove159), (EN.Certificate.SharedKeys.v14932,
       maskMove430)]⟩,
     ⟨(blockIndex 29), (blockIndex 93), mark29, mark93, template105, [
       (EN.Certificate.SharedKeys.v11439, maskMove159), (EN.Certificate.SharedKeys.v15081,
       maskMove430)]⟩,
     ⟨(blockIndex 29), (blockIndex 94), mark29, mark94, template105, [
       (EN.Certificate.SharedKeys.v11439, maskMove160), (EN.Certificate.SharedKeys.v15062,
       maskMove430)]⟩,
     ⟨(blockIndex 29), (blockIndex 95), mark29, mark95, template105, [
       (EN.Certificate.SharedKeys.v11379, maskMove159), (EN.Certificate.SharedKeys.v15006,
       maskMove431)]⟩,
     ⟨(blockIndex 29), (blockIndex 96), mark29, mark96, template105, [
       (EN.Certificate.SharedKeys.v11331, maskMove159), (EN.Certificate.SharedKeys.v14993,
       maskMove430)]⟩,
     ⟨(blockIndex 29), (blockIndex 97), mark29, mark97, template105, [
       (EN.Certificate.SharedKeys.v11379, maskMove160), (EN.Certificate.SharedKeys.v14945,
       maskMove431)]⟩,
     ⟨(blockIndex 29), (blockIndex 98), mark29, mark98, template105, [
       (EN.Certificate.SharedKeys.v11466, maskMove159), (EN.Certificate.SharedKeys.v15119,
       maskMove430)]⟩,
     ⟨(blockIndex 29), (blockIndex 99), mark29, mark99, template105, [
       (EN.Certificate.SharedKeys.v11466, maskMove160), (EN.Certificate.SharedKeys.v15092,
       maskMove431)]⟩,
     ⟨(blockIndex 29), (blockIndex 100), mark29, mark100, template106, [
       (EN.Certificate.SharedKeys.v12626, maskMove187), (EN.Certificate.SharedKeys.v14821,
       maskMove471)]⟩,
     ⟨(blockIndex 29), (blockIndex 101), mark29, mark101, template106, [
       (EN.Certificate.SharedKeys.v12706, maskMove188), (EN.Certificate.SharedKeys.v14845,
       maskMove472)]⟩,
     ⟨(blockIndex 29), (blockIndex 102), mark29, mark102, template106, [
       (EN.Certificate.SharedKeys.v12669, maskMove187), (EN.Certificate.SharedKeys.v14714,
       maskMove472)]⟩,
     ⟨(blockIndex 29), (blockIndex 103), mark29, mark103, template106, [
       (EN.Certificate.SharedKeys.v12694, maskMove187), (EN.Certificate.SharedKeys.v14853,
       maskMove471)]⟩,
     ⟨(blockIndex 29), (blockIndex 104), mark29, mark104, template106, [
       (EN.Certificate.SharedKeys.v12642, maskMove188), (EN.Certificate.SharedKeys.v14813,
       maskMove472)]⟩,
     ⟨(blockIndex 29), (blockIndex 105), mark29, mark105, template106, [
       (EN.Certificate.SharedKeys.v12731, maskMove188), (EN.Certificate.SharedKeys.v14767,
       maskMove472)]⟩,
     ⟨(blockIndex 29), (blockIndex 106), mark29, mark106, template106, [
       (EN.Certificate.SharedKeys.v12744, maskMove188), (EN.Certificate.SharedKeys.v14877,
       maskMove472)]⟩,
     ⟨(blockIndex 29), (blockIndex 107), mark29, mark107, template107, [
       (EN.Certificate.SharedKeys.v13648, maskMove191), (EN.Certificate.SharedKeys.v15187,
       maskMove477)]⟩,
     ⟨(blockIndex 29), (blockIndex 108), mark29, mark108, template107, [
       (EN.Certificate.SharedKeys.v13681, maskMove191), (EN.Certificate.SharedKeys.v15248,
       maskMove477)]⟩,
     ⟨(blockIndex 29), (blockIndex 109), mark29, mark109, template107, [
       (EN.Certificate.SharedKeys.v13735, maskMove191), (EN.Certificate.SharedKeys.v15187,
       maskMove478)]⟩,
     ⟨(blockIndex 29), (blockIndex 110), mark29, mark110, template107, [
       (EN.Certificate.SharedKeys.v13699, maskMove192), (EN.Certificate.SharedKeys.v15193,
       maskMove479)]⟩] (by checked_rfl)

end Representatives2528

end EN.Certificate.ReplayFlagActions.Block338
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives2560


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 111), mark29, mark111, template107, [
      (EN.Certificate.SharedKeys.v13746, maskMove192), (EN.Certificate.SharedKeys.v15230,
      maskMove477)]⟩,
     ⟨(blockIndex 29), (blockIndex 112), mark29, mark112, template107, [
       (EN.Certificate.SharedKeys.v13787, maskMove191), (EN.Certificate.SharedKeys.v15258,
       maskMove479)]⟩,
     ⟨(blockIndex 29), (blockIndex 113), mark29, mark113, template107, [
       (EN.Certificate.SharedKeys.v13794, maskMove191), (EN.Certificate.SharedKeys.v15193,
       maskMove480)]⟩,
     ⟨(blockIndex 29), (blockIndex 114), mark29, mark114, template107, [
       (EN.Certificate.SharedKeys.v13801, maskMove191), (EN.Certificate.SharedKeys.v15230,
       maskMove478)]⟩,
     ⟨(blockIndex 29), (blockIndex 115), mark29, mark115, template108, [
       (EN.Certificate.SharedKeys.v13174, maskMove203), (EN.Certificate.SharedKeys.v15012,
       maskMove487)]⟩,
     ⟨(blockIndex 29), (blockIndex 116), mark29, mark116, template108, [
       (EN.Certificate.SharedKeys.v13329, maskMove203), (EN.Certificate.SharedKeys.v15097,
       maskMove488)]⟩,
     ⟨(blockIndex 29), (blockIndex 117), mark29, mark117, template108, [
       (EN.Certificate.SharedKeys.v13218, maskMove203), (EN.Certificate.SharedKeys.v14950,
       maskMove488)]⟩,
     ⟨(blockIndex 29), (blockIndex 118), mark29, mark118, template108, [
       (EN.Certificate.SharedKeys.v13265, maskMove203), (EN.Certificate.SharedKeys.v15042,
       maskMove488)]⟩,
     ⟨(blockIndex 29), (blockIndex 119), mark29, mark119, template108, [
       (EN.Certificate.SharedKeys.v13265, maskMove204), (EN.Certificate.SharedKeys.v14951,
       maskMove487)]⟩,
     ⟨(blockIndex 29), (blockIndex 120), mark29, mark120, template108, [
       (EN.Certificate.SharedKeys.v13355, maskMove203), (EN.Certificate.SharedKeys.v15116,
       maskMove488)]⟩,
     ⟨(blockIndex 29), (blockIndex 121), mark29, mark121, template108, [
       (EN.Certificate.SharedKeys.v13355, maskMove204), (EN.Certificate.SharedKeys.v15066,
       maskMove488)]⟩,
     ⟨(blockIndex 29), (blockIndex 122), mark29, mark122, template108, [
       (EN.Certificate.SharedKeys.v13361, maskMove203), (EN.Certificate.SharedKeys.v15117,
       maskMove487)]⟩,
     ⟨(blockIndex 29), (blockIndex 123), mark29, mark123, template109, [
       (EN.Certificate.SharedKeys.v14087, maskMove209), (EN.Certificate.SharedKeys.v15349,
       maskMove493)]⟩,
     ⟨(blockIndex 29), (blockIndex 124), mark29, mark124, template109, [
       (EN.Certificate.SharedKeys.v14259, maskMove209), (EN.Certificate.SharedKeys.v15410,
       maskMove493)]⟩,
     ⟨(blockIndex 29), (blockIndex 125), mark29, mark125, template109, [
       (EN.Certificate.SharedKeys.v14259, maskMove210), (EN.Certificate.SharedKeys.v15349,
       maskMove494)]⟩,
     ⟨(blockIndex 29), (blockIndex 126), mark29, mark126, template109, [
       (EN.Certificate.SharedKeys.v14148, maskMove209), (EN.Certificate.SharedKeys.v15355,
       maskMove495)]⟩,
     ⟨(blockIndex 29), (blockIndex 127), mark29, mark127, template109, [
       (EN.Certificate.SharedKeys.v14194, maskMove209), (EN.Certificate.SharedKeys.v15392,
       maskMove493)]⟩,
     ⟨(blockIndex 29), (blockIndex 128), mark29, mark128, template109, [
       (EN.Certificate.SharedKeys.v14148, maskMove210), (EN.Certificate.SharedKeys.v15286,
       maskMove493)]⟩,
     ⟨(blockIndex 29), (blockIndex 129), mark29, mark129, template109, [
       (EN.Certificate.SharedKeys.v14299, maskMove209), (EN.Certificate.SharedKeys.v15420,
       maskMove495)]⟩,
     ⟨(blockIndex 29), (blockIndex 130), mark29, mark130, template109, [
       (EN.Certificate.SharedKeys.v14292, maskMove209), (EN.Certificate.SharedKeys.v15355,
       maskMove496)]⟩,
     ⟨(blockIndex 29), (blockIndex 131), mark29, mark131, template109, [
       (EN.Certificate.SharedKeys.v14299, maskMove210), (EN.Certificate.SharedKeys.v15392,
       maskMove494)]⟩,
     ⟨(blockIndex 29), (blockIndex 132), mark29, mark132, template110, [
       (EN.Certificate.SharedKeys.v02892, maskMove8)]⟩,
     ⟨(blockIndex 29), (blockIndex 133), mark29, mark133, template110, [
       (EN.Certificate.SharedKeys.v03044, maskMove8)]⟩,
     ⟨(blockIndex 29), (blockIndex 134), mark29, mark134, template110, [
       (EN.Certificate.SharedKeys.v02909, maskMove9)]⟩,
     ⟨(blockIndex 29), (blockIndex 135), mark29, mark135, template110, [
       (EN.Certificate.SharedKeys.v02989, maskMove8)]⟩,
     ⟨(blockIndex 29), (blockIndex 136), mark29, mark136, template110, [
       (EN.Certificate.SharedKeys.v03080, maskMove9)]⟩,
     ⟨(blockIndex 30), (blockIndex 30), mark30, mark30, template97, [
       (EN.Certificate.SharedKeys.v07915, maskMove82), (EN.Certificate.SharedKeys.v13142,
       maskMove351)]⟩,
     ⟨(blockIndex 30), (blockIndex 31), mark30, mark31, template97, [
       (EN.Certificate.SharedKeys.v07921, maskMove82), (EN.Certificate.SharedKeys.v13161,
       maskMove351)]⟩,
     ⟨(blockIndex 30), (blockIndex 32), mark30, mark32, template97, [
       (EN.Certificate.SharedKeys.v07928, maskMove83), (EN.Certificate.SharedKeys.v13155,
       maskMove352)]⟩,
     ⟨(blockIndex 30), (blockIndex 33), mark30, mark33, template97, [
       (EN.Certificate.SharedKeys.v07947, maskMove82), (EN.Certificate.SharedKeys.v13173,
       maskMove351)]⟩,
     ⟨(blockIndex 30), (blockIndex 48), mark30, mark48, template98, [
       (EN.Certificate.SharedKeys.v10219, maskMove95), (EN.Certificate.SharedKeys.v13626,
       maskMove361)]⟩,
     ⟨(blockIndex 30), (blockIndex 49), mark30, mark49, template98, [
       (EN.Certificate.SharedKeys.v10237, maskMove95), (EN.Certificate.SharedKeys.v13646,
       maskMove361)]⟩] (by checked_rfl)

end Representatives2560

namespace Representatives2592


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 50), mark30, mark50, template98, [
      (EN.Certificate.SharedKeys.v10237, maskMove96), (EN.Certificate.SharedKeys.v13646,
      maskMove362)]⟩,
     ⟨(blockIndex 30), (blockIndex 51), mark30, mark51, template98, [
       (EN.Certificate.SharedKeys.v10230, maskMove96), (EN.Certificate.SharedKeys.v13639,
       maskMove362)]⟩,
     ⟨(blockIndex 30), (blockIndex 52), mark30, mark52, template99, [
       (EN.Certificate.SharedKeys.v07876, maskMove108), (EN.Certificate.SharedKeys.v11271,
       maskMove375)]⟩,
     ⟨(blockIndex 30), (blockIndex 53), mark30, mark53, template99, [
       (EN.Certificate.SharedKeys.v07895, maskMove108), (EN.Certificate.SharedKeys.v11284,
       maskMove375)]⟩,
     ⟨(blockIndex 30), (blockIndex 54), mark30, mark54, template99, [
       (EN.Certificate.SharedKeys.v07870, maskMove108), (EN.Certificate.SharedKeys.v11258,
       maskMove376)]⟩,
     ⟨(blockIndex 30), (blockIndex 55), mark30, mark55, template99, [
       (EN.Certificate.SharedKeys.v07889, maskMove108), (EN.Certificate.SharedKeys.v11277,
       maskMove376)]⟩,
     ⟨(blockIndex 30), (blockIndex 56), mark30, mark56, template99, [
       (EN.Certificate.SharedKeys.v07889, maskMove109), (EN.Certificate.SharedKeys.v11270,
       maskMove376)]⟩,
     ⟨(blockIndex 30), (blockIndex 57), mark30, mark57, template99, [
       (EN.Certificate.SharedKeys.v07902, maskMove108), (EN.Certificate.SharedKeys.v11290,
       maskMove376)]⟩,
     ⟨(blockIndex 30), (blockIndex 58), mark30, mark58, template99, [
       (EN.Certificate.SharedKeys.v07902, maskMove109), (EN.Certificate.SharedKeys.v11283,
       maskMove376)]⟩,
     ⟨(blockIndex 30), (blockIndex 59), mark30, mark59, template100, [
       (EN.Certificate.SharedKeys.v10736, maskMove113), (EN.Certificate.SharedKeys.v14061,
       maskMove379)]⟩,
     ⟨(blockIndex 30), (blockIndex 60), mark30, mark60, template100, [
       (EN.Certificate.SharedKeys.v10763, maskMove113), (EN.Certificate.SharedKeys.v14080,
       maskMove379)]⟩,
     ⟨(blockIndex 30), (blockIndex 61), mark30, mark61, template100, [
       (EN.Certificate.SharedKeys.v10784, maskMove113), (EN.Certificate.SharedKeys.v14092,
       maskMove380)]⟩,
     ⟨(blockIndex 30), (blockIndex 62), mark30, mark62, template100, [
       (EN.Certificate.SharedKeys.v10730, maskMove113), (EN.Certificate.SharedKeys.v14054,
       maskMove380)]⟩,
     ⟨(blockIndex 30), (blockIndex 63), mark30, mark63, template100, [
       (EN.Certificate.SharedKeys.v10756, maskMove113), (EN.Certificate.SharedKeys.v14073,
       maskMove380)]⟩,
     ⟨(blockIndex 30), (blockIndex 64), mark30, mark64, template100, [
       (EN.Certificate.SharedKeys.v10742, maskMove113), (EN.Certificate.SharedKeys.v14060,
       maskMove380)]⟩,
     ⟨(blockIndex 30), (blockIndex 65), mark30, mark65, template100, [
       (EN.Certificate.SharedKeys.v10777, maskMove113), (EN.Certificate.SharedKeys.v14086,
       maskMove380)]⟩,
     ⟨(blockIndex 30), (blockIndex 66), mark30, mark66, template100, [
       (EN.Certificate.SharedKeys.v10770, maskMove113), (EN.Certificate.SharedKeys.v14079,
       maskMove380)]⟩,
     ⟨(blockIndex 30), (blockIndex 67), mark30, mark67, template101, [
       (EN.Certificate.SharedKeys.v02811, maskMove9)]⟩,
     ⟨(blockIndex 30), (blockIndex 68), mark30, mark68, template102, [
       (EN.Certificate.SharedKeys.v08814, maskMove140), (EN.Certificate.SharedKeys.v13608,
       maskMove407)]⟩,
     ⟨(blockIndex 30), (blockIndex 69), mark30, mark69, template101, [
       (EN.Certificate.SharedKeys.v02868, maskMove9)]⟩,
     ⟨(blockIndex 30), (blockIndex 70), mark30, mark70, template102, [
       (EN.Certificate.SharedKeys.v08856, maskMove140), (EN.Certificate.SharedKeys.v13613,
       maskMove407)]⟩,
     ⟨(blockIndex 30), (blockIndex 71), mark30, mark71, template101, [
       (EN.Certificate.SharedKeys.v02792, maskMove9)]⟩,
     ⟨(blockIndex 30), (blockIndex 72), mark30, mark72, template102, [
       (EN.Certificate.SharedKeys.v08842, maskMove140), (EN.Certificate.SharedKeys.v13601,
       maskMove407)]⟩,
     ⟨(blockIndex 30), (blockIndex 73), mark30, mark73, template101, [
       (EN.Certificate.SharedKeys.v02847, maskMove9)]⟩,
     ⟨(blockIndex 30), (blockIndex 74), mark30, mark74, template102, [
       (EN.Certificate.SharedKeys.v08688, maskMove140), (EN.Certificate.SharedKeys.v13508,
       maskMove406)]⟩,
     ⟨(blockIndex 30), (blockIndex 75), mark30, mark75, template101, [
       (EN.Certificate.SharedKeys.v02889, maskMove9)]⟩,
     ⟨(blockIndex 30), (blockIndex 76), mark30, mark76, template102, [
       (EN.Certificate.SharedKeys.v08737, maskMove140), (EN.Certificate.SharedKeys.v13555,
       maskMove406)]⟩,
     ⟨(blockIndex 30), (blockIndex 77), mark30, mark77, template102, [
       (EN.Certificate.SharedKeys.v08779, maskMove140), (EN.Certificate.SharedKeys.v13588,
       maskMove406)]⟩,
     ⟨(blockIndex 30), (blockIndex 78), mark30, mark78, template103, [
       (EN.Certificate.SharedKeys.v10452, maskMove143), (EN.Certificate.SharedKeys.v14700,
       maskMove411)]⟩,
     ⟨(blockIndex 30), (blockIndex 79), mark30, mark79, template103, [
       (EN.Certificate.SharedKeys.v10508, maskMove143), (EN.Certificate.SharedKeys.v14799,
       maskMove411)]⟩,
     ⟨(blockIndex 30), (blockIndex 80), mark30, mark80, template103, [
       (EN.Certificate.SharedKeys.v10557, maskMove143), (EN.Certificate.SharedKeys.v14758,
       maskMove410)]⟩,
     ⟨(blockIndex 30), (blockIndex 81), mark30, mark81, template103, [
       (EN.Certificate.SharedKeys.v10662, maskMove143), (EN.Certificate.SharedKeys.v14785,
       maskMove411)]⟩] (by checked_rfl)

end Representatives2592

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives2624


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 82), mark30, mark82, template103, [
      (EN.Certificate.SharedKeys.v10634, maskMove143), (EN.Certificate.SharedKeys.v14732,
      maskMove411)]⟩,
     ⟨(blockIndex 30), (blockIndex 83), mark30, mark83, template103, [
       (EN.Certificate.SharedKeys.v10676, maskMove143), (EN.Certificate.SharedKeys.v14824,
       maskMove411)]⟩,
     ⟨(blockIndex 30), (blockIndex 84), mark30, mark84, template103, [
       (EN.Certificate.SharedKeys.v10683, maskMove143), (EN.Certificate.SharedKeys.v14810,
       maskMove411)]⟩,
     ⟨(blockIndex 30), (blockIndex 85), mark30, mark85, template104, [
       (EN.Certificate.SharedKeys.v10068, maskMove149), (EN.Certificate.SharedKeys.v14612,
       maskMove424)]⟩,
     ⟨(blockIndex 30), (blockIndex 86), mark30, mark86, template104, [
       (EN.Certificate.SharedKeys.v10129, maskMove149), (EN.Certificate.SharedKeys.v14617,
       maskMove424)]⟩,
     ⟨(blockIndex 30), (blockIndex 87), mark30, mark87, template104, [
       (EN.Certificate.SharedKeys.v10115, maskMove150), (EN.Certificate.SharedKeys.v14601,
       maskMove426)]⟩,
     ⟨(blockIndex 30), (blockIndex 88), mark30, mark88, template104, [
       (EN.Certificate.SharedKeys.v10067, maskMove150), (EN.Certificate.SharedKeys.v14611,
       maskMove426)]⟩,
     ⟨(blockIndex 30), (blockIndex 89), mark30, mark89, template104, [
       (EN.Certificate.SharedKeys.v10122, maskMove149), (EN.Certificate.SharedKeys.v14607,
       maskMove424)]⟩,
     ⟨(blockIndex 30), (blockIndex 90), mark30, mark90, template104, [
       (EN.Certificate.SharedKeys.v10128, maskMove150), (EN.Certificate.SharedKeys.v14616,
       maskMove426)]⟩,
     ⟨(blockIndex 30), (blockIndex 91), mark30, mark91, template104, [
       (EN.Certificate.SharedKeys.v10135, maskMove150), (EN.Certificate.SharedKeys.v14629,
       maskMove424)]⟩,
     ⟨(blockIndex 30), (blockIndex 92), mark30, mark92, template105, [
       (EN.Certificate.SharedKeys.v11273, maskMove159), (EN.Certificate.SharedKeys.v14904,
       maskMove430)]⟩,
     ⟨(blockIndex 30), (blockIndex 93), mark30, mark93, template105, [
       (EN.Certificate.SharedKeys.v11365, maskMove159), (EN.Certificate.SharedKeys.v14999,
       maskMove431)]⟩,
     ⟨(blockIndex 30), (blockIndex 94), mark30, mark94, template105, [
       (EN.Certificate.SharedKeys.v11372, maskMove159), (EN.Certificate.SharedKeys.v14978,
       maskMove431)]⟩,
     ⟨(blockIndex 30), (blockIndex 95), mark30, mark95, template105, [
       (EN.Certificate.SharedKeys.v11345, maskMove159), (EN.Certificate.SharedKeys.v14959,
       maskMove431)]⟩,
     ⟨(blockIndex 30), (blockIndex 96), mark30, mark96, template105, [
       (EN.Certificate.SharedKeys.v11312, maskMove159), (EN.Certificate.SharedKeys.v14965,
       maskMove431)]⟩,
     ⟨(blockIndex 30), (blockIndex 97), mark30, mark97, template105, [
       (EN.Certificate.SharedKeys.v11351, maskMove159), (EN.Certificate.SharedKeys.v14896,
       maskMove431)]⟩,
     ⟨(blockIndex 30), (blockIndex 98), mark30, mark98, template105, [
       (EN.Certificate.SharedKeys.v11386, maskMove159), (EN.Certificate.SharedKeys.v15013,
       maskMove431)]⟩,
     ⟨(blockIndex 30), (blockIndex 99), mark30, mark99, template105, [
       (EN.Certificate.SharedKeys.v11393, maskMove159), (EN.Certificate.SharedKeys.v14985,
       maskMove431)]⟩,
     ⟨(blockIndex 30), (blockIndex 100), mark30, mark100, template106, [
       (EN.Certificate.SharedKeys.v12598, maskMove187), (EN.Certificate.SharedKeys.v14697,
       maskMove471)]⟩,
     ⟨(blockIndex 30), (blockIndex 101), mark30, mark101, template106, [
       (EN.Certificate.SharedKeys.v12653, maskMove188), (EN.Certificate.SharedKeys.v14703,
       maskMove472)]⟩,
     ⟨(blockIndex 30), (blockIndex 102), mark30, mark102, template106, [
       (EN.Certificate.SharedKeys.v12648, maskMove188), (EN.Certificate.SharedKeys.v14685,
       maskMove472)]⟩,
     ⟨(blockIndex 30), (blockIndex 103), mark30, mark103, template106, [
       (EN.Certificate.SharedKeys.v12655, maskMove187), (EN.Certificate.SharedKeys.v14704,
       maskMove471)]⟩,
     ⟨(blockIndex 30), (blockIndex 104), mark30, mark104, template106, [
       (EN.Certificate.SharedKeys.v12596, maskMove188), (EN.Certificate.SharedKeys.v14696,
       maskMove472)]⟩,
     ⟨(blockIndex 30), (blockIndex 105), mark30, mark105, template106, [
       (EN.Certificate.SharedKeys.v12660, maskMove188), (EN.Certificate.SharedKeys.v14689,
       maskMove472)]⟩,
     ⟨(blockIndex 30), (blockIndex 106), mark30, mark106, template106, [
       (EN.Certificate.SharedKeys.v12667, maskMove188), (EN.Certificate.SharedKeys.v14715,
       maskMove471)]⟩,
     ⟨(blockIndex 30), (blockIndex 107), mark30, mark107, template107, [
       (EN.Certificate.SharedKeys.v13633, maskMove192), (EN.Certificate.SharedKeys.v15135,
       maskMove479)]⟩,
     ⟨(blockIndex 30), (blockIndex 108), mark30, mark108, template107, [
       (EN.Certificate.SharedKeys.v13686, maskMove192), (EN.Certificate.SharedKeys.v15179,
       maskMove479)]⟩,
     ⟨(blockIndex 30), (blockIndex 109), mark30, mark109, template107, [
       (EN.Certificate.SharedKeys.v13692, maskMove192), (EN.Certificate.SharedKeys.v15160,
       maskMove479)]⟩,
     ⟨(blockIndex 30), (blockIndex 110), mark30, mark110, template107, [
       (EN.Certificate.SharedKeys.v13666, maskMove192), (EN.Certificate.SharedKeys.v15129,
       maskMove479)]⟩,
     ⟨(blockIndex 30), (blockIndex 111), mark30, mark111, template107, [
       (EN.Certificate.SharedKeys.v13673, maskMove192), (EN.Certificate.SharedKeys.v15148,
       maskMove479)]⟩,
     ⟨(blockIndex 30), (blockIndex 112), mark30, mark112, template107, [
       (EN.Certificate.SharedKeys.v13713, maskMove192), (EN.Certificate.SharedKeys.v15186,
       maskMove479)]⟩,
     ⟨(blockIndex 30), (blockIndex 113), mark30, mark113, template107, [
       (EN.Certificate.SharedKeys.v13706, maskMove192), (EN.Certificate.SharedKeys.v15155,
       maskMove479)]⟩] (by checked_rfl)

end Representatives2624

namespace Representatives2656


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 114), mark30, mark114, template107, [
      (EN.Certificate.SharedKeys.v13720, maskMove192), (EN.Certificate.SharedKeys.v15172,
      maskMove479)]⟩,
     ⟨(blockIndex 30), (blockIndex 115), mark30, mark115, template108, [
       (EN.Certificate.SharedKeys.v13149, maskMove203), (EN.Certificate.SharedKeys.v14901,
       maskMove488)]⟩,
     ⟨(blockIndex 30), (blockIndex 116), mark30, mark116, template108, [
       (EN.Certificate.SharedKeys.v13212, maskMove203), (EN.Certificate.SharedKeys.v14922,
       maskMove488)]⟩,
     ⟨(blockIndex 30), (blockIndex 117), mark30, mark117, template108, [
       (EN.Certificate.SharedKeys.v13193, maskMove203), (EN.Certificate.SharedKeys.v14882,
       maskMove488)]⟩,
     ⟨(blockIndex 30), (blockIndex 118), mark30, mark118, template108, [
       (EN.Certificate.SharedKeys.v13200, maskMove203), (EN.Certificate.SharedKeys.v14908,
       maskMove488)]⟩,
     ⟨(blockIndex 30), (blockIndex 119), mark30, mark119, template108, [
       (EN.Certificate.SharedKeys.v13200, maskMove204), (EN.Certificate.SharedKeys.v14889,
       maskMove488)]⟩,
     ⟨(blockIndex 30), (blockIndex 120), mark30, mark120, template108, [
       (EN.Certificate.SharedKeys.v13225, maskMove203), (EN.Certificate.SharedKeys.v14929,
       maskMove488)]⟩,
     ⟨(blockIndex 30), (blockIndex 121), mark30, mark121, template108, [
       (EN.Certificate.SharedKeys.v13225, maskMove204), (EN.Certificate.SharedKeys.v14915,
       maskMove488)]⟩,
     ⟨(blockIndex 30), (blockIndex 122), mark30, mark122, template108, [
       (EN.Certificate.SharedKeys.v13231, maskMove203), (EN.Certificate.SharedKeys.v14943,
       maskMove488)]⟩,
     ⟨(blockIndex 30), (blockIndex 123), mark30, mark123, template109, [
       (EN.Certificate.SharedKeys.v14062, maskMove209), (EN.Certificate.SharedKeys.v15297,
       maskMove495)]⟩,
     ⟨(blockIndex 30), (blockIndex 124), mark30, mark124, template109, [
       (EN.Certificate.SharedKeys.v14134, maskMove209), (EN.Certificate.SharedKeys.v15341,
       maskMove495)]⟩,
     ⟨(blockIndex 30), (blockIndex 125), mark30, mark125, template109, [
       (EN.Certificate.SharedKeys.v14141, maskMove209), (EN.Certificate.SharedKeys.v15322,
       maskMove495)]⟩,
     ⟨(blockIndex 30), (blockIndex 126), mark30, mark126, template109, [
       (EN.Certificate.SharedKeys.v14107, maskMove209), (EN.Certificate.SharedKeys.v15291,
       maskMove495)]⟩,
     ⟨(blockIndex 30), (blockIndex 127), mark30, mark127, template109, [
       (EN.Certificate.SharedKeys.v14120, maskMove209), (EN.Certificate.SharedKeys.v15310,
       maskMove495)]⟩,
     ⟨(blockIndex 30), (blockIndex 128), mark30, mark128, template109, [
       (EN.Certificate.SharedKeys.v14113, maskMove209), (EN.Certificate.SharedKeys.v15267,
       maskMove495)]⟩,
     ⟨(blockIndex 30), (blockIndex 129), mark30, mark129, template109, [
       (EN.Certificate.SharedKeys.v14162, maskMove209), (EN.Certificate.SharedKeys.v15348,
       maskMove495)]⟩,
     ⟨(blockIndex 30), (blockIndex 130), mark30, mark130, template109, [
       (EN.Certificate.SharedKeys.v14155, maskMove209), (EN.Certificate.SharedKeys.v15317,
       maskMove495)]⟩,
     ⟨(blockIndex 30), (blockIndex 131), mark30, mark131, template109, [
       (EN.Certificate.SharedKeys.v14169, maskMove209), (EN.Certificate.SharedKeys.v15334,
       maskMove495)]⟩,
     ⟨(blockIndex 30), (blockIndex 132), mark30, mark132, template110, [
       (EN.Certificate.SharedKeys.v02810, maskMove9)]⟩,
     ⟨(blockIndex 30), (blockIndex 133), mark30, mark133, template110, [
       (EN.Certificate.SharedKeys.v02867, maskMove9)]⟩,
     ⟨(blockIndex 30), (blockIndex 134), mark30, mark134, template110, [
       (EN.Certificate.SharedKeys.v02791, maskMove9)]⟩,
     ⟨(blockIndex 30), (blockIndex 135), mark30, mark135, template110, [
       (EN.Certificate.SharedKeys.v02846, maskMove9)]⟩,
     ⟨(blockIndex 30), (blockIndex 136), mark30, mark136, template110, [
       (EN.Certificate.SharedKeys.v02888, maskMove9)]⟩,
     ⟨(blockIndex 31), (blockIndex 31), mark31, mark31, template97, [
       (EN.Certificate.SharedKeys.v07953, maskMove82), (EN.Certificate.SharedKeys.v13291,
       maskMove351)]⟩,
     ⟨(blockIndex 31), (blockIndex 32), mark31, mark32, template97, [
       (EN.Certificate.SharedKeys.v07960, maskMove83), (EN.Certificate.SharedKeys.v13250,
       maskMove352)]⟩,
     ⟨(blockIndex 31), (blockIndex 33), mark31, mark33, template97, [
       (EN.Certificate.SharedKeys.v07979, maskMove82), (EN.Certificate.SharedKeys.v13303,
       maskMove351)]⟩,
     ⟨(blockIndex 31), (blockIndex 49), mark31, mark49, template98, [
       (EN.Certificate.SharedKeys.v10252, maskMove93), (EN.Certificate.SharedKeys.v13773,
       maskMove361)]⟩,
     ⟨(blockIndex 31), (blockIndex 50), mark31, mark50, template98, [
       (EN.Certificate.SharedKeys.v10275, maskMove93), (EN.Certificate.SharedKeys.v13779,
       maskMove361)]⟩,
     ⟨(blockIndex 31), (blockIndex 51), mark31, mark51, template98, [
       (EN.Certificate.SharedKeys.v10268, maskMove96), (EN.Certificate.SharedKeys.v13745,
       maskMove362)]⟩,
     ⟨(blockIndex 31), (blockIndex 52), mark31, mark52, template99, [
       (EN.Certificate.SharedKeys.v07927, maskMove108), (EN.Certificate.SharedKeys.v11356,
       maskMove375)]⟩,
     ⟨(blockIndex 31), (blockIndex 53), mark31, mark53, template99, [
       (EN.Certificate.SharedKeys.v07998, maskMove108), (EN.Certificate.SharedKeys.v11404,
       maskMove375)]⟩,
     ⟨(blockIndex 31), (blockIndex 54), mark31, mark54, template99, [
       (EN.Certificate.SharedKeys.v07889, maskMove108), (EN.Certificate.SharedKeys.v11277,
       maskMove376)]⟩] (by checked_rfl)

end Representatives2656

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives2688


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 55), mark31, mark55, template99, [
      (EN.Certificate.SharedKeys.v07985, maskMove108), (EN.Certificate.SharedKeys.v11397,
      maskMove376)]⟩,
     ⟨(blockIndex 31), (blockIndex 56), mark31, mark56, template99, [
       (EN.Certificate.SharedKeys.v07991, maskMove108), (EN.Certificate.SharedKeys.v11355,
       maskMove376)]⟩,
     ⟨(blockIndex 31), (blockIndex 57), mark31, mark57, template99, [
       (EN.Certificate.SharedKeys.v08005, maskMove108), (EN.Certificate.SharedKeys.v11410,
       maskMove376)]⟩,
     ⟨(blockIndex 31), (blockIndex 58), mark31, mark58, template99, [
       (EN.Certificate.SharedKeys.v08012, maskMove108), (EN.Certificate.SharedKeys.v11403,
       maskMove376)]⟩,
     ⟨(blockIndex 31), (blockIndex 59), mark31, mark59, template100, [
       (EN.Certificate.SharedKeys.v10750, maskMove112), (EN.Certificate.SharedKeys.v14126,
       maskMove379)]⟩,
     ⟨(blockIndex 31), (blockIndex 60), mark31, mark60, template100, [
       (EN.Certificate.SharedKeys.v10842, maskMove112), (EN.Certificate.SharedKeys.v14219,
       maskMove379)]⟩,
     ⟨(blockIndex 31), (blockIndex 61), mark31, mark61, template100, [
       (EN.Certificate.SharedKeys.v10849, maskMove112), (EN.Certificate.SharedKeys.v14231,
       maskMove380)]⟩,
     ⟨(blockIndex 31), (blockIndex 62), mark31, mark62, template100, [
       (EN.Certificate.SharedKeys.v10756, maskMove113), (EN.Certificate.SharedKeys.v14073,
       maskMove380)]⟩,
     ⟨(blockIndex 31), (blockIndex 63), mark31, mark63, template100, [
       (EN.Certificate.SharedKeys.v10830, maskMove112), (EN.Certificate.SharedKeys.v14212,
       maskMove380)]⟩,
     ⟨(blockIndex 31), (blockIndex 64), mark31, mark64, template100, [
       (EN.Certificate.SharedKeys.v10804, maskMove112), (EN.Certificate.SharedKeys.v14125,
       maskMove380)]⟩,
     ⟨(blockIndex 31), (blockIndex 65), mark31, mark65, template100, [
       (EN.Certificate.SharedKeys.v10870, maskMove112), (EN.Certificate.SharedKeys.v14225,
       maskMove380)]⟩,
     ⟨(blockIndex 31), (blockIndex 66), mark31, mark66, template100, [
       (EN.Certificate.SharedKeys.v10863, maskMove112), (EN.Certificate.SharedKeys.v14218,
       maskMove380)]⟩,
     ⟨(blockIndex 31), (blockIndex 67), mark31, mark67, template101, [
       (EN.Certificate.SharedKeys.v02831, maskMove8)]⟩,
     ⟨(blockIndex 31), (blockIndex 68), mark31, mark68, template102, [
       (EN.Certificate.SharedKeys.v08681, maskMove140), (EN.Certificate.SharedKeys.v13501,
       maskMove406)]⟩,
     ⟨(blockIndex 31), (blockIndex 69), mark31, mark69, template101, [
       (EN.Certificate.SharedKeys.v02970, maskMove8)]⟩,
     ⟨(blockIndex 31), (blockIndex 70), mark31, mark70, template102, [
       (EN.Certificate.SharedKeys.v08702, maskMove140), (EN.Certificate.SharedKeys.v13515,
       maskMove406)]⟩,
     ⟨(blockIndex 31), (blockIndex 71), mark31, mark71, template101, [
       (EN.Certificate.SharedKeys.v02847, maskMove9)]⟩,
     ⟨(blockIndex 31), (blockIndex 72), mark31, mark72, template102, [
       (EN.Certificate.SharedKeys.v08688, maskMove140), (EN.Certificate.SharedKeys.v13508,
       maskMove406)]⟩,
     ⟨(blockIndex 31), (blockIndex 73), mark31, mark73, template101, [
       (EN.Certificate.SharedKeys.v02936, maskMove8)]⟩,
     ⟨(blockIndex 31), (blockIndex 74), mark31, mark74, template102, [
       (EN.Certificate.SharedKeys.v08660, maskMove140), (EN.Certificate.SharedKeys.v13461,
       maskMove406)]⟩,
     ⟨(blockIndex 31), (blockIndex 75), mark31, mark75, template101, [
       (EN.Certificate.SharedKeys.v03012, maskMove8)]⟩,
     ⟨(blockIndex 31), (blockIndex 76), mark31, mark76, template102, [
       (EN.Certificate.SharedKeys.v08667, maskMove140), (EN.Certificate.SharedKeys.v13468,
       maskMove406)]⟩,
     ⟨(blockIndex 31), (blockIndex 77), mark31, mark77, template102, [
       (EN.Certificate.SharedKeys.v08674, maskMove140), (EN.Certificate.SharedKeys.v13475,
       maskMove406)]⟩,
     ⟨(blockIndex 31), (blockIndex 78), mark31, mark78, template103, [
       (EN.Certificate.SharedKeys.v10445, maskMove143), (EN.Certificate.SharedKeys.v14693,
       maskMove411)]⟩,
     ⟨(blockIndex 31), (blockIndex 79), mark31, mark79, template103, [
       (EN.Certificate.SharedKeys.v10501, maskMove143), (EN.Certificate.SharedKeys.v14750,
       maskMove411)]⟩,
     ⟨(blockIndex 31), (blockIndex 80), mark31, mark80, template103, [
       (EN.Certificate.SharedKeys.v10550, maskMove143), (EN.Certificate.SharedKeys.v14744,
       maskMove411)]⟩,
     ⟨(blockIndex 31), (blockIndex 81), mark31, mark81, template103, [
       (EN.Certificate.SharedKeys.v10634, maskMove143), (EN.Certificate.SharedKeys.v14732,
       maskMove411)]⟩,
     ⟨(blockIndex 31), (blockIndex 82), mark31, mark82, template103, [
       (EN.Certificate.SharedKeys.v10627, maskMove143), (EN.Certificate.SharedKeys.v14725,
       maskMove411)]⟩,
     ⟨(blockIndex 31), (blockIndex 83), mark31, mark83, template103, [
       (EN.Certificate.SharedKeys.v10648, maskMove143), (EN.Certificate.SharedKeys.v14778,
       maskMove411)]⟩,
     ⟨(blockIndex 31), (blockIndex 84), mark31, mark84, template103, [
       (EN.Certificate.SharedKeys.v10655, maskMove143), (EN.Certificate.SharedKeys.v14764,
       maskMove411)]⟩,
     ⟨(blockIndex 31), (blockIndex 85), mark31, mark85, template104, [
       (EN.Certificate.SharedKeys.v10061, maskMove150), (EN.Certificate.SharedKeys.v14608,
       maskMove421)]⟩,
     ⟨(blockIndex 31), (blockIndex 86), mark31, mark86, template104, [
       (EN.Certificate.SharedKeys.v10102, maskMove150), (EN.Certificate.SharedKeys.v14631,
       maskMove421)]⟩] (by checked_rfl)

end Representatives2688

namespace Representatives2720


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 87), mark31, mark87, template104, [
      (EN.Certificate.SharedKeys.v10067, maskMove150), (EN.Certificate.SharedKeys.v14611,
      maskMove426)]⟩,
     ⟨(blockIndex 31), (blockIndex 88), mark31, mark88, template104, [
       (EN.Certificate.SharedKeys.v10055, maskMove150), (EN.Certificate.SharedKeys.v14602,
       maskMove423)]⟩,
     ⟨(blockIndex 31), (blockIndex 89), mark31, mark89, template104, [
       (EN.Certificate.SharedKeys.v10081, maskMove150), (EN.Certificate.SharedKeys.v14613,
       maskMove421)]⟩,
     ⟨(blockIndex 31), (blockIndex 90), mark31, mark90, template104, [
       (EN.Certificate.SharedKeys.v10088, maskMove150), (EN.Certificate.SharedKeys.v14618,
       maskMove423)]⟩,
     ⟨(blockIndex 31), (blockIndex 91), mark31, mark91, template104, [
       (EN.Certificate.SharedKeys.v10095, maskMove150), (EN.Certificate.SharedKeys.v14619,
       maskMove421)]⟩,
     ⟨(blockIndex 31), (blockIndex 92), mark31, mark92, template105, [
       (EN.Certificate.SharedKeys.v11266, maskMove159), (EN.Certificate.SharedKeys.v14897,
       maskMove430)]⟩,
     ⟨(blockIndex 31), (blockIndex 93), mark31, mark93, template105, [
       (EN.Certificate.SharedKeys.v11325, maskMove159), (EN.Certificate.SharedKeys.v14986,
       maskMove430)]⟩,
     ⟨(blockIndex 31), (blockIndex 94), mark31, mark94, template105, [
       (EN.Certificate.SharedKeys.v11325, maskMove160), (EN.Certificate.SharedKeys.v14979,
       maskMove430)]⟩,
     ⟨(blockIndex 31), (blockIndex 95), mark31, mark95, template105, [
       (EN.Certificate.SharedKeys.v11312, maskMove159), (EN.Certificate.SharedKeys.v14965,
       maskMove431)]⟩,
     ⟨(blockIndex 31), (blockIndex 96), mark31, mark96, template105, [
       (EN.Certificate.SharedKeys.v11305, maskMove159), (EN.Certificate.SharedKeys.v14960,
       maskMove430)]⟩,
     ⟨(blockIndex 31), (blockIndex 97), mark31, mark97, template105, [
       (EN.Certificate.SharedKeys.v11312, maskMove160), (EN.Certificate.SharedKeys.v14903,
       maskMove431)]⟩,
     ⟨(blockIndex 31), (blockIndex 98), mark31, mark98, template105, [
       (EN.Certificate.SharedKeys.v11338, maskMove159), (EN.Certificate.SharedKeys.v15014,
       maskMove430)]⟩,
     ⟨(blockIndex 31), (blockIndex 99), mark31, mark99, template105, [
       (EN.Certificate.SharedKeys.v11338, maskMove160), (EN.Certificate.SharedKeys.v15000,
       maskMove430)]⟩,
     ⟨(blockIndex 31), (blockIndex 100), mark31, mark100, template106, [
       (EN.Certificate.SharedKeys.v12605, maskMove187), (EN.Certificate.SharedKeys.v14789,
       maskMove471)]⟩,
     ⟨(blockIndex 31), (blockIndex 101), mark31, mark101, template106, [
       (EN.Certificate.SharedKeys.v12687, maskMove188), (EN.Certificate.SharedKeys.v14834,
       maskMove472)]⟩,
     ⟨(blockIndex 31), (blockIndex 102), mark31, mark102, template106, [
       (EN.Certificate.SharedKeys.v12655, maskMove187), (EN.Certificate.SharedKeys.v14704,
       maskMove471)]⟩,
     ⟨(blockIndex 31), (blockIndex 103), mark31, mark103, template106, [
       (EN.Certificate.SharedKeys.v12676, maskMove187), (EN.Certificate.SharedKeys.v14828,
       maskMove471)]⟩,
     ⟨(blockIndex 31), (blockIndex 104), mark31, mark104, template106, [
       (EN.Certificate.SharedKeys.v12617, maskMove188), (EN.Certificate.SharedKeys.v14795,
       maskMove472)]⟩,
     ⟨(blockIndex 31), (blockIndex 105), mark31, mark105, template106, [
       (EN.Certificate.SharedKeys.v12701, maskMove187), (EN.Certificate.SharedKeys.v14746,
       maskMove472)]⟩,
     ⟨(blockIndex 31), (blockIndex 106), mark31, mark106, template106, [
       (EN.Certificate.SharedKeys.v12708, maskMove187), (EN.Certificate.SharedKeys.v14846,
       maskMove471)]⟩,
     ⟨(blockIndex 31), (blockIndex 107), mark31, mark107, template107, [
       (EN.Certificate.SharedKeys.v13640, maskMove192), (EN.Certificate.SharedKeys.v15142,
       maskMove477)]⟩,
     ⟨(blockIndex 31), (blockIndex 108), mark31, mark108, template107, [
       (EN.Certificate.SharedKeys.v13693, maskMove191), (EN.Certificate.SharedKeys.v15223,
       maskMove477)]⟩,
     ⟨(blockIndex 31), (blockIndex 109), mark31, mark109, template107, [
       (EN.Certificate.SharedKeys.v13740, maskMove192), (EN.Certificate.SharedKeys.v15166,
       maskMove478)]⟩,
     ⟨(blockIndex 31), (blockIndex 110), mark31, mark110, template107, [
       (EN.Certificate.SharedKeys.v13673, maskMove192), (EN.Certificate.SharedKeys.v15148,
       maskMove479)]⟩,
     ⟨(blockIndex 31), (blockIndex 111), mark31, mark111, template107, [
       (EN.Certificate.SharedKeys.v13727, maskMove192), (EN.Certificate.SharedKeys.v15201,
       maskMove477)]⟩,
     ⟨(blockIndex 31), (blockIndex 112), mark31, mark112, template107, [
       (EN.Certificate.SharedKeys.v13760, maskMove192), (EN.Certificate.SharedKeys.v15237,
       maskMove477)]⟩,
     ⟨(blockIndex 31), (blockIndex 113), mark31, mark113, template107, [
       (EN.Certificate.SharedKeys.v13753, maskMove192), (EN.Certificate.SharedKeys.v15172,
       maskMove480)]⟩,
     ⟨(blockIndex 31), (blockIndex 114), mark31, mark114, template107, [
       (EN.Certificate.SharedKeys.v13767, maskMove192), (EN.Certificate.SharedKeys.v15213,
       maskMove477)]⟩,
     ⟨(blockIndex 31), (blockIndex 115), mark31, mark115, template108, [
       (EN.Certificate.SharedKeys.v13156, maskMove203), (EN.Certificate.SharedKeys.v14970,
       maskMove487)]⟩,
     ⟨(blockIndex 31), (blockIndex 116), mark31, mark116, template108, [
       (EN.Certificate.SharedKeys.v13258, maskMove203), (EN.Certificate.SharedKeys.v15028,
       maskMove488)]⟩,
     ⟨(blockIndex 31), (blockIndex 117), mark31, mark117, template108, [
       (EN.Certificate.SharedKeys.v13200, maskMove203), (EN.Certificate.SharedKeys.v14908,
       maskMove488)]⟩,
     ⟨(blockIndex 31), (blockIndex 118), mark31, mark118, template108, [
       (EN.Certificate.SharedKeys.v13238, maskMove203), (EN.Certificate.SharedKeys.v15018,
       maskMove488)]⟩] (by checked_rfl)

end Representatives2720

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives2752


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 119), mark31, mark119, template108, [
      (EN.Certificate.SharedKeys.v13244, maskMove203), (EN.Certificate.SharedKeys.v14909,
      maskMove487)]⟩,
     ⟨(blockIndex 31), (blockIndex 120), mark31, mark120, template108, [
       (EN.Certificate.SharedKeys.v13272, maskMove203), (EN.Certificate.SharedKeys.v15035,
       maskMove488)]⟩,
     ⟨(blockIndex 31), (blockIndex 121), mark31, mark121, template108, [
       (EN.Certificate.SharedKeys.v13279, maskMove203), (EN.Certificate.SharedKeys.v15023,
       maskMove488)]⟩,
     ⟨(blockIndex 31), (blockIndex 122), mark31, mark122, template108, [
       (EN.Certificate.SharedKeys.v13286, maskMove203), (EN.Certificate.SharedKeys.v15036,
       maskMove487)]⟩,
     ⟨(blockIndex 31), (blockIndex 123), mark31, mark123, template109, [
       (EN.Certificate.SharedKeys.v14068, maskMove209), (EN.Certificate.SharedKeys.v15304,
       maskMove493)]⟩,
     ⟨(blockIndex 31), (blockIndex 124), mark31, mark124, template109, [
       (EN.Certificate.SharedKeys.v14188, maskMove209), (EN.Certificate.SharedKeys.v15385,
       maskMove493)]⟩,
     ⟨(blockIndex 31), (blockIndex 125), mark31, mark125, template109, [
       (EN.Certificate.SharedKeys.v14188, maskMove210), (EN.Certificate.SharedKeys.v15328,
       maskMove494)]⟩,
     ⟨(blockIndex 31), (blockIndex 126), mark31, mark126, template109, [
       (EN.Certificate.SharedKeys.v14120, maskMove209), (EN.Certificate.SharedKeys.v15310,
       maskMove495)]⟩,
     ⟨(blockIndex 31), (blockIndex 127), mark31, mark127, template109, [
       (EN.Certificate.SharedKeys.v14175, maskMove209), (EN.Certificate.SharedKeys.v15363,
       maskMove493)]⟩,
     ⟨(blockIndex 31), (blockIndex 128), mark31, mark128, template109, [
       (EN.Certificate.SharedKeys.v14120, maskMove210), (EN.Certificate.SharedKeys.v15275,
       maskMove493)]⟩,
     ⟨(blockIndex 31), (blockIndex 129), mark31, mark129, template109, [
       (EN.Certificate.SharedKeys.v14207, maskMove209), (EN.Certificate.SharedKeys.v15399,
       maskMove493)]⟩,
     ⟨(blockIndex 31), (blockIndex 130), mark31, mark130, template109, [
       (EN.Certificate.SharedKeys.v14200, maskMove209), (EN.Certificate.SharedKeys.v15334,
       maskMove496)]⟩,
     ⟨(blockIndex 31), (blockIndex 131), mark31, mark131, template109, [
       (EN.Certificate.SharedKeys.v14207, maskMove210), (EN.Certificate.SharedKeys.v15375,
       maskMove493)]⟩,
     ⟨(blockIndex 31), (blockIndex 132), mark31, mark132, template110, [
       (EN.Certificate.SharedKeys.v02829, maskMove8)]⟩,
     ⟨(blockIndex 31), (blockIndex 133), mark31, mark133, template110, [
       (EN.Certificate.SharedKeys.v02968, maskMove8)]⟩,
     ⟨(blockIndex 31), (blockIndex 134), mark31, mark134, template110, [
       (EN.Certificate.SharedKeys.v02846, maskMove9)]⟩,
     ⟨(blockIndex 31), (blockIndex 135), mark31, mark135, template110, [
       (EN.Certificate.SharedKeys.v02934, maskMove8)]⟩,
     ⟨(blockIndex 31), (blockIndex 136), mark31, mark136, template110, [
       (EN.Certificate.SharedKeys.v03010, maskMove8)]⟩,
     ⟨(blockIndex 32), (blockIndex 32), mark32, mark32, template97, [
       (EN.Certificate.SharedKeys.v07992, maskMove82), (EN.Certificate.SharedKeys.v13243,
       maskMove351)]⟩,
     ⟨(blockIndex 32), (blockIndex 33), mark32, mark33, template97, [
       (EN.Certificate.SharedKeys.v08020, maskMove82), (EN.Certificate.SharedKeys.v13264,
       maskMove351)]⟩,
     ⟨(blockIndex 32), (blockIndex 49), mark32, mark49, template98, [
       (EN.Certificate.SharedKeys.v10257, maskMove95), (EN.Certificate.SharedKeys.v13733,
       maskMove361)]⟩,
     ⟨(blockIndex 32), (blockIndex 51), mark32, mark51, template98, [
       (EN.Certificate.SharedKeys.v10262, maskMove95), (EN.Certificate.SharedKeys.v13739,
       maskMove361)]⟩,
     ⟨(blockIndex 32), (blockIndex 52), mark32, mark52, template99, [
       (EN.Certificate.SharedKeys.v07920, maskMove108), (EN.Certificate.SharedKeys.v11310,
       maskMove375)]⟩,
     ⟨(blockIndex 32), (blockIndex 53), mark32, mark53, template99, [
       (EN.Certificate.SharedKeys.v07965, maskMove108), (EN.Certificate.SharedKeys.v11323,
       maskMove375)]⟩,
     ⟨(blockIndex 32), (blockIndex 54), mark32, mark54, template99, [
       (EN.Certificate.SharedKeys.v07882, maskMove108), (EN.Certificate.SharedKeys.v11264,
       maskMove376)]⟩,
     ⟨(blockIndex 32), (blockIndex 55), mark32, mark55, template99, [
       (EN.Certificate.SharedKeys.v07959, maskMove108), (EN.Certificate.SharedKeys.v11316,
       maskMove376)]⟩,
     ⟨(blockIndex 32), (blockIndex 56), mark32, mark56, template99, [
       (EN.Certificate.SharedKeys.v07959, maskMove109), (EN.Certificate.SharedKeys.v11309,
       maskMove376)]⟩,
     ⟨(blockIndex 32), (blockIndex 57), mark32, mark57, template99, [
       (EN.Certificate.SharedKeys.v07972, maskMove108), (EN.Certificate.SharedKeys.v11329,
       maskMove376)]⟩,
     ⟨(blockIndex 32), (blockIndex 58), mark32, mark58, template99, [
       (EN.Certificate.SharedKeys.v07972, maskMove109), (EN.Certificate.SharedKeys.v11322,
       maskMove376)]⟩,
     ⟨(blockIndex 32), (blockIndex 59), mark32, mark59, template100, [
       (EN.Certificate.SharedKeys.v10757, maskMove112), (EN.Certificate.SharedKeys.v14119,
       maskMove379)]⟩,
     ⟨(blockIndex 32), (blockIndex 60), mark32, mark60, template100, [
       (EN.Certificate.SharedKeys.v10841, maskMove113), (EN.Certificate.SharedKeys.v14187,
       maskMove379)]⟩,
     ⟨(blockIndex 32), (blockIndex 61), mark32, mark61, template100, [
       (EN.Certificate.SharedKeys.v10862, maskMove113), (EN.Certificate.SharedKeys.v14199,
       maskMove380)]⟩] (by checked_rfl)

end Representatives2752

namespace Representatives2784


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 62), mark32, mark62, template100, [
      (EN.Certificate.SharedKeys.v10749, maskMove113), (EN.Certificate.SharedKeys.v14067,
      maskMove380)]⟩,
     ⟨(blockIndex 32), (blockIndex 63), mark32, mark63, template100, [
       (EN.Certificate.SharedKeys.v10835, maskMove113), (EN.Certificate.SharedKeys.v14180,
       maskMove380)]⟩,
     ⟨(blockIndex 32), (blockIndex 64), mark32, mark64, template100, [
       (EN.Certificate.SharedKeys.v10803, maskMove113), (EN.Certificate.SharedKeys.v14118,
       maskMove380)]⟩,
     ⟨(blockIndex 32), (blockIndex 65), mark32, mark65, template100, [
       (EN.Certificate.SharedKeys.v10855, maskMove113), (EN.Certificate.SharedKeys.v14193,
       maskMove380)]⟩,
     ⟨(blockIndex 32), (blockIndex 66), mark32, mark66, template100, [
       (EN.Certificate.SharedKeys.v10848, maskMove113), (EN.Certificate.SharedKeys.v14186,
       maskMove380)]⟩,
     ⟨(blockIndex 32), (blockIndex 67), mark32, mark67, template101, [
       (EN.Certificate.SharedKeys.v02852, maskMove8)]⟩,
     ⟨(blockIndex 32), (blockIndex 68), mark32, mark68, template102, [
       (EN.Certificate.SharedKeys.v08821, maskMove140), (EN.Certificate.SharedKeys.v13507,
       maskMove407)]⟩,
     ⟨(blockIndex 32), (blockIndex 69), mark32, mark69, template101, [
       (EN.Certificate.SharedKeys.v02965, maskMove9)]⟩,
     ⟨(blockIndex 32), (blockIndex 70), mark32, mark70, template102, [
       (EN.Certificate.SharedKeys.v08877, maskMove140), (EN.Certificate.SharedKeys.v13514,
       maskMove407)]⟩,
     ⟨(blockIndex 32), (blockIndex 71), mark32, mark71, template101, [
       (EN.Certificate.SharedKeys.v02826, maskMove9)]⟩,
     ⟨(blockIndex 32), (blockIndex 72), mark32, mark72, template102, [
       (EN.Certificate.SharedKeys.v08849, maskMove140), (EN.Certificate.SharedKeys.v13500,
       maskMove407)]⟩,
     ⟨(blockIndex 32), (blockIndex 73), mark32, mark73, template101, [
       (EN.Certificate.SharedKeys.v02950, maskMove9)]⟩,
     ⟨(blockIndex 32), (blockIndex 74), mark32, mark74, template102, [
       (EN.Certificate.SharedKeys.v08695, maskMove140), (EN.Certificate.SharedKeys.v13481,
       maskMove407)]⟩,
     ⟨(blockIndex 32), (blockIndex 75), mark32, mark75, template101, [
       (EN.Certificate.SharedKeys.v02986, maskMove9)]⟩,
     ⟨(blockIndex 32), (blockIndex 76), mark32, mark76, template102, [
       (EN.Certificate.SharedKeys.v08744, maskMove140), (EN.Certificate.SharedKeys.v13486,
       maskMove407)]⟩,
     ⟨(blockIndex 32), (blockIndex 77), mark32, mark77, template102, [
       (EN.Certificate.SharedKeys.v08786, maskMove140), (EN.Certificate.SharedKeys.v13493,
       maskMove407)]⟩,
     ⟨(blockIndex 32), (blockIndex 78), mark32, mark78, template103, [
       (EN.Certificate.SharedKeys.v10459, maskMove143), (EN.Certificate.SharedKeys.v14707,
       maskMove411)]⟩,
     ⟨(blockIndex 32), (blockIndex 79), mark32, mark79, template103, [
       (EN.Certificate.SharedKeys.v10515, maskMove143), (EN.Certificate.SharedKeys.v14836,
       maskMove411)]⟩,
     ⟨(blockIndex 32), (blockIndex 80), mark32, mark80, template103, [
       (EN.Certificate.SharedKeys.v10564, maskMove143), (EN.Certificate.SharedKeys.v14751,
       maskMove410)]⟩,
     ⟨(blockIndex 32), (blockIndex 81), mark32, mark81, template103, [
       (EN.Certificate.SharedKeys.v10669, maskMove143), (EN.Certificate.SharedKeys.v14792,
       maskMove411)]⟩,
     ⟨(blockIndex 32), (blockIndex 82), mark32, mark82, template103, [
       (EN.Certificate.SharedKeys.v10641, maskMove143), (EN.Certificate.SharedKeys.v14739,
       maskMove411)]⟩,
     ⟨(blockIndex 32), (blockIndex 83), mark32, mark83, template103, [
       (EN.Certificate.SharedKeys.v10697, maskMove143), (EN.Certificate.SharedKeys.v14856,
       maskMove411)]⟩,
     ⟨(blockIndex 32), (blockIndex 84), mark32, mark84, template103, [
       (EN.Certificate.SharedKeys.v10704, maskMove143), (EN.Certificate.SharedKeys.v14842,
       maskMove411)]⟩,
     ⟨(blockIndex 32), (blockIndex 85), mark32, mark85, template104, [
       (EN.Certificate.SharedKeys.v10082, maskMove149), (EN.Certificate.SharedKeys.v14612,
       maskMove425)]⟩,
     ⟨(blockIndex 32), (blockIndex 86), mark32, mark86, template104, [
       (EN.Certificate.SharedKeys.v10168, maskMove150), (EN.Certificate.SharedKeys.v14628,
       maskMove427)]⟩,
     ⟨(blockIndex 32), (blockIndex 87), mark32, mark87, template104, [
       (EN.Certificate.SharedKeys.v10121, maskMove150), (EN.Certificate.SharedKeys.v14606,
       maskMove427)]⟩,
     ⟨(blockIndex 32), (blockIndex 88), mark32, mark88, template104, [
       (EN.Certificate.SharedKeys.v10074, maskMove150), (EN.Certificate.SharedKeys.v14607,
       maskMove425)]⟩,
     ⟨(blockIndex 32), (blockIndex 89), mark32, mark89, template104, [
       (EN.Certificate.SharedKeys.v10148, maskMove150), (EN.Certificate.SharedKeys.v14611,
       maskMove427)]⟩,
     ⟨(blockIndex 32), (blockIndex 90), mark32, mark90, template104, [
       (EN.Certificate.SharedKeys.v10154, maskMove150), (EN.Certificate.SharedKeys.v14623,
       maskMove427)]⟩,
     ⟨(blockIndex 32), (blockIndex 91), mark32, mark91, template104, [
       (EN.Certificate.SharedKeys.v10161, maskMove150), (EN.Certificate.SharedKeys.v14629,
       maskMove425)]⟩,
     ⟨(blockIndex 32), (blockIndex 92), mark32, mark92, template105, [
       (EN.Certificate.SharedKeys.v11279, maskMove159), (EN.Certificate.SharedKeys.v14911,
       maskMove430)]⟩,
     ⟨(blockIndex 32), (blockIndex 93), mark32, mark93, template105, [
       (EN.Certificate.SharedKeys.v11406, maskMove159), (EN.Certificate.SharedKeys.v15031,
       maskMove430)]⟩] (by checked_rfl)

end Representatives2784

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives2816


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 94), mark32, mark94, template105, [
      (EN.Certificate.SharedKeys.v11406, maskMove160), (EN.Certificate.SharedKeys.v15024,
      maskMove431)]⟩,
     ⟨(blockIndex 32), (blockIndex 95), mark32, mark95, template105, [
       (EN.Certificate.SharedKeys.v11358, maskMove159), (EN.Certificate.SharedKeys.v14971,
       maskMove431)]⟩,
     ⟨(blockIndex 32), (blockIndex 96), mark32, mark96, template105, [
       (EN.Certificate.SharedKeys.v11318, maskMove159), (EN.Certificate.SharedKeys.v14972,
       maskMove430)]⟩,
     ⟨(blockIndex 32), (blockIndex 97), mark32, mark97, template105, [
       (EN.Certificate.SharedKeys.v11358, maskMove160), (EN.Certificate.SharedKeys.v14910,
       maskMove431)]⟩,
     ⟨(blockIndex 32), (blockIndex 98), mark32, mark98, template105, [
       (EN.Certificate.SharedKeys.v11419, maskMove159), (EN.Certificate.SharedKeys.v15043,
       maskMove431)]⟩,
     ⟨(blockIndex 32), (blockIndex 99), mark32, mark99, template105, [
       (EN.Certificate.SharedKeys.v11419, maskMove160), (EN.Certificate.SharedKeys.v15030,
       maskMove431)]⟩,
     ⟨(blockIndex 32), (blockIndex 100), mark32, mark100, template106, [
       (EN.Certificate.SharedKeys.v12612, maskMove187), (EN.Certificate.SharedKeys.v14729,
       maskMove471)]⟩,
     ⟨(blockIndex 32), (blockIndex 101), mark32, mark101, template106, [
       (EN.Certificate.SharedKeys.v12699, maskMove188), (EN.Certificate.SharedKeys.v14747,
       maskMove471)]⟩,
     ⟨(blockIndex 32), (blockIndex 102), mark32, mark102, template106, [
       (EN.Certificate.SharedKeys.v12662, maskMove187), (EN.Certificate.SharedKeys.v14690,
       maskMove471)]⟩,
     ⟨(blockIndex 32), (blockIndex 103), mark32, mark103, template106, [
       (EN.Certificate.SharedKeys.v12683, maskMove187), (EN.Certificate.SharedKeys.v14736,
       maskMove471)]⟩,
     ⟨(blockIndex 32), (blockIndex 104), mark32, mark104, template106, [
       (EN.Certificate.SharedKeys.v12635, maskMove188), (EN.Certificate.SharedKeys.v14754,
       maskMove471)]⟩,
     ⟨(blockIndex 32), (blockIndex 105), mark32, mark105, template106, [
       (EN.Certificate.SharedKeys.v12726, maskMove188), (EN.Certificate.SharedKeys.v14742,
       maskMove472)]⟩,
     ⟨(blockIndex 32), (blockIndex 106), mark32, mark106, template106, [
       (EN.Certificate.SharedKeys.v12733, maskMove187), (EN.Certificate.SharedKeys.v14768,
       maskMove471)]⟩,
     ⟨(blockIndex 32), (blockIndex 107), mark32, mark107, template107, [
       (EN.Certificate.SharedKeys.v13647, maskMove192), (EN.Certificate.SharedKeys.v15149,
       maskMove477)]⟩,
     ⟨(blockIndex 32), (blockIndex 108), mark32, mark108, template107, [
       (EN.Certificate.SharedKeys.v13700, maskMove191), (EN.Certificate.SharedKeys.v15222,
       maskMove479)]⟩,
     ⟨(blockIndex 32), (blockIndex 109), mark32, mark109, template107, [
       (EN.Certificate.SharedKeys.v13747, maskMove191), (EN.Certificate.SharedKeys.v15173,
       maskMove478)]⟩,
     ⟨(blockIndex 32), (blockIndex 110), mark32, mark110, template107, [
       (EN.Certificate.SharedKeys.v13680, maskMove192), (EN.Certificate.SharedKeys.v15141,
       maskMove479)]⟩,
     ⟨(blockIndex 32), (blockIndex 111), mark32, mark111, template107, [
       (EN.Certificate.SharedKeys.v13734, maskMove192), (EN.Certificate.SharedKeys.v15206,
       maskMove479)]⟩,
     ⟨(blockIndex 32), (blockIndex 112), mark32, mark112, template107, [
       (EN.Certificate.SharedKeys.v13793, maskMove192), (EN.Certificate.SharedKeys.v15229,
       maskMove479)]⟩,
     ⟨(blockIndex 32), (blockIndex 113), mark32, mark113, template107, [
       (EN.Certificate.SharedKeys.v13786, maskMove192), (EN.Certificate.SharedKeys.v15165,
       maskMove480)]⟩,
     ⟨(blockIndex 32), (blockIndex 114), mark32, mark114, template107, [
       (EN.Certificate.SharedKeys.v13800, maskMove192), (EN.Certificate.SharedKeys.v15217,
       maskMove479)]⟩,
     ⟨(blockIndex 32), (blockIndex 115), mark32, mark115, template108, [
       (EN.Certificate.SharedKeys.v13162, maskMove203), (EN.Certificate.SharedKeys.v14964,
       maskMove488)]⟩,
     ⟨(blockIndex 32), (blockIndex 116), mark32, mark116, template108, [
       (EN.Certificate.SharedKeys.v13298, maskMove203), (EN.Certificate.SharedKeys.v14983,
       maskMove488)]⟩,
     ⟨(blockIndex 32), (blockIndex 117), mark32, mark117, template108, [
       (EN.Certificate.SharedKeys.v13206, maskMove203), (EN.Certificate.SharedKeys.v14894,
       maskMove488)]⟩,
     ⟨(blockIndex 32), (blockIndex 118), mark32, mark118, template108, [
       (EN.Certificate.SharedKeys.v13251, maskMove203), (EN.Certificate.SharedKeys.v14969,
       maskMove488)]⟩,
     ⟨(blockIndex 32), (blockIndex 119), mark32, mark119, template108, [
       (EN.Certificate.SharedKeys.v13251, maskMove204), (EN.Certificate.SharedKeys.v14902,
       maskMove487)]⟩,
     ⟨(blockIndex 32), (blockIndex 120), mark32, mark120, template108, [
       (EN.Certificate.SharedKeys.v13311, maskMove203), (EN.Certificate.SharedKeys.v14990,
       maskMove488)]⟩,
     ⟨(blockIndex 32), (blockIndex 121), mark32, mark121, template108, [
       (EN.Certificate.SharedKeys.v13311, maskMove204), (EN.Certificate.SharedKeys.v14976,
       maskMove488)]⟩,
     ⟨(blockIndex 32), (blockIndex 122), mark32, mark122, template108, [
       (EN.Certificate.SharedKeys.v13317, maskMove203), (EN.Certificate.SharedKeys.v15004,
       maskMove488)]⟩,
     ⟨(blockIndex 32), (blockIndex 123), mark32, mark123, template109, [
       (EN.Certificate.SharedKeys.v14074, maskMove209), (EN.Certificate.SharedKeys.v15311,
       maskMove493)]⟩,
     ⟨(blockIndex 32), (blockIndex 124), mark32, mark124, template109, [
       (EN.Certificate.SharedKeys.v14220, maskMove209), (EN.Certificate.SharedKeys.v15384,
       maskMove495)]⟩,
     ⟨(blockIndex 32), (blockIndex 125), mark32, mark125, template109, [
       (EN.Certificate.SharedKeys.v14220, maskMove210), (EN.Certificate.SharedKeys.v15335,
       maskMove494)]⟩] (by checked_rfl)

end Representatives2816

namespace Representatives2848


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 126), mark32, mark126, template109, [
      (EN.Certificate.SharedKeys.v14127, maskMove209), (EN.Certificate.SharedKeys.v15303,
      maskMove495)]⟩,
     ⟨(blockIndex 32), (blockIndex 127), mark32, mark127, template109, [
       (EN.Certificate.SharedKeys.v14181, maskMove209), (EN.Certificate.SharedKeys.v15368,
       maskMove495)]⟩,
     ⟨(blockIndex 32), (blockIndex 128), mark32, mark128, template109, [
       (EN.Certificate.SharedKeys.v14127, maskMove210), (EN.Certificate.SharedKeys.v15274,
       maskMove495)]⟩,
     ⟨(blockIndex 32), (blockIndex 129), mark32, mark129, template109, [
       (EN.Certificate.SharedKeys.v14239, maskMove209), (EN.Certificate.SharedKeys.v15391,
       maskMove495)]⟩,
     ⟨(blockIndex 32), (blockIndex 130), mark32, mark130, template109, [
       (EN.Certificate.SharedKeys.v14232, maskMove209), (EN.Certificate.SharedKeys.v15327,
       maskMove496)]⟩,
     ⟨(blockIndex 32), (blockIndex 131), mark32, mark131, template109, [
       (EN.Certificate.SharedKeys.v14239, maskMove210), (EN.Certificate.SharedKeys.v15379,
       maskMove495)]⟩,
     ⟨(blockIndex 32), (blockIndex 132), mark32, mark132, template110, [
       (EN.Certificate.SharedKeys.v02850, maskMove8)]⟩,
     ⟨(blockIndex 32), (blockIndex 133), mark32, mark133, template110, [
       (EN.Certificate.SharedKeys.v02964, maskMove9)]⟩,
     ⟨(blockIndex 32), (blockIndex 134), mark32, mark134, template110, [
       (EN.Certificate.SharedKeys.v02825, maskMove9)]⟩,
     ⟨(blockIndex 32), (blockIndex 135), mark32, mark135, template110, [
       (EN.Certificate.SharedKeys.v02949, maskMove9)]⟩,
     ⟨(blockIndex 32), (blockIndex 136), mark32, mark136, template110, [
       (EN.Certificate.SharedKeys.v02985, maskMove9)]⟩,
     ⟨(blockIndex 33), (blockIndex 33), mark33, mark33, template97, [
       (EN.Certificate.SharedKeys.v08065, maskMove82), (EN.Certificate.SharedKeys.v13347,
       maskMove351)]⟩,
     ⟨(blockIndex 33), (blockIndex 49), mark33, mark49, template98, [
       (EN.Certificate.SharedKeys.v10275, maskMove93), (EN.Certificate.SharedKeys.v13779,
       maskMove361)]⟩,
     ⟨(blockIndex 33), (blockIndex 52), mark33, mark52, template99, [
       (EN.Certificate.SharedKeys.v07940, maskMove108), (EN.Certificate.SharedKeys.v11377,
       maskMove375)]⟩,
     ⟨(blockIndex 33), (blockIndex 53), mark33, mark53, template99, [
       (EN.Certificate.SharedKeys.v08032, maskMove108), (EN.Certificate.SharedKeys.v11437,
       maskMove375)]⟩,
     ⟨(blockIndex 33), (blockIndex 54), mark33, mark54, template99, [
       (EN.Certificate.SharedKeys.v07902, maskMove108), (EN.Certificate.SharedKeys.v11290,
       maskMove376)]⟩,
     ⟨(blockIndex 33), (blockIndex 55), mark33, mark55, template99, [
       (EN.Certificate.SharedKeys.v08005, maskMove108), (EN.Certificate.SharedKeys.v11410,
       maskMove376)]⟩,
     ⟨(blockIndex 33), (blockIndex 56), mark33, mark56, template99, [
       (EN.Certificate.SharedKeys.v08012, maskMove109), (EN.Certificate.SharedKeys.v11376,
       maskMove376)]⟩,
     ⟨(blockIndex 33), (blockIndex 57), mark33, mark57, template99, [
       (EN.Certificate.SharedKeys.v08045, maskMove108), (EN.Certificate.SharedKeys.v11457,
       maskMove376)]⟩,
     ⟨(blockIndex 33), (blockIndex 58), mark33, mark58, template99, [
       (EN.Certificate.SharedKeys.v08051, maskMove108), (EN.Certificate.SharedKeys.v11436,
       maskMove376)]⟩,
     ⟨(blockIndex 33), (blockIndex 59), mark33, mark59, template100, [
       (EN.Certificate.SharedKeys.v10792, maskMove112), (EN.Certificate.SharedKeys.v14147,
       maskMove379)]⟩,
     ⟨(blockIndex 33), (blockIndex 60), mark33, mark60, template100, [
       (EN.Certificate.SharedKeys.v10888, maskMove113), (EN.Certificate.SharedKeys.v14258,
       maskMove379)]⟩,
     ⟨(blockIndex 33), (blockIndex 61), mark33, mark61, template100, [
       (EN.Certificate.SharedKeys.v10915, maskMove112), (EN.Certificate.SharedKeys.v14291,
       maskMove380)]⟩,
     ⟨(blockIndex 33), (blockIndex 62), mark33, mark62, template100, [
       (EN.Certificate.SharedKeys.v10777, maskMove113), (EN.Certificate.SharedKeys.v14086,
       maskMove380)]⟩,
     ⟨(blockIndex 33), (blockIndex 63), mark33, mark63, template100, [
       (EN.Certificate.SharedKeys.v10870, maskMove112), (EN.Certificate.SharedKeys.v14225,
       maskMove380)]⟩,
     ⟨(blockIndex 33), (blockIndex 64), mark33, mark64, template100, [
       (EN.Certificate.SharedKeys.v10822, maskMove113), (EN.Certificate.SharedKeys.v14146,
       maskMove380)]⟩,
     ⟨(blockIndex 33), (blockIndex 65), mark33, mark65, template100, [
       (EN.Certificate.SharedKeys.v10921, maskMove113), (EN.Certificate.SharedKeys.v14285,
       maskMove380)]⟩,
     ⟨(blockIndex 33), (blockIndex 66), mark33, mark66, template100, [
       (EN.Certificate.SharedKeys.v10902, maskMove113), (EN.Certificate.SharedKeys.v14257,
       maskMove380)]⟩,
     ⟨(blockIndex 33), (blockIndex 67), mark33, mark67, template101, [
       (EN.Certificate.SharedKeys.v02915, maskMove8)]⟩,
     ⟨(blockIndex 33), (blockIndex 68), mark33, mark68, template102, [
       (EN.Certificate.SharedKeys.v08730, maskMove140), (EN.Certificate.SharedKeys.v13548,
       maskMove406)]⟩,
     ⟨(blockIndex 33), (blockIndex 69), mark33, mark69, template101, [
       (EN.Certificate.SharedKeys.v03041, maskMove9)]⟩,
     ⟨(blockIndex 33), (blockIndex 70), mark33, mark70, template102, [
       (EN.Certificate.SharedKeys.v08751, maskMove140), (EN.Certificate.SharedKeys.v13562,
       maskMove406)]⟩] (by checked_rfl)

end Representatives2848

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives2880


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 71), mark33, mark71, template101, [
      (EN.Certificate.SharedKeys.v02889, maskMove9)]⟩,
     ⟨(blockIndex 33), (blockIndex 72), mark33, mark72, template102, [
       (EN.Certificate.SharedKeys.v08737, maskMove140), (EN.Certificate.SharedKeys.v13555,
       maskMove406)]⟩,
     ⟨(blockIndex 33), (blockIndex 73), mark33, mark73, template101, [
       (EN.Certificate.SharedKeys.v03012, maskMove8)]⟩,
     ⟨(blockIndex 33), (blockIndex 74), mark33, mark74, template102, [
       (EN.Certificate.SharedKeys.v08667, maskMove140), (EN.Certificate.SharedKeys.v13468,
       maskMove406)]⟩,
     ⟨(blockIndex 33), (blockIndex 75), mark33, mark75, template101, [
       (EN.Certificate.SharedKeys.v03062, maskMove9)]⟩,
     ⟨(blockIndex 33), (blockIndex 76), mark33, mark76, template102, [
       (EN.Certificate.SharedKeys.v08716, maskMove140), (EN.Certificate.SharedKeys.v13522,
       maskMove406)]⟩,
     ⟨(blockIndex 33), (blockIndex 77), mark33, mark77, template102, [
       (EN.Certificate.SharedKeys.v08723, maskMove140), (EN.Certificate.SharedKeys.v13529,
       maskMove406)]⟩,
     ⟨(blockIndex 33), (blockIndex 78), mark33, mark78, template103, [
       (EN.Certificate.SharedKeys.v10466, maskMove143), (EN.Certificate.SharedKeys.v14719,
       maskMove410)]⟩,
     ⟨(blockIndex 33), (blockIndex 79), mark33, mark79, template103, [
       (EN.Certificate.SharedKeys.v10522, maskMove143), (EN.Certificate.SharedKeys.v14850,
       maskMove410)]⟩,
     ⟨(blockIndex 33), (blockIndex 80), mark33, mark80, template103, [
       (EN.Certificate.SharedKeys.v10571, maskMove143), (EN.Certificate.SharedKeys.v14772,
       maskMove410)]⟩,
     ⟨(blockIndex 33), (blockIndex 81), mark33, mark81, template103, [
       (EN.Certificate.SharedKeys.v10676, maskMove143), (EN.Certificate.SharedKeys.v14824,
       maskMove411)]⟩,
     ⟨(blockIndex 33), (blockIndex 82), mark33, mark82, template103, [
       (EN.Certificate.SharedKeys.v10648, maskMove143), (EN.Certificate.SharedKeys.v14778,
       maskMove411)]⟩,
     ⟨(blockIndex 33), (blockIndex 83), mark33, mark83, template103, [
       (EN.Certificate.SharedKeys.v10711, maskMove143), (EN.Certificate.SharedKeys.v14875,
       maskMove410)]⟩,
     ⟨(blockIndex 33), (blockIndex 84), mark33, mark84, template103, [
       (EN.Certificate.SharedKeys.v10718, maskMove143), (EN.Certificate.SharedKeys.v14868,
       maskMove410)]⟩,
     ⟨(blockIndex 33), (blockIndex 85), mark33, mark85, template104, [
       (EN.Certificate.SharedKeys.v10103, maskMove149), (EN.Certificate.SharedKeys.v14632,
       maskMove419)]⟩,
     ⟨(blockIndex 33), (blockIndex 86), mark33, mark86, template104, [
       (EN.Certificate.SharedKeys.v10195, maskMove150), (EN.Certificate.SharedKeys.v14640,
       maskMove426)]⟩,
     ⟨(blockIndex 33), (blockIndex 87), mark33, mark87, template104, [
       (EN.Certificate.SharedKeys.v10128, maskMove150), (EN.Certificate.SharedKeys.v14616,
       maskMove426)]⟩,
     ⟨(blockIndex 33), (blockIndex 88), mark33, mark88, template104, [
       (EN.Certificate.SharedKeys.v10088, maskMove150), (EN.Certificate.SharedKeys.v14618,
       maskMove423)]⟩,
     ⟨(blockIndex 33), (blockIndex 89), mark33, mark89, template104, [
       (EN.Certificate.SharedKeys.v10169, maskMove149), (EN.Certificate.SharedKeys.v14630,
       maskMove422)]⟩,
     ⟨(blockIndex 33), (blockIndex 90), mark33, mark90, template104, [
       (EN.Certificate.SharedKeys.v10182, maskMove150), (EN.Certificate.SharedKeys.v14635,
       maskMove426)]⟩,
     ⟨(blockIndex 33), (blockIndex 91), mark33, mark91, template104, [
       (EN.Certificate.SharedKeys.v10189, maskMove150), (EN.Certificate.SharedKeys.v14641,
       maskMove423)]⟩,
     ⟨(blockIndex 33), (blockIndex 92), mark33, mark92, template105, [
       (EN.Certificate.SharedKeys.v11299, maskMove159), (EN.Certificate.SharedKeys.v14953,
       maskMove430)]⟩,
     ⟨(blockIndex 33), (blockIndex 93), mark33, mark93, template105, [
       (EN.Certificate.SharedKeys.v11446, maskMove159), (EN.Certificate.SharedKeys.v15100,
       maskMove430)]⟩,
     ⟨(blockIndex 33), (blockIndex 94), mark33, mark94, template105, [
       (EN.Certificate.SharedKeys.v11453, maskMove160), (EN.Certificate.SharedKeys.v15067,
       maskMove431)]⟩,
     ⟨(blockIndex 33), (blockIndex 95), mark33, mark95, template105, [
       (EN.Certificate.SharedKeys.v11386, maskMove159), (EN.Certificate.SharedKeys.v15013,
       maskMove431)]⟩,
     ⟨(blockIndex 33), (blockIndex 96), mark33, mark96, template105, [
       (EN.Certificate.SharedKeys.v11338, maskMove159), (EN.Certificate.SharedKeys.v15014,
       maskMove430)]⟩,
     ⟨(blockIndex 33), (blockIndex 97), mark33, mark97, template105, [
       (EN.Certificate.SharedKeys.v11393, maskMove160), (EN.Certificate.SharedKeys.v14952,
       maskMove431)]⟩,
     ⟨(blockIndex 33), (blockIndex 98), mark33, mark98, template105, [
       (EN.Certificate.SharedKeys.v11473, maskMove159), (EN.Certificate.SharedKeys.v15124,
       maskMove431)]⟩,
     ⟨(blockIndex 33), (blockIndex 99), mark33, mark99, template105, [
       (EN.Certificate.SharedKeys.v11479, maskMove159), (EN.Certificate.SharedKeys.v15099,
       maskMove431)]⟩,
     ⟨(blockIndex 33), (blockIndex 100), mark33, mark100, template106, [
       (EN.Certificate.SharedKeys.v12630, maskMove188), (EN.Certificate.SharedKeys.v14802,
       maskMove472)]⟩,
     ⟨(blockIndex 33), (blockIndex 101), mark33, mark101, template106, [
       (EN.Certificate.SharedKeys.v12603, maskMove188), (EN.Certificate.SharedKeys.v14788,
       maskMove472)]⟩,
     ⟨(blockIndex 33), (blockIndex 102), mark33, mark102, template106, [
       (EN.Certificate.SharedKeys.v12596, maskMove188), (EN.Certificate.SharedKeys.v14696,
       maskMove472)]⟩] (by checked_rfl)

end Representatives2880

namespace Representatives2912


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 103), mark33, mark103, template106, [
      (EN.Certificate.SharedKeys.v12617, maskMove188), (EN.Certificate.SharedKeys.v14795,
      maskMove472)]⟩,
     ⟨(blockIndex 33), (blockIndex 104), mark33, mark104, template106, [
       (EN.Certificate.SharedKeys.v12589, maskMove188), (EN.Certificate.SharedKeys.v14781,
       maskMove472)]⟩,
     ⟨(blockIndex 33), (blockIndex 105), mark33, mark105, template106, [
       (EN.Certificate.SharedKeys.v12610, maskMove188), (EN.Certificate.SharedKeys.v14728,
       maskMove472)]⟩,
     ⟨(blockIndex 33), (blockIndex 106), mark33, mark106, template106, [
       (EN.Certificate.SharedKeys.v12624, maskMove188), (EN.Certificate.SharedKeys.v14820,
       maskMove472)]⟩,
     ⟨(blockIndex 33), (blockIndex 107), mark33, mark107, template107, [
       (EN.Certificate.SharedKeys.v13655, maskMove191), (EN.Certificate.SharedKeys.v15194,
       maskMove477)]⟩,
     ⟨(blockIndex 33), (blockIndex 108), mark33, mark108, template107, [
       (EN.Certificate.SharedKeys.v13707, maskMove191), (EN.Certificate.SharedKeys.v15247,
       maskMove479)]⟩,
     ⟨(blockIndex 33), (blockIndex 109), mark33, mark109, template107, [
       (EN.Certificate.SharedKeys.v13754, maskMove191), (EN.Certificate.SharedKeys.v15194,
       maskMove478)]⟩,
     ⟨(blockIndex 33), (blockIndex 110), mark33, mark110, template107, [
       (EN.Certificate.SharedKeys.v13713, maskMove192), (EN.Certificate.SharedKeys.v15186,
       maskMove479)]⟩,
     ⟨(blockIndex 33), (blockIndex 111), mark33, mark111, template107, [
       (EN.Certificate.SharedKeys.v13760, maskMove192), (EN.Certificate.SharedKeys.v15237,
       maskMove477)]⟩,
     ⟨(blockIndex 33), (blockIndex 112), mark33, mark112, template107, [
       (EN.Certificate.SharedKeys.v13808, maskMove191), (EN.Certificate.SharedKeys.v15253,
       maskMove479)]⟩,
     ⟨(blockIndex 33), (blockIndex 113), mark33, mark113, template107, [
       (EN.Certificate.SharedKeys.v13813, maskMove192), (EN.Certificate.SharedKeys.v15186,
       maskMove480)]⟩,
     ⟨(blockIndex 33), (blockIndex 114), mark33, mark114, template107, [
       (EN.Certificate.SharedKeys.v13820, maskMove191), (EN.Certificate.SharedKeys.v15237,
       maskMove478)]⟩,
     ⟨(blockIndex 33), (blockIndex 115), mark33, mark115, template108, [
       (EN.Certificate.SharedKeys.v13181, maskMove203), (EN.Certificate.SharedKeys.v15005,
       maskMove487)]⟩,
     ⟨(blockIndex 33), (blockIndex 116), mark33, mark116, template108, [
       (EN.Certificate.SharedKeys.v13336, maskMove203), (EN.Certificate.SharedKeys.v15078,
       maskMove488)]⟩,
     ⟨(blockIndex 33), (blockIndex 117), mark33, mark117, template108, [
       (EN.Certificate.SharedKeys.v13225, maskMove203), (EN.Certificate.SharedKeys.v14929,
       maskMove488)]⟩,
     ⟨(blockIndex 33), (blockIndex 118), mark33, mark118, template108, [
       (EN.Certificate.SharedKeys.v13272, maskMove203), (EN.Certificate.SharedKeys.v15035,
       maskMove488)]⟩,
     ⟨(blockIndex 33), (blockIndex 119), mark33, mark119, template108, [
       (EN.Certificate.SharedKeys.v13279, maskMove204), (EN.Certificate.SharedKeys.v14944,
       maskMove487)]⟩,
     ⟨(blockIndex 33), (blockIndex 120), mark33, mark120, template108, [
       (EN.Certificate.SharedKeys.v13368, maskMove203), (EN.Certificate.SharedKeys.v15104,
       maskMove488)]⟩,
     ⟨(blockIndex 33), (blockIndex 121), mark33, mark121, template108, [
       (EN.Certificate.SharedKeys.v13374, maskMove203), (EN.Certificate.SharedKeys.v15059,
       maskMove488)]⟩,
     ⟨(blockIndex 33), (blockIndex 122), mark33, mark122, template108, [
       (EN.Certificate.SharedKeys.v13381, maskMove203), (EN.Certificate.SharedKeys.v15111,
       maskMove488)]⟩,
     ⟨(blockIndex 33), (blockIndex 123), mark33, mark123, template109, [
       (EN.Certificate.SharedKeys.v14100, maskMove209), (EN.Certificate.SharedKeys.v15356,
       maskMove493)]⟩,
     ⟨(blockIndex 33), (blockIndex 124), mark33, mark124, template109, [
       (EN.Certificate.SharedKeys.v14273, maskMove209), (EN.Certificate.SharedKeys.v15409,
       maskMove495)]⟩,
     ⟨(blockIndex 33), (blockIndex 125), mark33, mark125, template109, [
       (EN.Certificate.SharedKeys.v14280, maskMove210), (EN.Certificate.SharedKeys.v15356,
       maskMove494)]⟩,
     ⟨(blockIndex 33), (blockIndex 126), mark33, mark126, template109, [
       (EN.Certificate.SharedKeys.v14162, maskMove209), (EN.Certificate.SharedKeys.v15348,
       maskMove495)]⟩,
     ⟨(blockIndex 33), (blockIndex 127), mark33, mark127, template109, [
       (EN.Certificate.SharedKeys.v14207, maskMove209), (EN.Certificate.SharedKeys.v15399,
       maskMove493)]⟩,
     ⟨(blockIndex 33), (blockIndex 128), mark33, mark128, template109, [
       (EN.Certificate.SharedKeys.v14169, maskMove210), (EN.Certificate.SharedKeys.v15285,
       maskMove495)]⟩,
     ⟨(blockIndex 33), (blockIndex 129), mark33, mark129, template109, [
       (EN.Certificate.SharedKeys.v14319, maskMove209), (EN.Certificate.SharedKeys.v15415,
       maskMove495)]⟩,
     ⟨(blockIndex 33), (blockIndex 130), mark33, mark130, template109, [
       (EN.Certificate.SharedKeys.v14312, maskMove209), (EN.Certificate.SharedKeys.v15348,
       maskMove496)]⟩,
     ⟨(blockIndex 33), (blockIndex 131), mark33, mark131, template109, [
       (EN.Certificate.SharedKeys.v14325, maskMove209), (EN.Certificate.SharedKeys.v15399,
       maskMove494)]⟩,
     ⟨(blockIndex 33), (blockIndex 132), mark33, mark132, template110, [
       (EN.Certificate.SharedKeys.v02913, maskMove8)]⟩,
     ⟨(blockIndex 33), (blockIndex 133), mark33, mark133, template110, [
       (EN.Certificate.SharedKeys.v03040, maskMove9)]⟩,
     ⟨(blockIndex 33), (blockIndex 134), mark33, mark134, template110, [
       (EN.Certificate.SharedKeys.v02888, maskMove9)]⟩] (by checked_rfl)

end Representatives2912

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives2944


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 135), mark33, mark135, template110, [
      (EN.Certificate.SharedKeys.v03010, maskMove8)]⟩,
     ⟨(blockIndex 33), (blockIndex 136), mark33, mark136, template110, [
       (EN.Certificate.SharedKeys.v03061, maskMove9)]⟩,
     ⟨(blockIndex 52), (blockIndex 52), mark52, mark52, template111, [
       (EN.Certificate.SharedKeys.v04476, maskMove114), (EN.Certificate.SharedKeys.v08199,
       maskMove381)]⟩,
     ⟨(blockIndex 52), (blockIndex 53), mark52, mark53, template111, [
       (EN.Certificate.SharedKeys.v04486, maskMove114), (EN.Certificate.SharedKeys.v08210,
       maskMove381)]⟩,
     ⟨(blockIndex 52), (blockIndex 54), mark52, mark54, template111, [
       (EN.Certificate.SharedKeys.v04471, maskMove114), (EN.Certificate.SharedKeys.v08149,
       maskMove381)]⟩,
     ⟨(blockIndex 52), (blockIndex 55), mark52, mark55, template111, [
       (EN.Certificate.SharedKeys.v04481, maskMove115), (EN.Certificate.SharedKeys.v08204,
       maskMove384)]⟩,
     ⟨(blockIndex 52), (blockIndex 56), mark52, mark56, template111, [
       (EN.Certificate.SharedKeys.v04481, maskMove116), (EN.Certificate.SharedKeys.v08170,
       maskMove382)]⟩,
     ⟨(blockIndex 52), (blockIndex 57), mark52, mark57, template111, [
       (EN.Certificate.SharedKeys.v04490, maskMove117), (EN.Certificate.SharedKeys.v08214,
       maskMove386)]⟩,
     ⟨(blockIndex 52), (blockIndex 58), mark52, mark58, template111, [
       (EN.Certificate.SharedKeys.v04490, maskMove118), (EN.Certificate.SharedKeys.v08186,
       maskMove383)]⟩,
     ⟨(blockIndex 52), (blockIndex 59), mark52, mark59, template112, [
       (EN.Certificate.SharedKeys.v08160, maskMove123), (EN.Certificate.SharedKeys.v11683,
       maskMove388)]⟩,
     ⟨(blockIndex 52), (blockIndex 60), mark52, mark60, template112, [
       (EN.Certificate.SharedKeys.v08178, maskMove123), (EN.Certificate.SharedKeys.v11703,
       maskMove388)]⟩,
     ⟨(blockIndex 52), (blockIndex 61), mark52, mark61, template112, [
       (EN.Certificate.SharedKeys.v08194, maskMove123), (EN.Certificate.SharedKeys.v11721,
       maskMove388)]⟩,
     ⟨(blockIndex 52), (blockIndex 62), mark52, mark62, template112, [
       (EN.Certificate.SharedKeys.v08144, maskMove123), (EN.Certificate.SharedKeys.v11620,
       maskMove388)]⟩,
     ⟨(blockIndex 52), (blockIndex 63), mark52, mark63, template112, [
       (EN.Certificate.SharedKeys.v08172, maskMove123), (EN.Certificate.SharedKeys.v11696,
       maskMove388)]⟩,
     ⟨(blockIndex 52), (blockIndex 64), mark52, mark64, template112, [
       (EN.Certificate.SharedKeys.v08165, maskMove127), (EN.Certificate.SharedKeys.v11645,
       maskMove388)]⟩,
     ⟨(blockIndex 52), (blockIndex 65), mark52, mark65, template112, [
       (EN.Certificate.SharedKeys.v08188, maskMove123), (EN.Certificate.SharedKeys.v11714,
       maskMove388)]⟩,
     ⟨(blockIndex 52), (blockIndex 66), mark52, mark66, template112, [
       (EN.Certificate.SharedKeys.v08182, maskMove129), (EN.Certificate.SharedKeys.v11663,
       maskMove389)]⟩,
     ⟨(blockIndex 52), (blockIndex 67), mark52, mark67, template113, [
       (EN.Certificate.SharedKeys.v01780, maskMove15)]⟩,
     ⟨(blockIndex 52), (blockIndex 68), mark52, mark68, template114, [
       (EN.Certificate.SharedKeys.v07530, maskMove161), (EN.Certificate.SharedKeys.v11048,
       maskMove432)]⟩,
     ⟨(blockIndex 52), (blockIndex 69), mark52, mark69, template113, [
       (EN.Certificate.SharedKeys.v01812, maskMove15)]⟩,
     ⟨(blockIndex 52), (blockIndex 70), mark52, mark70, template114, [
       (EN.Certificate.SharedKeys.v07543, maskMove161), (EN.Certificate.SharedKeys.v11054,
       maskMove432)]⟩,
     ⟨(blockIndex 52), (blockIndex 71), mark52, mark71, template113, [
       (EN.Certificate.SharedKeys.v01764, maskMove15)]⟩,
     ⟨(blockIndex 52), (blockIndex 72), mark52, mark72, template114, [
       (EN.Certificate.SharedKeys.v07487, maskMove161), (EN.Certificate.SharedKeys.v10984,
       maskMove432)]⟩,
     ⟨(blockIndex 52), (blockIndex 73), mark52, mark73, template113, [
       (EN.Certificate.SharedKeys.v01797, maskMove14)]⟩,
     ⟨(blockIndex 52), (blockIndex 74), mark52, mark74, template114, [
       (EN.Certificate.SharedKeys.v07505, maskMove161), (EN.Certificate.SharedKeys.v11009,
       maskMove432)]⟩,
     ⟨(blockIndex 52), (blockIndex 75), mark52, mark75, template113, [
       (EN.Certificate.SharedKeys.v01825, maskMove14)]⟩,
     ⟨(blockIndex 52), (blockIndex 76), mark52, mark76, template114, [
       (EN.Certificate.SharedKeys.v07517, maskMove162), (EN.Certificate.SharedKeys.v11027,
       maskMove434)]⟩,
     ⟨(blockIndex 52), (blockIndex 77), mark52, mark77, template114, [
       (EN.Certificate.SharedKeys.v07554, maskMove161), (EN.Certificate.SharedKeys.v11059,
       maskMove432)]⟩,
     ⟨(blockIndex 52), (blockIndex 78), mark52, mark78, template115, [
       (EN.Certificate.SharedKeys.v10998, maskMove169), (EN.Certificate.SharedKeys.v11789,
       maskMove437)]⟩,
     ⟨(blockIndex 52), (blockIndex 79), mark52, mark79, template115, [
       (EN.Certificate.SharedKeys.v11018, maskMove169), (EN.Certificate.SharedKeys.v11801,
       maskMove437)]⟩,
     ⟨(blockIndex 52), (blockIndex 80), mark52, mark80, template115, [
       (EN.Certificate.SharedKeys.v11036, maskMove169), (EN.Certificate.SharedKeys.v11811,
       maskMove437)]⟩,
     ⟨(blockIndex 52), (blockIndex 81), mark52, mark81, template115, [
       (EN.Certificate.SharedKeys.v10979, maskMove169), (EN.Certificate.SharedKeys.v11778,
       maskMove437)]⟩] (by checked_rfl)

end Representatives2944

namespace Representatives2976


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 82), mark52, mark82, template115, [
      (EN.Certificate.SharedKeys.v11004, maskMove171), (EN.Certificate.SharedKeys.v11795,
      maskMove438)]⟩,
     ⟨(blockIndex 52), (blockIndex 83), mark52, mark83, template115, [
       (EN.Certificate.SharedKeys.v11023, maskMove172), (EN.Certificate.SharedKeys.v11806,
       maskMove440)]⟩,
     ⟨(blockIndex 52), (blockIndex 84), mark52, mark84, template115, [
       (EN.Certificate.SharedKeys.v11043, maskMove169), (EN.Certificate.SharedKeys.v11818,
       maskMove437)]⟩,
     ⟨(blockIndex 52), (blockIndex 85), mark52, mark85, template116, [
       (EN.Certificate.SharedKeys.v07983, maskMove175), (EN.Certificate.SharedKeys.v11396,
       maskMove448)]⟩,
     ⟨(blockIndex 52), (blockIndex 86), mark52, mark86, template116, [
       (EN.Certificate.SharedKeys.v08003, maskMove175), (EN.Certificate.SharedKeys.v11409,
       maskMove448)]⟩,
     ⟨(blockIndex 52), (blockIndex 87), mark52, mark87, template116, [
       (EN.Certificate.SharedKeys.v07887, maskMove175), (EN.Certificate.SharedKeys.v11276,
       maskMove448)]⟩,
     ⟨(blockIndex 52), (blockIndex 88), mark52, mark88, template116, [
       (EN.Certificate.SharedKeys.v07925, maskMove175), (EN.Certificate.SharedKeys.v11354,
       maskMove448)]⟩,
     ⟨(blockIndex 52), (blockIndex 89), mark52, mark89, template116, [
       (EN.Certificate.SharedKeys.v07957, maskMove175), (EN.Certificate.SharedKeys.v11315,
       maskMove448)]⟩,
     ⟨(blockIndex 52), (blockIndex 90), mark52, mark90, template116, [
       (EN.Certificate.SharedKeys.v07996, maskMove175), (EN.Certificate.SharedKeys.v11402,
       maskMove448)]⟩,
     ⟨(blockIndex 52), (blockIndex 91), mark52, mark91, template116, [
       (EN.Certificate.SharedKeys.v08017, maskMove175), (EN.Certificate.SharedKeys.v11415,
       maskMove448)]⟩,
     ⟨(blockIndex 52), (blockIndex 92), mark52, mark92, template117, [
       (EN.Certificate.SharedKeys.v11343, maskMove179), (EN.Certificate.SharedKeys.v11861,
       maskMove452)]⟩,
     ⟨(blockIndex 52), (blockIndex 93), mark52, mark93, template117, [
       (EN.Certificate.SharedKeys.v11363, maskMove179), (EN.Certificate.SharedKeys.v11871,
       maskMove452)]⟩,
     ⟨(blockIndex 52), (blockIndex 94), mark52, mark94, template117, [
       (EN.Certificate.SharedKeys.v11384, maskMove179), (EN.Certificate.SharedKeys.v11871,
       maskMove453)]⟩,
     ⟨(blockIndex 52), (blockIndex 95), mark52, mark95, template117, [
       (EN.Certificate.SharedKeys.v11271, maskMove179), (EN.Certificate.SharedKeys.v11843,
       maskMove452)]⟩,
     ⟨(blockIndex 52), (blockIndex 96), mark52, mark96, template117, [
       (EN.Certificate.SharedKeys.v11349, maskMove180), (EN.Certificate.SharedKeys.v11866,
       maskMove454)]⟩,
     ⟨(blockIndex 52), (blockIndex 97), mark52, mark97, template117, [
       (EN.Certificate.SharedKeys.v11310, maskMove179), (EN.Certificate.SharedKeys.v11843,
       maskMove453)]⟩,
     ⟨(blockIndex 52), (blockIndex 98), mark52, mark98, template117, [
       (EN.Certificate.SharedKeys.v11370, maskMove179), (EN.Certificate.SharedKeys.v11878,
       maskMove452)]⟩,
     ⟨(blockIndex 52), (blockIndex 99), mark52, mark99, template117, [
       (EN.Certificate.SharedKeys.v11391, maskMove179), (EN.Certificate.SharedKeys.v11878,
       maskMove453)]⟩,
     ⟨(blockIndex 52), (blockIndex 100), mark52, mark100, template118, [
       (EN.Certificate.SharedKeys.v08043, maskMove211), (EN.Certificate.SharedKeys.v11456,
       maskMove497)]⟩,
     ⟨(blockIndex 52), (blockIndex 101), mark52, mark101, template118, [
       (EN.Certificate.SharedKeys.v08003, maskMove211), (EN.Certificate.SharedKeys.v11409,
       maskMove497)]⟩,
     ⟨(blockIndex 52), (blockIndex 102), mark52, mark102, template118, [
       (EN.Certificate.SharedKeys.v07900, maskMove211), (EN.Certificate.SharedKeys.v11289,
       maskMove497)]⟩,
     ⟨(blockIndex 52), (blockIndex 103), mark52, mark103, template118, [
       (EN.Certificate.SharedKeys.v08030, maskMove211), (EN.Certificate.SharedKeys.v11435,
       maskMove497)]⟩,
     ⟨(blockIndex 52), (blockIndex 104), mark52, mark104, template118, [
       (EN.Certificate.SharedKeys.v07938, maskMove211), (EN.Certificate.SharedKeys.v11375,
       maskMove497)]⟩,
     ⟨(blockIndex 52), (blockIndex 105), mark52, mark105, template118, [
       (EN.Certificate.SharedKeys.v07970, maskMove211), (EN.Certificate.SharedKeys.v11328,
       maskMove497)]⟩,
     ⟨(blockIndex 52), (blockIndex 106), mark52, mark106, template118, [
       (EN.Certificate.SharedKeys.v08056, maskMove211), (EN.Certificate.SharedKeys.v11462,
       maskMove497)]⟩,
     ⟨(blockIndex 52), (blockIndex 107), mark52, mark107, template119, [
       (EN.Certificate.SharedKeys.v11424, maskMove215), (EN.Certificate.SharedKeys.v11884,
       maskMove501)]⟩,
     ⟨(blockIndex 52), (blockIndex 108), mark52, mark108, template119, [
       (EN.Certificate.SharedKeys.v11363, maskMove215), (EN.Certificate.SharedKeys.v11871,
       maskMove501)]⟩,
     ⟨(blockIndex 52), (blockIndex 109), mark52, mark109, template119, [
       (EN.Certificate.SharedKeys.v11444, maskMove215), (EN.Certificate.SharedKeys.v11896,
       maskMove501)]⟩,
     ⟨(blockIndex 52), (blockIndex 110), mark52, mark110, template119, [
       (EN.Certificate.SharedKeys.v11284, maskMove215), (EN.Certificate.SharedKeys.v11849,
       maskMove501)]⟩,
     ⟨(blockIndex 52), (blockIndex 111), mark52, mark111, template119, [
       (EN.Certificate.SharedKeys.v11430, maskMove216), (EN.Certificate.SharedKeys.v11890,
       maskMove504)]⟩,
     ⟨(blockIndex 52), (blockIndex 112), mark52, mark112, template119, [
       (EN.Certificate.SharedKeys.v11369, maskMove216), (EN.Certificate.SharedKeys.v11877,
       maskMove504)]⟩,
     ⟨(blockIndex 52), (blockIndex 113), mark52, mark113, template119, [
       (EN.Certificate.SharedKeys.v11323, maskMove215), (EN.Certificate.SharedKeys.v11855,
       maskMove503)]⟩] (by checked_rfl)

end Representatives2976

end EN.Certificate.ReplayFlagActions.Block338
end

section
namespace EN.Certificate.ReplayFlagActions.Block338

namespace Representatives3008


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 114), mark52, mark114, template119, [
      (EN.Certificate.SharedKeys.v11451, maskMove215), (EN.Certificate.SharedKeys.v11901,
      maskMove506)]⟩,
     ⟨(blockIndex 52), (blockIndex 115), mark52, mark115, template120, [
       (EN.Certificate.SharedKeys.v08199, maskMove219), (EN.Certificate.SharedKeys.v11733,
       maskMove515)]⟩,
     ⟨(blockIndex 52), (blockIndex 116), mark52, mark116, template120, [
       (EN.Certificate.SharedKeys.v08210, maskMove219), (EN.Certificate.SharedKeys.v11739,
       maskMove515)]⟩,
     ⟨(blockIndex 52), (blockIndex 117), mark52, mark117, template120, [
       (EN.Certificate.SharedKeys.v08149, maskMove219), (EN.Certificate.SharedKeys.v11625,
       maskMove515)]⟩,
     ⟨(blockIndex 52), (blockIndex 118), mark52, mark118, template120, [
       (EN.Certificate.SharedKeys.v08170, maskMove219), (EN.Certificate.SharedKeys.v11694,
       maskMove515)]⟩,
     ⟨(blockIndex 52), (blockIndex 119), mark52, mark119, template120, [
       (EN.Certificate.SharedKeys.v08170, maskMove220), (EN.Certificate.SharedKeys.v11650,
       maskMove515)]⟩,
     ⟨(blockIndex 52), (blockIndex 120), mark52, mark120, template120, [
       (EN.Certificate.SharedKeys.v08186, maskMove221), (EN.Certificate.SharedKeys.v11712,
       maskMove517)]⟩,
     ⟨(blockIndex 52), (blockIndex 121), mark52, mark121, template120, [
       (EN.Certificate.SharedKeys.v08186, maskMove222), (EN.Certificate.SharedKeys.v11668,
       maskMove517)]⟩,
     ⟨(blockIndex 52), (blockIndex 122), mark52, mark122, template120, [
       (EN.Certificate.SharedKeys.v08219, maskMove219), (EN.Certificate.SharedKeys.v11744,
       maskMove515)]⟩,
     ⟨(blockIndex 52), (blockIndex 123), mark52, mark123, template121, [
       (EN.Certificate.SharedKeys.v11683, maskMove236), (EN.Certificate.SharedKeys.v11925,
       maskMove523)]⟩,
     ⟨(blockIndex 52), (blockIndex 124), mark52, mark124, template121, [
       (EN.Certificate.SharedKeys.v11703, maskMove236), (EN.Certificate.SharedKeys.v11935,
       maskMove523)]⟩,
     ⟨(blockIndex 52), (blockIndex 125), mark52, mark125, template121, [
       (EN.Certificate.SharedKeys.v11721, maskMove236), (EN.Certificate.SharedKeys.v11935,
       maskMove524)]⟩,
     ⟨(blockIndex 52), (blockIndex 126), mark52, mark126, template121, [
       (EN.Certificate.SharedKeys.v11620, maskMove236), (EN.Certificate.SharedKeys.v11914,
       maskMove523)]⟩,
     ⟨(blockIndex 52), (blockIndex 127), mark52, mark127, template121, [
       (EN.Certificate.SharedKeys.v11689, maskMove238), (EN.Certificate.SharedKeys.v11930,
       maskMove526)]⟩,
     ⟨(blockIndex 52), (blockIndex 128), mark52, mark128, template121, [
       (EN.Certificate.SharedKeys.v11645, maskMove236), (EN.Certificate.SharedKeys.v11914,
       maskMove524)]⟩,
     ⟨(blockIndex 52), (blockIndex 129), mark52, mark129, template121, [
       (EN.Certificate.SharedKeys.v11708, maskMove239), (EN.Certificate.SharedKeys.v11940,
       maskMove530)]⟩,
     ⟨(blockIndex 52), (blockIndex 130), mark52, mark130, template121, [
       (EN.Certificate.SharedKeys.v11663, maskMove237), (EN.Certificate.SharedKeys.v11920,
       maskMove525)]⟩,
     ⟨(blockIndex 52), (blockIndex 131), mark52, mark131, template121, [
       (EN.Certificate.SharedKeys.v11728, maskMove236), (EN.Certificate.SharedKeys.v11940,
       maskMove531)]⟩,
     ⟨(blockIndex 52), (blockIndex 132), mark52, mark132, template122, [
       (EN.Certificate.SharedKeys.v01779, maskMove14)]⟩,
     ⟨(blockIndex 52), (blockIndex 133), mark52, mark133, template122, [
       (EN.Certificate.SharedKeys.v01811, maskMove14)]⟩,
     ⟨(blockIndex 52), (blockIndex 134), mark52, mark134, template122, [
       (EN.Certificate.SharedKeys.v01763, maskMove14)]⟩,
     ⟨(blockIndex 52), (blockIndex 135), mark52, mark135, template122, [
       (EN.Certificate.SharedKeys.v01794, maskMove18)]⟩,
     ⟨(blockIndex 52), (blockIndex 136), mark52, mark136, template122, [
       (EN.Certificate.SharedKeys.v01822, maskMove20)]⟩,
     ⟨(blockIndex 54), (blockIndex 54), mark54, mark54, template111, [
       (EN.Certificate.SharedKeys.v04467, maskMove120), (EN.Certificate.SharedKeys.v08138,
       maskMove384)]⟩,
     ⟨(blockIndex 54), (blockIndex 55), mark54, mark55, template111, [
       (EN.Certificate.SharedKeys.v04470, maskMove119), (EN.Certificate.SharedKeys.v08148,
       maskMove384)]⟩,
     ⟨(blockIndex 54), (blockIndex 56), mark54, mark56, template111, [
       (EN.Certificate.SharedKeys.v04470, maskMove120), (EN.Certificate.SharedKeys.v08142,
       maskMove385)]⟩,
     ⟨(blockIndex 54), (blockIndex 59), mark54, mark59, template112, [
       (EN.Certificate.SharedKeys.v08144, maskMove123), (EN.Certificate.SharedKeys.v11620,
       maskMove388)]⟩,
     ⟨(blockIndex 54), (blockIndex 61), mark54, mark61, template112, [
       (EN.Certificate.SharedKeys.v08155, maskMove127), (EN.Certificate.SharedKeys.v11633,
       maskMove388)]⟩,
     ⟨(blockIndex 54), (blockIndex 62), mark54, mark62, template112, [
       (EN.Certificate.SharedKeys.v08139, maskMove127), (EN.Certificate.SharedKeys.v11608,
       maskMove390)]⟩,
     ⟨(blockIndex 54), (blockIndex 63), mark54, mark63, template112, [
       (EN.Certificate.SharedKeys.v08150, maskMove127), (EN.Certificate.SharedKeys.v11626,
       maskMove390)]⟩,
     ⟨(blockIndex 54), (blockIndex 64), mark54, mark64, template112, [
       (EN.Certificate.SharedKeys.v08143, maskMove127), (EN.Certificate.SharedKeys.v11613,
       maskMove390)]⟩,
     ⟨(blockIndex 54), (blockIndex 67), mark54, mark67, template113, [
       (EN.Certificate.SharedKeys.v01764, maskMove15)]⟩] (by checked_rfl)

end Representatives3008

namespace Representatives3040


open EN.Certificate.ReplayGluingRows.Block338

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block338.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block338.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block338.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 68), mark54, mark68, template114, [
      (EN.Certificate.SharedKeys.v07487, maskMove161), (EN.Certificate.SharedKeys.v10984,
      maskMove432)]⟩,
     ⟨(blockIndex 54), (blockIndex 71), mark54, mark71, template113, [
       (EN.Certificate.SharedKeys.v01754, maskMove19)]⟩,
     ⟨(blockIndex 54), (blockIndex 72), mark54, mark72, template114, [
       (EN.Certificate.SharedKeys.v07475, maskMove163), (EN.Certificate.SharedKeys.v10972,
       maskMove432)]⟩,
     ⟨(blockIndex 54), (blockIndex 73), mark54, mark73, template113, [
       (EN.Certificate.SharedKeys.v01764, maskMove22)]⟩,
     ⟨(blockIndex 54), (blockIndex 74), mark54, mark74, template114, [
       (EN.Certificate.SharedKeys.v07480, maskMove163), (EN.Certificate.SharedKeys.v10977,
       maskMove432)]⟩,
     ⟨(blockIndex 54), (blockIndex 77), mark54, mark77, template114, [
       (EN.Certificate.SharedKeys.v07493, maskMove163), (EN.Certificate.SharedKeys.v10990,
       maskMove432)]⟩,
     ⟨(blockIndex 54), (blockIndex 78), mark54, mark78, template115, [
       (EN.Certificate.SharedKeys.v10979, maskMove169), (EN.Certificate.SharedKeys.v11778,
       maskMove437)]⟩,
     ⟨(blockIndex 54), (blockIndex 80), mark54, mark80, template115, [
       (EN.Certificate.SharedKeys.v10992, maskMove169), (EN.Certificate.SharedKeys.v11784,
       maskMove437)]⟩,
     ⟨(blockIndex 54), (blockIndex 81), mark54, mark81, template115, [
       (EN.Certificate.SharedKeys.v10973, maskMove171), (EN.Certificate.SharedKeys.v11773,
       maskMove442)]⟩,
     ⟨(blockIndex 54), (blockIndex 82), mark54, mark82, template115, [
       (EN.Certificate.SharedKeys.v10978, maskMove171), (EN.Certificate.SharedKeys.v11777,
       maskMove441)]⟩,
     ⟨(blockIndex 54), (blockIndex 84), mark54, mark84, template115, [
       (EN.Certificate.SharedKeys.v10991, maskMove171), (EN.Certificate.SharedKeys.v11783,
       maskMove441)]⟩,
     ⟨(blockIndex 54), (blockIndex 85), mark54, mark85, template116, [
       (EN.Certificate.SharedKeys.v07887, maskMove175), (EN.Certificate.SharedKeys.v11276,
       maskMove448)]⟩,
     ⟨(blockIndex 54), (blockIndex 86), mark54, mark86, template116, [
       (EN.Certificate.SharedKeys.v07900, maskMove175), (EN.Certificate.SharedKeys.v11289,
       maskMove448)]⟩,
     ⟨(blockIndex 54), (blockIndex 87), mark54, mark87, template116, [
       (EN.Certificate.SharedKeys.v07868, maskMove176), (EN.Certificate.SharedKeys.v11257,
       maskMove448)]⟩,
     ⟨(blockIndex 54), (blockIndex 88), mark54, mark88, template116, [
       (EN.Certificate.SharedKeys.v07874, maskMove176), (EN.Certificate.SharedKeys.v11269,
       maskMove448)]⟩,
     ⟨(blockIndex 54), (blockIndex 89), mark54, mark89, template116, [
       (EN.Certificate.SharedKeys.v07880, maskMove176), (EN.Certificate.SharedKeys.v11263,
       maskMove448)]⟩,
     ⟨(blockIndex 54), (blockIndex 90), mark54, mark90, template116, [
       (EN.Certificate.SharedKeys.v07893, maskMove176), (EN.Certificate.SharedKeys.v11282,
       maskMove448)]⟩,
     ⟨(blockIndex 54), (blockIndex 91), mark54, mark91, template116, [
       (EN.Certificate.SharedKeys.v07906, maskMove176), (EN.Certificate.SharedKeys.v11295,
       maskMove448)]⟩,
     ⟨(blockIndex 54), (blockIndex 92), mark54, mark92, template117, [
       (EN.Certificate.SharedKeys.v11271, maskMove179), (EN.Certificate.SharedKeys.v11843,
       maskMove452)]⟩,
     ⟨(blockIndex 54), (blockIndex 93), mark54, mark93, template117, [
       (EN.Certificate.SharedKeys.v11284, maskMove179), (EN.Certificate.SharedKeys.v11849,
       maskMove452)]⟩,
     ⟨(blockIndex 54), (blockIndex 94), mark54, mark94, template117, [
       (EN.Certificate.SharedKeys.v11297, maskMove179), (EN.Certificate.SharedKeys.v11855,
       maskMove452)]⟩,
     ⟨(blockIndex 54), (blockIndex 95), mark54, mark95, template117, [
       (EN.Certificate.SharedKeys.v11258, maskMove180), (EN.Certificate.SharedKeys.v11833,
       maskMove459)]⟩,
     ⟨(blockIndex 54), (blockIndex 96), mark54, mark96, template117, [
       (EN.Certificate.SharedKeys.v11270, maskMove180), (EN.Certificate.SharedKeys.v11842,
       maskMove458)]⟩,
     ⟨(blockIndex 54), (blockIndex 97), mark54, mark97, template117, [
       (EN.Certificate.SharedKeys.v11264, maskMove180), (EN.Certificate.SharedKeys.v11838,
       maskMove459)]⟩,
     ⟨(blockIndex 54), (blockIndex 98), mark54, mark98, template117, [
       (EN.Certificate.SharedKeys.v11283, maskMove180), (EN.Certificate.SharedKeys.v11848,
       maskMove458)]⟩,
     ⟨(blockIndex 54), (blockIndex 99), mark54, mark99, template117, [
       (EN.Certificate.SharedKeys.v11296, maskMove180), (EN.Certificate.SharedKeys.v11854,
       maskMove458)]⟩,
     ⟨(blockIndex 54), (blockIndex 115), mark54, mark115, template120, [
       (EN.Certificate.SharedKeys.v08149, maskMove219), (EN.Certificate.SharedKeys.v11625,
       maskMove515)]⟩,
     ⟨(blockIndex 54), (blockIndex 117), mark54, mark117, template120, [
       (EN.Certificate.SharedKeys.v08138, maskMove223), (EN.Certificate.SharedKeys.v11607,
       maskMove515)]⟩,
     ⟨(blockIndex 54), (blockIndex 118), mark54, mark118, template120, [
       (EN.Certificate.SharedKeys.v08142, maskMove223), (EN.Certificate.SharedKeys.v11618,
       maskMove515)]⟩,
     ⟨(blockIndex 54), (blockIndex 119), mark54, mark119, template120, [
       (EN.Certificate.SharedKeys.v08142, maskMove224), (EN.Certificate.SharedKeys.v11612,
       maskMove515)]⟩,
     ⟨(blockIndex 54), (blockIndex 122), mark54, mark122, template120, [
       (EN.Certificate.SharedKeys.v08154, maskMove223), (EN.Certificate.SharedKeys.v11631,
       maskMove515)]⟩,
     ⟨(blockIndex 54), (blockIndex 123), mark54, mark123, template121, [
       (EN.Certificate.SharedKeys.v11620, maskMove236), (EN.Certificate.SharedKeys.v11914,
       maskMove523)]⟩] (by checked_rfl)

end Representatives3040

end EN.Certificate.ReplayFlagActions.Block338
end
end
end
end
