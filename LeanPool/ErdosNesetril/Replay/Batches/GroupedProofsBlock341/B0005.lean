/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block341.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock341FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock341MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock341TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GroupedProofsBlock341.B0005 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives1216


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 334), mark15, mark334, template90, [
      (EN.Certificate.SharedKeys.v23470, maskMove470), (EN.Certificate.SharedKeys.v24122,
      maskMove997)]⟩,
     ⟨(blockIndex 15), (blockIndex 338), mark15, mark338, template90, [
       (EN.Certificate.SharedKeys.v23471, maskMove470), (EN.Certificate.SharedKeys.v24128,
       maskMove994)]⟩,
     ⟨(blockIndex 16), (blockIndex 16), mark16, mark16, template37, [
       (EN.Certificate.SharedKeys.v02403, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 17), mark16, mark17, template38, [
       (EN.Certificate.SharedKeys.v04688, maskMove6)]⟩,
     ⟨(blockIndex 16), (blockIndex 18), mark16, mark18, template37, [
       (EN.Certificate.SharedKeys.v02419, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 19), mark16, mark19, template38, [
       (EN.Certificate.SharedKeys.v04693, maskMove6)]⟩,
     ⟨(blockIndex 16), (blockIndex 22), mark16, mark22, template39, [
       (EN.Certificate.SharedKeys.v02343, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 23), mark16, mark23, template40, [
       (EN.Certificate.SharedKeys.v05893, maskMove19)]⟩,
     ⟨(blockIndex 16), (blockIndex 24), mark16, mark24, template39, [
       (EN.Certificate.SharedKeys.v02342, maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 25), mark16, mark25, template40, [
       (EN.Certificate.SharedKeys.v05929, maskMove19)]⟩,
     ⟨(blockIndex 16), (blockIndex 26), mark16, mark26, template39, [
       (EN.Certificate.SharedKeys.v02358, maskMove5)]⟩,
     ⟨(blockIndex 16), (blockIndex 27), mark16, mark27, template40, [
       (EN.Certificate.SharedKeys.v05933, maskMove19)]⟩,
     ⟨(blockIndex 16), (blockIndex 28), mark16, mark28, template39, [
       (EN.Certificate.SharedKeys.v02386, maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 29), mark16, mark29, template40, [
       (EN.Certificate.SharedKeys.v05939, maskMove19)]⟩,
     ⟨(blockIndex 16), (blockIndex 30), mark16, mark30, template39, [
       (EN.Certificate.SharedKeys.v02402, maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 31), mark16, mark31, template40, [
       (EN.Certificate.SharedKeys.v05910, maskMove19)]⟩,
     ⟨(blockIndex 16), (blockIndex 32), mark16, mark32, template39, [
       (EN.Certificate.SharedKeys.v02418, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 33), mark16, mark33, template40, [
       (EN.Certificate.SharedKeys.v05916, maskMove19)]⟩,
     ⟨(blockIndex 16), (blockIndex 34), mark16, mark34, template40, [
       (EN.Certificate.SharedKeys.v05923, maskMove19)]⟩,
     ⟨(blockIndex 16), (blockIndex 35), mark16, mark35, template39, [
       (EN.Certificate.SharedKeys.v02417, maskMove4)]⟩,
     ⟨(blockIndex 16), (blockIndex 36), mark16, mark36, template40, [
       (EN.Certificate.SharedKeys.v05946, maskMove19)]⟩,
     ⟨(blockIndex 16), (blockIndex 37), mark16, mark37, template41, [
       (EN.Certificate.SharedKeys.v06842, maskMove21)]⟩,
     ⟨(blockIndex 16), (blockIndex 38), mark16, mark38, template41, [
       (EN.Certificate.SharedKeys.v06888, maskMove21)]⟩,
     ⟨(blockIndex 16), (blockIndex 39), mark16, mark39, template41, [
       (EN.Certificate.SharedKeys.v06895, maskMove22)]⟩,
     ⟨(blockIndex 16), (blockIndex 40), mark16, mark40, template41, [
       (EN.Certificate.SharedKeys.v06953, maskMove21)]⟩,
     ⟨(blockIndex 16), (blockIndex 41), mark16, mark41, template41, [
       (EN.Certificate.SharedKeys.v06928, maskMove21)]⟩,
     ⟨(blockIndex 16), (blockIndex 42), mark16, mark42, template41, [
       (EN.Certificate.SharedKeys.v06972, maskMove21)]⟩,
     ⟨(blockIndex 16), (blockIndex 43), mark16, mark43, template41, [
       (EN.Certificate.SharedKeys.v06978, maskMove21)]⟩,
     ⟨(blockIndex 16), (blockIndex 44), mark16, mark44, template41, [
       (EN.Certificate.SharedKeys.v06985, maskMove21)]⟩,
     ⟨(blockIndex 16), (blockIndex 45), mark16, mark45, template41, [
       (EN.Certificate.SharedKeys.v06992, maskMove21)]⟩,
     ⟨(blockIndex 16), (blockIndex 70), mark16, mark70, template45, [
       (EN.Certificate.SharedKeys.v08941, maskMove29)]⟩,
     ⟨(blockIndex 16), (blockIndex 72), mark16, mark72, template45, [
       (EN.Certificate.SharedKeys.v08987, maskMove29)]⟩] (by checked_rfl)

end Representatives1216

namespace Representatives1248


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 73), mark16, mark73, template45, [
      (EN.Certificate.SharedKeys.v09013, maskMove29)]⟩,
     ⟨(blockIndex 16), (blockIndex 74), mark16, mark74, template45, [
       (EN.Certificate.SharedKeys.v09033, maskMove29)]⟩,
     ⟨(blockIndex 16), (blockIndex 75), mark16, mark75, template45, [
       (EN.Certificate.SharedKeys.v09040, maskMove29)]⟩,
     ⟨(blockIndex 16), (blockIndex 76), mark16, mark76, template45, [
       (EN.Certificate.SharedKeys.v09047, maskMove29)]⟩,
     ⟨(blockIndex 16), (blockIndex 79), mark16, mark79, template46, [
       (EN.Certificate.SharedKeys.v09387, maskMove31)]⟩,
     ⟨(blockIndex 16), (blockIndex 81), mark16, mark81, template46, [
       (EN.Certificate.SharedKeys.v09424, maskMove31)]⟩,
     ⟨(blockIndex 16), (blockIndex 82), mark16, mark82, template46, [
       (EN.Certificate.SharedKeys.v09448, maskMove31)]⟩,
     ⟨(blockIndex 16), (blockIndex 83), mark16, mark83, template46, [
       (EN.Certificate.SharedKeys.v09424, maskMove32)]⟩,
     ⟨(blockIndex 16), (blockIndex 84), mark16, mark84, template46, [
       (EN.Certificate.SharedKeys.v09460, maskMove31)]⟩,
     ⟨(blockIndex 16), (blockIndex 85), mark16, mark85, template46, [
       (EN.Certificate.SharedKeys.v09467, maskMove31)]⟩,
     ⟨(blockIndex 16), (blockIndex 86), mark16, mark86, template46, [
       (EN.Certificate.SharedKeys.v09467, maskMove32)]⟩,
     ⟨(blockIndex 16), (blockIndex 89), mark16, mark89, template91, [
       (EN.Certificate.SharedKeys.v02341, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 90), mark16, mark90, template92, [
       (EN.Certificate.SharedKeys.v05947, maskMove35)]⟩,
     ⟨(blockIndex 16), (blockIndex 93), mark16, mark93, template91, [
       (EN.Certificate.SharedKeys.v02359, maskMove3)]⟩,
     ⟨(blockIndex 16), (blockIndex 94), mark16, mark94, template92, [
       (EN.Certificate.SharedKeys.v05904, maskMove37)]⟩,
     ⟨(blockIndex 16), (blockIndex 95), mark16, mark95, template91, [
       (EN.Certificate.SharedKeys.v02385, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 96), mark16, mark96, template92, [
       (EN.Certificate.SharedKeys.v05963, maskMove35)]⟩,
     ⟨(blockIndex 16), (blockIndex 97), mark16, mark97, template91, [
       (EN.Certificate.SharedKeys.v02401, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 98), mark16, mark98, template92, [
       (EN.Certificate.SharedKeys.v05967, maskMove37)]⟩,
     ⟨(blockIndex 16), (blockIndex 99), mark16, mark99, template91, [
       (EN.Certificate.SharedKeys.v02417, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 100), mark16, mark100, template92, [
       (EN.Certificate.SharedKeys.v05946, maskMove37)]⟩,
     ⟨(blockIndex 16), (blockIndex 103), mark16, mark103, template92, [
       (EN.Certificate.SharedKeys.v05962, maskMove37)]⟩,
     ⟨(blockIndex 16), (blockIndex 104), mark16, mark104, template93, [
       (EN.Certificate.SharedKeys.v06909, maskMove39)]⟩,
     ⟨(blockIndex 16), (blockIndex 106), mark16, mark106, template93, [
       (EN.Certificate.SharedKeys.v06854, maskMove39)]⟩,
     ⟨(blockIndex 16), (blockIndex 107), mark16, mark107, template93, [
       (EN.Certificate.SharedKeys.v06965, maskMove39)]⟩,
     ⟨(blockIndex 16), (blockIndex 108), mark16, mark108, template93, [
       (EN.Certificate.SharedKeys.v06940, maskMove39)]⟩,
     ⟨(blockIndex 16), (blockIndex 109), mark16, mark109, template93, [
       (EN.Certificate.SharedKeys.v07010, maskMove39)]⟩,
     ⟨(blockIndex 16), (blockIndex 110), mark16, mark110, template93, [
       (EN.Certificate.SharedKeys.v06992, maskMove39)]⟩,
     ⟨(blockIndex 16), (blockIndex 112), mark16, mark112, template93, [
       (EN.Certificate.SharedKeys.v07004, maskMove39)]⟩,
     ⟨(blockIndex 16), (blockIndex 113), mark16, mark113, template94, [
       (EN.Certificate.SharedKeys.v08948, maskMove41)]⟩,
     ⟨(blockIndex 16), (blockIndex 114), mark16, mark114, template94, [
       (EN.Certificate.SharedKeys.v08994, maskMove41)]⟩,
     ⟨(blockIndex 16), (blockIndex 115), mark16, mark115, template94, [
       (EN.Certificate.SharedKeys.v08962, maskMove42)]⟩] (by checked_rfl)

end Representatives1248

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives1280


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 116), mark16, mark116, template94, [
      (EN.Certificate.SharedKeys.v09020, maskMove41)]⟩,
     ⟨(blockIndex 16), (blockIndex 117), mark16, mark117, template94, [
       (EN.Certificate.SharedKeys.v09054, maskMove41)]⟩,
     ⟨(blockIndex 16), (blockIndex 118), mark16, mark118, template94, [
       (EN.Certificate.SharedKeys.v09040, maskMove41)]⟩,
     ⟨(blockIndex 16), (blockIndex 119), mark16, mark119, template94, [
       (EN.Certificate.SharedKeys.v09061, maskMove41)]⟩,
     ⟨(blockIndex 16), (blockIndex 120), mark16, mark120, template94, [
       (EN.Certificate.SharedKeys.v09067, maskMove41)]⟩,
     ⟨(blockIndex 16), (blockIndex 121), mark16, mark121, template94, [
       (EN.Certificate.SharedKeys.v09074, maskMove41)]⟩,
     ⟨(blockIndex 16), (blockIndex 122), mark16, mark122, template95, [
       (EN.Certificate.SharedKeys.v09394, maskMove43)]⟩,
     ⟨(blockIndex 16), (blockIndex 123), mark16, mark123, template95, [
       (EN.Certificate.SharedKeys.v09431, maskMove43)]⟩,
     ⟨(blockIndex 16), (blockIndex 124), mark16, mark124, template95, [
       (EN.Certificate.SharedKeys.v09401, maskMove45)]⟩,
     ⟨(blockIndex 16), (blockIndex 125), mark16, mark125, template95, [
       (EN.Certificate.SharedKeys.v09455, maskMove43)]⟩,
     ⟨(blockIndex 16), (blockIndex 126), mark16, mark126, template95, [
       (EN.Certificate.SharedKeys.v09438, maskMove44)]⟩,
     ⟨(blockIndex 16), (blockIndex 127), mark16, mark127, template95, [
       (EN.Certificate.SharedKeys.v09474, maskMove43)]⟩,
     ⟨(blockIndex 16), (blockIndex 128), mark16, mark128, template95, [
       (EN.Certificate.SharedKeys.v09467, maskMove43)]⟩,
     ⟨(blockIndex 16), (blockIndex 129), mark16, mark129, template95, [
       (EN.Certificate.SharedKeys.v09480, maskMove43)]⟩,
     ⟨(blockIndex 16), (blockIndex 130), mark16, mark130, template95, [
       (EN.Certificate.SharedKeys.v09486, maskMove43)]⟩,
     ⟨(blockIndex 16), (blockIndex 131), mark16, mark131, template95, [
       (EN.Certificate.SharedKeys.v09491, maskMove43)]⟩,
     ⟨(blockIndex 16), (blockIndex 151), mark16, mark151, template49, [
       (EN.Certificate.SharedKeys.v12161, maskMove53)]⟩,
     ⟨(blockIndex 16), (blockIndex 153), mark16, mark153, template49, [
       (EN.Certificate.SharedKeys.v12173, maskMove55)]⟩,
     ⟨(blockIndex 16), (blockIndex 154), mark16, mark154, template49, [
       (EN.Certificate.SharedKeys.v12191, maskMove53)]⟩,
     ⟨(blockIndex 16), (blockIndex 155), mark16, mark155, template49, [
       (EN.Certificate.SharedKeys.v12203, maskMove53)]⟩,
     ⟨(blockIndex 16), (blockIndex 156), mark16, mark156, template49, [
       (EN.Certificate.SharedKeys.v12209, maskMove53)]⟩,
     ⟨(blockIndex 16), (blockIndex 157), mark16, mark157, template49, [
       (EN.Certificate.SharedKeys.v12216, maskMove53)]⟩,
     ⟨(blockIndex 16), (blockIndex 160), mark16, mark160, template49, [
       (EN.Certificate.SharedKeys.v12222, maskMove53)]⟩,
     ⟨(blockIndex 16), (blockIndex 161), mark16, mark161, template50, [
       (EN.Certificate.SharedKeys.v12255, maskMove58)]⟩,
     ⟨(blockIndex 16), (blockIndex 163), mark16, mark163, template50, [
       (EN.Certificate.SharedKeys.v12261, maskMove63)]⟩,
     ⟨(blockIndex 16), (blockIndex 164), mark16, mark164, template50, [
       (EN.Certificate.SharedKeys.v12270, maskMove58)]⟩,
     ⟨(blockIndex 16), (blockIndex 165), mark16, mark165, template50, [
       (EN.Certificate.SharedKeys.v12261, maskMove64)]⟩,
     ⟨(blockIndex 16), (blockIndex 166), mark16, mark166, template50, [
       (EN.Certificate.SharedKeys.v12275, maskMove58)]⟩,
     ⟨(blockIndex 16), (blockIndex 167), mark16, mark167, template50, [
       (EN.Certificate.SharedKeys.v12281, maskMove58)]⟩,
     ⟨(blockIndex 16), (blockIndex 168), mark16, mark168, template50, [
       (EN.Certificate.SharedKeys.v12281, maskMove59)]⟩,
     ⟨(blockIndex 16), (blockIndex 171), mark16, mark171, template50, [
       (EN.Certificate.SharedKeys.v12285, maskMove58)]⟩,
     ⟨(blockIndex 16), (blockIndex 172), mark16, mark172, template51, [
       (EN.Certificate.SharedKeys.v02340, maskMove0)]⟩] (by checked_rfl)

end Representatives1280

namespace Representatives1312


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 173), mark16, mark173, template52, [
      (EN.Certificate.SharedKeys.v11999, maskMove74)]⟩,
     ⟨(blockIndex 16), (blockIndex 176), mark16, mark176, template51, [
       (EN.Certificate.SharedKeys.v02357, maskMove3)]⟩,
     ⟨(blockIndex 16), (blockIndex 177), mark16, mark177, template52, [
       (EN.Certificate.SharedKeys.v12005, maskMove76)]⟩,
     ⟨(blockIndex 16), (blockIndex 178), mark16, mark178, template51, [
       (EN.Certificate.SharedKeys.v02384, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 179), mark16, mark179, template52, [
       (EN.Certificate.SharedKeys.v11963, maskMove74)]⟩,
     ⟨(blockIndex 16), (blockIndex 180), mark16, mark180, template51, [
       (EN.Certificate.SharedKeys.v02400, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 181), mark16, mark181, template52, [
       (EN.Certificate.SharedKeys.v12011, maskMove74)]⟩,
     ⟨(blockIndex 16), (blockIndex 182), mark16, mark182, template51, [
       (EN.Certificate.SharedKeys.v02416, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 183), mark16, mark183, template52, [
       (EN.Certificate.SharedKeys.v12017, maskMove74)]⟩,
     ⟨(blockIndex 16), (blockIndex 186), mark16, mark186, template52, [
       (EN.Certificate.SharedKeys.v11980, maskMove74)]⟩,
     ⟨(blockIndex 16), (blockIndex 187), mark16, mark187, template53, [
       (EN.Certificate.SharedKeys.v12491, maskMove79)]⟩,
     ⟨(blockIndex 16), (blockIndex 189), mark16, mark189, template53, [
       (EN.Certificate.SharedKeys.v12496, maskMove83)]⟩,
     ⟨(blockIndex 16), (blockIndex 190), mark16, mark190, template53, [
       (EN.Certificate.SharedKeys.v12470, maskMove79)]⟩,
     ⟨(blockIndex 16), (blockIndex 191), mark16, mark191, template53, [
       (EN.Certificate.SharedKeys.v12470, maskMove80)]⟩,
     ⟨(blockIndex 16), (blockIndex 192), mark16, mark192, template53, [
       (EN.Certificate.SharedKeys.v12510, maskMove79)]⟩,
     ⟨(blockIndex 16), (blockIndex 193), mark16, mark193, template53, [
       (EN.Certificate.SharedKeys.v12515, maskMove79)]⟩,
     ⟨(blockIndex 16), (blockIndex 195), mark16, mark195, template53, [
       (EN.Certificate.SharedKeys.v12505, maskMove79)]⟩,
     ⟨(blockIndex 16), (blockIndex 196), mark16, mark196, template54, [
       (EN.Certificate.SharedKeys.v13038, maskMove91)]⟩,
     ⟨(blockIndex 16), (blockIndex 197), mark16, mark197, template54, [
       (EN.Certificate.SharedKeys.v13093, maskMove91)]⟩,
     ⟨(blockIndex 16), (blockIndex 198), mark16, mark198, template54, [
       (EN.Certificate.SharedKeys.v13097, maskMove91)]⟩,
     ⟨(blockIndex 16), (blockIndex 199), mark16, mark199, template54, [
       (EN.Certificate.SharedKeys.v13079, maskMove91)]⟩,
     ⟨(blockIndex 16), (blockIndex 200), mark16, mark200, template54, [
       (EN.Certificate.SharedKeys.v13059, maskMove91)]⟩,
     ⟨(blockIndex 16), (blockIndex 201), mark16, mark201, template54, [
       (EN.Certificate.SharedKeys.v13065, maskMove91)]⟩,
     ⟨(blockIndex 16), (blockIndex 202), mark16, mark202, template54, [
       (EN.Certificate.SharedKeys.v13072, maskMove91)]⟩,
     ⟨(blockIndex 16), (blockIndex 203), mark16, mark203, template54, [
       (EN.Certificate.SharedKeys.v13102, maskMove91)]⟩,
     ⟨(blockIndex 16), (blockIndex 204), mark16, mark204, template54, [
       (EN.Certificate.SharedKeys.v13086, maskMove91)]⟩,
     ⟨(blockIndex 16), (blockIndex 205), mark16, mark205, template55, [
       (EN.Certificate.SharedKeys.v13226, maskMove92)]⟩,
     ⟨(blockIndex 16), (blockIndex 206), mark16, mark206, template55, [
       (EN.Certificate.SharedKeys.v13273, maskMove92)]⟩,
     ⟨(blockIndex 16), (blockIndex 207), mark16, mark207, template55, [
       (EN.Certificate.SharedKeys.v13280, maskMove93)]⟩,
     ⟨(blockIndex 16), (blockIndex 208), mark16, mark208, template55, [
       (EN.Certificate.SharedKeys.v13312, maskMove92)]⟩,
     ⟨(blockIndex 16), (blockIndex 209), mark16, mark209, template55, [
       (EN.Certificate.SharedKeys.v13182, maskMove92)]⟩,
     ⟨(blockIndex 16), (blockIndex 210), mark16, mark210, template55, [
       (EN.Certificate.SharedKeys.v13369, maskMove92)]⟩] (by checked_rfl)

end Representatives1312

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives1344


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 211), mark16, mark211, template55, [
      (EN.Certificate.SharedKeys.v13375, maskMove92)]⟩,
     ⟨(blockIndex 16), (blockIndex 212), mark16, mark212, template55, [
       (EN.Certificate.SharedKeys.v13337, maskMove92)]⟩,
     ⟨(blockIndex 16), (blockIndex 213), mark16, mark213, template55, [
       (EN.Certificate.SharedKeys.v13382, maskMove92)]⟩,
     ⟨(blockIndex 16), (blockIndex 214), mark16, mark214, template55, [
       (EN.Certificate.SharedKeys.v13356, maskMove92)]⟩,
     ⟨(blockIndex 16), (blockIndex 234), mark16, mark234, template58, [
       (EN.Certificate.SharedKeys.v13880, maskMove100)]⟩,
     ⟨(blockIndex 16), (blockIndex 236), mark16, mark236, template58, [
       (EN.Certificate.SharedKeys.v13925, maskMove100)]⟩,
     ⟨(blockIndex 16), (blockIndex 237), mark16, mark237, template58, [
       (EN.Certificate.SharedKeys.v13957, maskMove100)]⟩,
     ⟨(blockIndex 16), (blockIndex 238), mark16, mark238, template58, [
       (EN.Certificate.SharedKeys.v14030, maskMove100)]⟩,
     ⟨(blockIndex 16), (blockIndex 239), mark16, mark239, template58, [
       (EN.Certificate.SharedKeys.v14037, maskMove100)]⟩,
     ⟨(blockIndex 16), (blockIndex 240), mark16, mark240, template58, [
       (EN.Certificate.SharedKeys.v13991, maskMove100)]⟩,
     ⟨(blockIndex 16), (blockIndex 243), mark16, mark243, template58, [
       (EN.Certificate.SharedKeys.v14017, maskMove100)]⟩,
     ⟨(blockIndex 16), (blockIndex 244), mark16, mark244, template59, [
       (EN.Certificate.SharedKeys.v14156, maskMove102)]⟩,
     ⟨(blockIndex 16), (blockIndex 246), mark16, mark246, template59, [
       (EN.Certificate.SharedKeys.v14201, maskMove102)]⟩,
     ⟨(blockIndex 16), (blockIndex 247), mark16, mark247, template59, [
       (EN.Certificate.SharedKeys.v14233, maskMove102)]⟩,
     ⟨(blockIndex 16), (blockIndex 248), mark16, mark248, template59, [
       (EN.Certificate.SharedKeys.v14094, maskMove102)]⟩,
     ⟨(blockIndex 16), (blockIndex 249), mark16, mark249, template59, [
       (EN.Certificate.SharedKeys.v14306, maskMove102)]⟩,
     ⟨(blockIndex 16), (blockIndex 250), mark16, mark250, template59, [
       (EN.Certificate.SharedKeys.v14313, maskMove102)]⟩,
     ⟨(blockIndex 16), (blockIndex 251), mark16, mark251, template59, [
       (EN.Certificate.SharedKeys.v14267, maskMove102)]⟩,
     ⟨(blockIndex 16), (blockIndex 254), mark16, mark254, template59, [
       (EN.Certificate.SharedKeys.v14293, maskMove102)]⟩,
     ⟨(blockIndex 16), (blockIndex 255), mark16, mark255, template96, [
       (EN.Certificate.SharedKeys.v13104, maskMove104)]⟩,
     ⟨(blockIndex 16), (blockIndex 257), mark16, mark257, template96, [
       (EN.Certificate.SharedKeys.v13054, maskMove106)]⟩,
     ⟨(blockIndex 16), (blockIndex 258), mark16, mark258, template96, [
       (EN.Certificate.SharedKeys.v13126, maskMove104)]⟩,
     ⟨(blockIndex 16), (blockIndex 259), mark16, mark259, template96, [
       (EN.Certificate.SharedKeys.v13138, maskMove106)]⟩,
     ⟨(blockIndex 16), (blockIndex 260), mark16, mark260, template96, [
       (EN.Certificate.SharedKeys.v13102, maskMove106)]⟩,
     ⟨(blockIndex 16), (blockIndex 262), mark16, mark262, template96, [
       (EN.Certificate.SharedKeys.v13124, maskMove106)]⟩,
     ⟨(blockIndex 16), (blockIndex 263), mark16, mark263, template96, [
       (EN.Certificate.SharedKeys.v13134, maskMove106)]⟩,
     ⟨(blockIndex 16), (blockIndex 264), mark16, mark264, template97, [
       (EN.Certificate.SharedKeys.v13287, maskMove108)]⟩,
     ⟨(blockIndex 16), (blockIndex 266), mark16, mark266, template97, [
       (EN.Certificate.SharedKeys.v13232, maskMove108)]⟩,
     ⟨(blockIndex 16), (blockIndex 267), mark16, mark267, template97, [
       (EN.Certificate.SharedKeys.v13318, maskMove108)]⟩,
     ⟨(blockIndex 16), (blockIndex 268), mark16, mark268, template97, [
       (EN.Certificate.SharedKeys.v13188, maskMove108)]⟩,
     ⟨(blockIndex 16), (blockIndex 269), mark16, mark269, template97, [
       (EN.Certificate.SharedKeys.v13388, maskMove108)]⟩,
     ⟨(blockIndex 16), (blockIndex 270), mark16, mark270, template97, [
       (EN.Certificate.SharedKeys.v13382, maskMove108)]⟩] (by checked_rfl)

end Representatives1344

namespace Representatives1376


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 272), mark16, mark272, template97, [
      (EN.Certificate.SharedKeys.v13343, maskMove108)]⟩,
     ⟨(blockIndex 16), (blockIndex 273), mark16, mark273, template97, [
       (EN.Certificate.SharedKeys.v13362, maskMove108)]⟩,
     ⟨(blockIndex 16), (blockIndex 274), mark16, mark274, template98, [
       (EN.Certificate.SharedKeys.v13887, maskMove110)]⟩,
     ⟨(blockIndex 16), (blockIndex 275), mark16, mark275, template98, [
       (EN.Certificate.SharedKeys.v13932, maskMove110)]⟩,
     ⟨(blockIndex 16), (blockIndex 276), mark16, mark276, template98, [
       (EN.Certificate.SharedKeys.v13894, maskMove111)]⟩,
     ⟨(blockIndex 16), (blockIndex 277), mark16, mark277, template98, [
       (EN.Certificate.SharedKeys.v13964, maskMove110)]⟩,
     ⟨(blockIndex 16), (blockIndex 278), mark16, mark278, template98, [
       (EN.Certificate.SharedKeys.v14044, maskMove110)]⟩,
     ⟨(blockIndex 16), (blockIndex 279), mark16, mark279, template98, [
       (EN.Certificate.SharedKeys.v14037, maskMove110)]⟩,
     ⟨(blockIndex 16), (blockIndex 280), mark16, mark280, template98, [
       (EN.Certificate.SharedKeys.v13998, maskMove110)]⟩,
     ⟨(blockIndex 16), (blockIndex 281), mark16, mark281, template98, [
       (EN.Certificate.SharedKeys.v14050, maskMove110)]⟩,
     ⟨(blockIndex 16), (blockIndex 282), mark16, mark282, template98, [
       (EN.Certificate.SharedKeys.v14005, maskMove111)]⟩,
     ⟨(blockIndex 16), (blockIndex 283), mark16, mark283, template98, [
       (EN.Certificate.SharedKeys.v14024, maskMove110)]⟩,
     ⟨(blockIndex 16), (blockIndex 284), mark16, mark284, template99, [
       (EN.Certificate.SharedKeys.v14163, maskMove112)]⟩,
     ⟨(blockIndex 16), (blockIndex 285), mark16, mark285, template99, [
       (EN.Certificate.SharedKeys.v14208, maskMove112)]⟩,
     ⟨(blockIndex 16), (blockIndex 286), mark16, mark286, template99, [
       (EN.Certificate.SharedKeys.v14170, maskMove113)]⟩,
     ⟨(blockIndex 16), (blockIndex 287), mark16, mark287, template99, [
       (EN.Certificate.SharedKeys.v14240, maskMove112)]⟩,
     ⟨(blockIndex 16), (blockIndex 288), mark16, mark288, template99, [
       (EN.Certificate.SharedKeys.v14101, maskMove112)]⟩,
     ⟨(blockIndex 16), (blockIndex 289), mark16, mark289, template99, [
       (EN.Certificate.SharedKeys.v14320, maskMove112)]⟩,
     ⟨(blockIndex 16), (blockIndex 290), mark16, mark290, template99, [
       (EN.Certificate.SharedKeys.v14313, maskMove112)]⟩,
     ⟨(blockIndex 16), (blockIndex 291), mark16, mark291, template99, [
       (EN.Certificate.SharedKeys.v14274, maskMove112)]⟩,
     ⟨(blockIndex 16), (blockIndex 292), mark16, mark292, template99, [
       (EN.Certificate.SharedKeys.v14326, maskMove112)]⟩,
     ⟨(blockIndex 16), (blockIndex 293), mark16, mark293, template99, [
       (EN.Certificate.SharedKeys.v14281, maskMove113)]⟩,
     ⟨(blockIndex 16), (blockIndex 294), mark16, mark294, template99, [
       (EN.Certificate.SharedKeys.v14300, maskMove112)]⟩,
     ⟨(blockIndex 16), (blockIndex 316), mark16, mark316, template62, [
       (EN.Certificate.SharedKeys.v14367, maskMove118)]⟩,
     ⟨(blockIndex 16), (blockIndex 318), mark16, mark318, template62, [
       (EN.Certificate.SharedKeys.v14373, maskMove120)]⟩,
     ⟨(blockIndex 16), (blockIndex 319), mark16, mark319, template62, [
       (EN.Certificate.SharedKeys.v14388, maskMove118)]⟩,
     ⟨(blockIndex 16), (blockIndex 320), mark16, mark320, template62, [
       (EN.Certificate.SharedKeys.v14393, maskMove123)]⟩,
     ⟨(blockIndex 16), (blockIndex 321), mark16, mark321, template62, [
       (EN.Certificate.SharedKeys.v14398, maskMove123)]⟩,
     ⟨(blockIndex 16), (blockIndex 322), mark16, mark322, template62, [
       (EN.Certificate.SharedKeys.v14366, maskMove123)]⟩,
     ⟨(blockIndex 16), (blockIndex 325), mark16, mark325, template62, [
       (EN.Certificate.SharedKeys.v14372, maskMove125)]⟩,
     ⟨(blockIndex 16), (blockIndex 326), mark16, mark326, template62, [
       (EN.Certificate.SharedKeys.v14387, maskMove123)]⟩,
     ⟨(blockIndex 16), (blockIndex 327), mark16, mark327, template63, [
       (EN.Certificate.SharedKeys.v14459, maskMove128)]⟩] (by checked_rfl)

end Representatives1376

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives1408


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 329), mark16, mark329, template63, [
      (EN.Certificate.SharedKeys.v14465, maskMove130)]⟩,
     ⟨(blockIndex 16), (blockIndex 330), mark16, mark330, template63, [
       (EN.Certificate.SharedKeys.v14480, maskMove128)]⟩,
     ⟨(blockIndex 16), (blockIndex 331), mark16, mark331, template63, [
       (EN.Certificate.SharedKeys.v14418, maskMove133)]⟩,
     ⟨(blockIndex 16), (blockIndex 332), mark16, mark332, template63, [
       (EN.Certificate.SharedKeys.v14485, maskMove133)]⟩,
     ⟨(blockIndex 16), (blockIndex 333), mark16, mark333, template63, [
       (EN.Certificate.SharedKeys.v14490, maskMove133)]⟩,
     ⟨(blockIndex 16), (blockIndex 334), mark16, mark334, template63, [
       (EN.Certificate.SharedKeys.v14458, maskMove133)]⟩,
     ⟨(blockIndex 16), (blockIndex 337), mark16, mark337, template63, [
       (EN.Certificate.SharedKeys.v14464, maskMove135)]⟩,
     ⟨(blockIndex 16), (blockIndex 338), mark16, mark338, template63, [
       (EN.Certificate.SharedKeys.v14479, maskMove133)]⟩,
     ⟨(blockIndex 17), (blockIndex 17), mark17, mark17, template64, [
       (EN.Certificate.SharedKeys.v16174, maskMove138), (EN.Certificate.SharedKeys.v21750,
       maskMove680)]⟩,
     ⟨(blockIndex 17), (blockIndex 19), mark17, mark19, template64, [
       (EN.Certificate.SharedKeys.v16175, maskMove138), (EN.Certificate.SharedKeys.v21751,
       maskMove680)]⟩,
     ⟨(blockIndex 17), (blockIndex 22), mark17, mark22, template66, [
       (EN.Certificate.SharedKeys.v04662, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 23), mark17, mark23, template67, [
       (EN.Certificate.SharedKeys.v16488, maskMove143), (EN.Certificate.SharedKeys.v22402,
       maskMove682)]⟩,
     ⟨(blockIndex 17), (blockIndex 24), mark17, mark24, template66, [
       (EN.Certificate.SharedKeys.v04661, maskMove9)]⟩,
     ⟨(blockIndex 17), (blockIndex 25), mark17, mark25, template67, [
       (EN.Certificate.SharedKeys.v16494, maskMove143), (EN.Certificate.SharedKeys.v22410,
       maskMove682)]⟩,
     ⟨(blockIndex 17), (blockIndex 26), mark17, mark26, template66, [
       (EN.Certificate.SharedKeys.v04666, maskMove15)]⟩,
     ⟨(blockIndex 17), (blockIndex 27), mark17, mark27, template67, [
       (EN.Certificate.SharedKeys.v16495, maskMove145), (EN.Certificate.SharedKeys.v22411,
       maskMove683)]⟩,
     ⟨(blockIndex 17), (blockIndex 28), mark17, mark28, template66, [
       (EN.Certificate.SharedKeys.v04682, maskMove9)]⟩,
     ⟨(blockIndex 17), (blockIndex 29), mark17, mark29, template67, [
       (EN.Certificate.SharedKeys.v16500, maskMove143), (EN.Certificate.SharedKeys.v22422,
       maskMove682)]⟩,
     ⟨(blockIndex 17), (blockIndex 30), mark17, mark30, template66, [
       (EN.Certificate.SharedKeys.v04687, maskMove9)]⟩,
     ⟨(blockIndex 17), (blockIndex 31), mark17, mark31, template67, [
       (EN.Certificate.SharedKeys.v16503, maskMove143), (EN.Certificate.SharedKeys.v22431,
       maskMove682)]⟩,
     ⟨(blockIndex 17), (blockIndex 32), mark17, mark32, template66, [
       (EN.Certificate.SharedKeys.v04692, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 33), mark17, mark33, template67, [
       (EN.Certificate.SharedKeys.v16504, maskMove143), (EN.Certificate.SharedKeys.v22432,
       maskMove682)]⟩,
     ⟨(blockIndex 17), (blockIndex 34), mark17, mark34, template67, [
       (EN.Certificate.SharedKeys.v16505, maskMove143), (EN.Certificate.SharedKeys.v22426,
       maskMove682)]⟩,
     ⟨(blockIndex 17), (blockIndex 35), mark17, mark35, template66, [
       (EN.Certificate.SharedKeys.v04691, maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 36), mark17, mark36, template67, [
       (EN.Certificate.SharedKeys.v16506, maskMove143), (EN.Certificate.SharedKeys.v22433,
       maskMove682)]⟩,
     ⟨(blockIndex 17), (blockIndex 37), mark17, mark37, template68, [
       (EN.Certificate.SharedKeys.v16645, maskMove146), (EN.Certificate.SharedKeys.v22450,
       maskMove684)]⟩,
     ⟨(blockIndex 17), (blockIndex 38), mark17, mark38, template68, [
       (EN.Certificate.SharedKeys.v16652, maskMove146), (EN.Certificate.SharedKeys.v22458,
       maskMove684)]⟩,
     ⟨(blockIndex 17), (blockIndex 39), mark17, mark39, template68, [
       (EN.Certificate.SharedKeys.v16653, maskMove148), (EN.Certificate.SharedKeys.v22459,
       maskMove685)]⟩,
     ⟨(blockIndex 17), (blockIndex 40), mark17, mark40, template68, [
       (EN.Certificate.SharedKeys.v16663, maskMove146), (EN.Certificate.SharedKeys.v22470,
       maskMove684)]⟩,
     ⟨(blockIndex 17), (blockIndex 41), mark17, mark41, template68, [
       (EN.Certificate.SharedKeys.v16658, maskMove146), (EN.Certificate.SharedKeys.v22442,
       maskMove684)]⟩,
     ⟨(blockIndex 17), (blockIndex 42), mark17, mark42, template68, [
       (EN.Certificate.SharedKeys.v16666, maskMove146), (EN.Certificate.SharedKeys.v22479,
       maskMove684)]⟩,
     ⟨(blockIndex 17), (blockIndex 43), mark17, mark43, template68, [
       (EN.Certificate.SharedKeys.v16667, maskMove146), (EN.Certificate.SharedKeys.v22480,
       maskMove684)]⟩] (by checked_rfl)

end Representatives1408

namespace Representatives1440


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 44), mark17, mark44, template68, [
      (EN.Certificate.SharedKeys.v16668, maskMove146), (EN.Certificate.SharedKeys.v22474,
      maskMove684)]⟩,
     ⟨(blockIndex 17), (blockIndex 45), mark17, mark45, template68, [
       (EN.Certificate.SharedKeys.v16669, maskMove146), (EN.Certificate.SharedKeys.v22481,
       maskMove684)]⟩,
     ⟨(blockIndex 17), (blockIndex 70), mark17, mark70, template72, [
       (EN.Certificate.SharedKeys.v17827, maskMove168), (EN.Certificate.SharedKeys.v23084,
       maskMove701)]⟩,
     ⟨(blockIndex 17), (blockIndex 72), mark17, mark72, template72, [
       (EN.Certificate.SharedKeys.v17834, maskMove168), (EN.Certificate.SharedKeys.v23092,
       maskMove701)]⟩,
     ⟨(blockIndex 17), (blockIndex 73), mark17, mark73, template72, [
       (EN.Certificate.SharedKeys.v17839, maskMove168), (EN.Certificate.SharedKeys.v23103,
       maskMove701)]⟩,
     ⟨(blockIndex 17), (blockIndex 74), mark17, mark74, template72, [
       (EN.Certificate.SharedKeys.v17842, maskMove168), (EN.Certificate.SharedKeys.v23114,
       maskMove701)]⟩,
     ⟨(blockIndex 17), (blockIndex 75), mark17, mark75, template72, [
       (EN.Certificate.SharedKeys.v17843, maskMove168), (EN.Certificate.SharedKeys.v23115,
       maskMove701)]⟩,
     ⟨(blockIndex 17), (blockIndex 76), mark17, mark76, template72, [
       (EN.Certificate.SharedKeys.v17844, maskMove168), (EN.Certificate.SharedKeys.v23108,
       maskMove701)]⟩,
     ⟨(blockIndex 17), (blockIndex 79), mark17, mark79, template73, [
       (EN.Certificate.SharedKeys.v17899, maskMove170), (EN.Certificate.SharedKeys.v23135,
       maskMove702)]⟩,
     ⟨(blockIndex 17), (blockIndex 81), mark17, mark81, template73, [
       (EN.Certificate.SharedKeys.v17905, maskMove170), (EN.Certificate.SharedKeys.v23143,
       maskMove702)]⟩,
     ⟨(blockIndex 17), (blockIndex 82), mark17, mark82, template73, [
       (EN.Certificate.SharedKeys.v17910, maskMove170), (EN.Certificate.SharedKeys.v23154,
       maskMove702)]⟩,
     ⟨(blockIndex 17), (blockIndex 83), mark17, mark83, template73, [
       (EN.Certificate.SharedKeys.v17905, maskMove172), (EN.Certificate.SharedKeys.v23125,
       maskMove702)]⟩,
     ⟨(blockIndex 17), (blockIndex 84), mark17, mark84, template73, [
       (EN.Certificate.SharedKeys.v17912, maskMove170), (EN.Certificate.SharedKeys.v23165,
       maskMove702)]⟩,
     ⟨(blockIndex 17), (blockIndex 85), mark17, mark85, template73, [
       (EN.Certificate.SharedKeys.v17913, maskMove170), (EN.Certificate.SharedKeys.v23166,
       maskMove702)]⟩,
     ⟨(blockIndex 17), (blockIndex 86), mark17, mark86, template73, [
       (EN.Certificate.SharedKeys.v17913, maskMove172), (EN.Certificate.SharedKeys.v23159,
       maskMove702)]⟩,
     ⟨(blockIndex 17), (blockIndex 89), mark17, mark89, template100, [
       (EN.Certificate.SharedKeys.v04660, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 90), mark17, mark90, template101, [
       (EN.Certificate.SharedKeys.v16497, maskMove194), (EN.Certificate.SharedKeys.v22412,
       maskMove716)]⟩,
     ⟨(blockIndex 17), (blockIndex 93), mark17, mark93, template100, [
       (EN.Certificate.SharedKeys.v04667, maskMove11)]⟩,
     ⟨(blockIndex 17), (blockIndex 94), mark17, mark94, template101, [
       (EN.Certificate.SharedKeys.v16490, maskMove194), (EN.Certificate.SharedKeys.v22403,
       maskMove716)]⟩,
     ⟨(blockIndex 17), (blockIndex 95), mark17, mark95, template100, [
       (EN.Certificate.SharedKeys.v04681, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 96), mark17, mark96, template101, [
       (EN.Certificate.SharedKeys.v16502, maskMove194), (EN.Certificate.SharedKeys.v22423,
       maskMove716)]⟩,
     ⟨(blockIndex 17), (blockIndex 97), mark17, mark97, template100, [
       (EN.Certificate.SharedKeys.v04686, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 98), mark17, mark98, template101, [
       (EN.Certificate.SharedKeys.v16509, maskMove194), (EN.Certificate.SharedKeys.v22434,
       maskMove716)]⟩,
     ⟨(blockIndex 17), (blockIndex 99), mark17, mark99, template100, [
       (EN.Certificate.SharedKeys.v04691, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 100), mark17, mark100, template101, [
       (EN.Certificate.SharedKeys.v16506, maskMove194), (EN.Certificate.SharedKeys.v22433,
       maskMove716)]⟩,
     ⟨(blockIndex 17), (blockIndex 103), mark17, mark103, template101, [
       (EN.Certificate.SharedKeys.v16508, maskMove194), (EN.Certificate.SharedKeys.v22427,
       maskMove716)]⟩,
     ⟨(blockIndex 17), (blockIndex 104), mark17, mark104, template102, [
       (EN.Certificate.SharedKeys.v16655, maskMove195), (EN.Certificate.SharedKeys.v22460,
       maskMove717)]⟩,
     ⟨(blockIndex 17), (blockIndex 106), mark17, mark106, template102, [
       (EN.Certificate.SharedKeys.v16647, maskMove195), (EN.Certificate.SharedKeys.v22451,
       maskMove717)]⟩,
     ⟨(blockIndex 17), (blockIndex 107), mark17, mark107, template102, [
       (EN.Certificate.SharedKeys.v16665, maskMove195), (EN.Certificate.SharedKeys.v22471,
       maskMove717)]⟩,
     ⟨(blockIndex 17), (blockIndex 108), mark17, mark108, template102, [
       (EN.Certificate.SharedKeys.v16660, maskMove195), (EN.Certificate.SharedKeys.v22443,
       maskMove717)]⟩,
     ⟨(blockIndex 17), (blockIndex 109), mark17, mark109, template102, [
       (EN.Certificate.SharedKeys.v16672, maskMove195), (EN.Certificate.SharedKeys.v22482,
       maskMove717)]⟩,
     ⟨(blockIndex 17), (blockIndex 110), mark17, mark110, template102, [
       (EN.Certificate.SharedKeys.v16669, maskMove195), (EN.Certificate.SharedKeys.v22481,
       maskMove717)]⟩] (by checked_rfl)

end Representatives1440

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives1472


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 112), mark17, mark112, template102, [
      (EN.Certificate.SharedKeys.v16671, maskMove195), (EN.Certificate.SharedKeys.v22475,
      maskMove717)]⟩,
     ⟨(blockIndex 17), (blockIndex 113), mark17, mark113, template103, [
       (EN.Certificate.SharedKeys.v17828, maskMove204), (EN.Certificate.SharedKeys.v23085,
       maskMove723)]⟩,
     ⟨(blockIndex 17), (blockIndex 114), mark17, mark114, template103, [
       (EN.Certificate.SharedKeys.v17835, maskMove204), (EN.Certificate.SharedKeys.v23093,
       maskMove723)]⟩,
     ⟨(blockIndex 17), (blockIndex 115), mark17, mark115, template103, [
       (EN.Certificate.SharedKeys.v17830, maskMove205), (EN.Certificate.SharedKeys.v23086,
       maskMove724)]⟩,
     ⟨(blockIndex 17), (blockIndex 116), mark17, mark116, template103, [
       (EN.Certificate.SharedKeys.v17840, maskMove204), (EN.Certificate.SharedKeys.v23104,
       maskMove723)]⟩,
     ⟨(blockIndex 17), (blockIndex 117), mark17, mark117, template103, [
       (EN.Certificate.SharedKeys.v17845, maskMove204), (EN.Certificate.SharedKeys.v23116,
       maskMove723)]⟩,
     ⟨(blockIndex 17), (blockIndex 118), mark17, mark118, template103, [
       (EN.Certificate.SharedKeys.v17843, maskMove204), (EN.Certificate.SharedKeys.v23115,
       maskMove723)]⟩,
     ⟨(blockIndex 17), (blockIndex 119), mark17, mark119, template103, [
       (EN.Certificate.SharedKeys.v17846, maskMove204), (EN.Certificate.SharedKeys.v23109,
       maskMove723)]⟩,
     ⟨(blockIndex 17), (blockIndex 120), mark17, mark120, template103, [
       (EN.Certificate.SharedKeys.v17847, maskMove204), (EN.Certificate.SharedKeys.v23117,
       maskMove723)]⟩,
     ⟨(blockIndex 17), (blockIndex 121), mark17, mark121, template103, [
       (EN.Certificate.SharedKeys.v17848, maskMove204), (EN.Certificate.SharedKeys.v23110,
       maskMove724)]⟩,
     ⟨(blockIndex 17), (blockIndex 122), mark17, mark122, template104, [
       (EN.Certificate.SharedKeys.v17900, maskMove206), (EN.Certificate.SharedKeys.v23136,
       maskMove725)]⟩,
     ⟨(blockIndex 17), (blockIndex 123), mark17, mark123, template104, [
       (EN.Certificate.SharedKeys.v17906, maskMove206), (EN.Certificate.SharedKeys.v23144,
       maskMove725)]⟩,
     ⟨(blockIndex 17), (blockIndex 124), mark17, mark124, template104, [
       (EN.Certificate.SharedKeys.v17901, maskMove208), (EN.Certificate.SharedKeys.v23137,
       maskMove726)]⟩,
     ⟨(blockIndex 17), (blockIndex 125), mark17, mark125, template104, [
       (EN.Certificate.SharedKeys.v17911, maskMove206), (EN.Certificate.SharedKeys.v23155,
       maskMove725)]⟩,
     ⟨(blockIndex 17), (blockIndex 126), mark17, mark126, template104, [
       (EN.Certificate.SharedKeys.v17907, maskMove207), (EN.Certificate.SharedKeys.v23126,
       maskMove725)]⟩,
     ⟨(blockIndex 17), (blockIndex 127), mark17, mark127, template104, [
       (EN.Certificate.SharedKeys.v17914, maskMove206), (EN.Certificate.SharedKeys.v23167,
       maskMove725)]⟩,
     ⟨(blockIndex 17), (blockIndex 128), mark17, mark128, template104, [
       (EN.Certificate.SharedKeys.v17913, maskMove206), (EN.Certificate.SharedKeys.v23166,
       maskMove725)]⟩,
     ⟨(blockIndex 17), (blockIndex 129), mark17, mark129, template104, [
       (EN.Certificate.SharedKeys.v17915, maskMove206), (EN.Certificate.SharedKeys.v23160,
       maskMove725)]⟩,
     ⟨(blockIndex 17), (blockIndex 130), mark17, mark130, template104, [
       (EN.Certificate.SharedKeys.v17916, maskMove206), (EN.Certificate.SharedKeys.v23168,
       maskMove725)]⟩,
     ⟨(blockIndex 17), (blockIndex 131), mark17, mark131, template104, [
       (EN.Certificate.SharedKeys.v17917, maskMove206), (EN.Certificate.SharedKeys.v23161,
       maskMove726)]⟩,
     ⟨(blockIndex 17), (blockIndex 151), mark17, mark151, template76, [
       (EN.Certificate.SharedKeys.v21596, maskMove232), (EN.Certificate.SharedKeys.v23428,
       maskMove754)]⟩,
     ⟨(blockIndex 17), (blockIndex 153), mark17, mark153, template76, [
       (EN.Certificate.SharedKeys.v21598, maskMove234), (EN.Certificate.SharedKeys.v23429,
       maskMove755)]⟩,
     ⟨(blockIndex 17), (blockIndex 154), mark17, mark154, template76, [
       (EN.Certificate.SharedKeys.v21602, maskMove232), (EN.Certificate.SharedKeys.v23438,
       maskMove754)]⟩,
     ⟨(blockIndex 17), (blockIndex 155), mark17, mark155, template76, [
       (EN.Certificate.SharedKeys.v21604, maskMove232), (EN.Certificate.SharedKeys.v23446,
       maskMove754)]⟩,
     ⟨(blockIndex 17), (blockIndex 156), mark17, mark156, template76, [
       (EN.Certificate.SharedKeys.v21605, maskMove232), (EN.Certificate.SharedKeys.v23447,
       maskMove754)]⟩,
     ⟨(blockIndex 17), (blockIndex 157), mark17, mark157, template76, [
       (EN.Certificate.SharedKeys.v21606, maskMove232), (EN.Certificate.SharedKeys.v23442,
       maskMove754)]⟩,
     ⟨(blockIndex 17), (blockIndex 160), mark17, mark160, template76, [
       (EN.Certificate.SharedKeys.v21607, maskMove232), (EN.Certificate.SharedKeys.v23443,
       maskMove755)]⟩,
     ⟨(blockIndex 17), (blockIndex 161), mark17, mark161, template77, [
       (EN.Certificate.SharedKeys.v21613, maskMove235), (EN.Certificate.SharedKeys.v23462,
       maskMove756)]⟩,
     ⟨(blockIndex 17), (blockIndex 163), mark17, mark163, template77, [
       (EN.Certificate.SharedKeys.v21614, maskMove240), (EN.Certificate.SharedKeys.v23463,
       maskMove757)]⟩,
     ⟨(blockIndex 17), (blockIndex 164), mark17, mark164, template77, [
       (EN.Certificate.SharedKeys.v21617, maskMove235), (EN.Certificate.SharedKeys.v23472,
       maskMove756)]⟩,
     ⟨(blockIndex 17), (blockIndex 165), mark17, mark165, template77, [
       (EN.Certificate.SharedKeys.v21614, maskMove241), (EN.Certificate.SharedKeys.v23454,
       maskMove756)]⟩,
     ⟨(blockIndex 17), (blockIndex 166), mark17, mark166, template77, [
       (EN.Certificate.SharedKeys.v21618, maskMove235), (EN.Certificate.SharedKeys.v23480,
       maskMove756)]⟩] (by checked_rfl)

end Representatives1472

namespace Representatives1504


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 167), mark17, mark167, template77, [
      (EN.Certificate.SharedKeys.v21619, maskMove235), (EN.Certificate.SharedKeys.v23481,
      maskMove756)]⟩,
     ⟨(blockIndex 17), (blockIndex 168), mark17, mark168, template77, [
       (EN.Certificate.SharedKeys.v21619, maskMove237), (EN.Certificate.SharedKeys.v23476,
       maskMove756)]⟩,
     ⟨(blockIndex 17), (blockIndex 171), mark17, mark171, template77, [
       (EN.Certificate.SharedKeys.v21620, maskMove235), (EN.Certificate.SharedKeys.v23477,
       maskMove757)]⟩,
     ⟨(blockIndex 17), (blockIndex 172), mark17, mark172, template78, [
       (EN.Certificate.SharedKeys.v04659, maskMove7)]⟩,
     ⟨(blockIndex 17), (blockIndex 173), mark17, mark173, template79, [
       (EN.Certificate.SharedKeys.v21676, maskMove284), (EN.Certificate.SharedKeys.v23578,
       maskMove817)]⟩,
     ⟨(blockIndex 17), (blockIndex 176), mark17, mark176, template78, [
       (EN.Certificate.SharedKeys.v04665, maskMove12)]⟩,
     ⟨(blockIndex 17), (blockIndex 177), mark17, mark177, template79, [
       (EN.Certificate.SharedKeys.v21677, maskMove285), (EN.Certificate.SharedKeys.v23579,
       maskMove819)]⟩,
     ⟨(blockIndex 17), (blockIndex 178), mark17, mark178, template78, [
       (EN.Certificate.SharedKeys.v04680, maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 179), mark17, mark179, template79, [
       (EN.Certificate.SharedKeys.v21671, maskMove284), (EN.Certificate.SharedKeys.v23584,
       maskMove817)]⟩,
     ⟨(blockIndex 17), (blockIndex 180), mark17, mark180, template78, [
       (EN.Certificate.SharedKeys.v04685, maskMove7)]⟩,
     ⟨(blockIndex 17), (blockIndex 181), mark17, mark181, template79, [
       (EN.Certificate.SharedKeys.v21683, maskMove284), (EN.Certificate.SharedKeys.v23588,
       maskMove817)]⟩,
     ⟨(blockIndex 17), (blockIndex 182), mark17, mark182, template78, [
       (EN.Certificate.SharedKeys.v04690, maskMove7)]⟩,
     ⟨(blockIndex 17), (blockIndex 183), mark17, mark183, template79, [
       (EN.Certificate.SharedKeys.v21684, maskMove284), (EN.Certificate.SharedKeys.v23589,
       maskMove817)]⟩,
     ⟨(blockIndex 17), (blockIndex 186), mark17, mark186, template79, [
       (EN.Certificate.SharedKeys.v21682, maskMove284), (EN.Certificate.SharedKeys.v23587,
       maskMove817)]⟩,
     ⟨(blockIndex 17), (blockIndex 187), mark17, mark187, template80, [
       (EN.Certificate.SharedKeys.v21743, maskMove286), (EN.Certificate.SharedKeys.v23599,
       maskMove820)]⟩,
     ⟨(blockIndex 17), (blockIndex 189), mark17, mark189, template80, [
       (EN.Certificate.SharedKeys.v21744, maskMove288), (EN.Certificate.SharedKeys.v23600,
       maskMove822)]⟩,
     ⟨(blockIndex 17), (blockIndex 190), mark17, mark190, template80, [
       (EN.Certificate.SharedKeys.v21738, maskMove286), (EN.Certificate.SharedKeys.v23605,
       maskMove820)]⟩,
     ⟨(blockIndex 17), (blockIndex 191), mark17, mark191, template80, [
       (EN.Certificate.SharedKeys.v21738, maskMove287), (EN.Certificate.SharedKeys.v23594,
       maskMove820)]⟩,
     ⟨(blockIndex 17), (blockIndex 192), mark17, mark192, template80, [
       (EN.Certificate.SharedKeys.v21750, maskMove286), (EN.Certificate.SharedKeys.v23609,
       maskMove820)]⟩,
     ⟨(blockIndex 17), (blockIndex 193), mark17, mark193, template80, [
       (EN.Certificate.SharedKeys.v21751, maskMove286), (EN.Certificate.SharedKeys.v23610,
       maskMove820)]⟩,
     ⟨(blockIndex 17), (blockIndex 195), mark17, mark195, template80, [
       (EN.Certificate.SharedKeys.v21749, maskMove286), (EN.Certificate.SharedKeys.v23608,
       maskMove820)]⟩,
     ⟨(blockIndex 17), (blockIndex 196), mark17, mark196, template81, [
       (EN.Certificate.SharedKeys.v22402, maskMove299), (EN.Certificate.SharedKeys.v23842,
       maskMove832)]⟩,
     ⟨(blockIndex 17), (blockIndex 197), mark17, mark197, template81, [
       (EN.Certificate.SharedKeys.v22410, maskMove299), (EN.Certificate.SharedKeys.v23849,
       maskMove832)]⟩,
     ⟨(blockIndex 17), (blockIndex 198), mark17, mark198, template81, [
       (EN.Certificate.SharedKeys.v22411, maskMove300), (EN.Certificate.SharedKeys.v23850,
       maskMove834)]⟩,
     ⟨(blockIndex 17), (blockIndex 199), mark17, mark199, template81, [
       (EN.Certificate.SharedKeys.v22417, maskMove299), (EN.Certificate.SharedKeys.v23857,
       maskMove832)]⟩,
     ⟨(blockIndex 17), (blockIndex 200), mark17, mark200, template81, [
       (EN.Certificate.SharedKeys.v22431, maskMove299), (EN.Certificate.SharedKeys.v23867,
       maskMove832)]⟩,
     ⟨(blockIndex 17), (blockIndex 201), mark17, mark201, template81, [
       (EN.Certificate.SharedKeys.v22432, maskMove299), (EN.Certificate.SharedKeys.v23868,
       maskMove832)]⟩,
     ⟨(blockIndex 17), (blockIndex 202), mark17, mark202, template81, [
       (EN.Certificate.SharedKeys.v22426, maskMove299), (EN.Certificate.SharedKeys.v23861,
       maskMove832)]⟩,
     ⟨(blockIndex 17), (blockIndex 203), mark17, mark203, template81, [
       (EN.Certificate.SharedKeys.v22433, maskMove299), (EN.Certificate.SharedKeys.v23869,
       maskMove832)]⟩,
     ⟨(blockIndex 17), (blockIndex 204), mark17, mark204, template81, [
       (EN.Certificate.SharedKeys.v22429, maskMove299), (EN.Certificate.SharedKeys.v23865,
       maskMove832)]⟩,
     ⟨(blockIndex 17), (blockIndex 205), mark17, mark205, template82, [
       (EN.Certificate.SharedKeys.v22450, maskMove301), (EN.Certificate.SharedKeys.v23884,
       maskMove835)]⟩,
     ⟨(blockIndex 17), (blockIndex 206), mark17, mark206, template82, [
       (EN.Certificate.SharedKeys.v22458, maskMove301), (EN.Certificate.SharedKeys.v23891,
       maskMove835)]⟩] (by checked_rfl)

end Representatives1504

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives1536


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 207), mark17, mark207, template82, [
      (EN.Certificate.SharedKeys.v22459, maskMove302), (EN.Certificate.SharedKeys.v23892,
      maskMove837)]⟩,
     ⟨(blockIndex 17), (blockIndex 208), mark17, mark208, template82, [
       (EN.Certificate.SharedKeys.v22465, maskMove301), (EN.Certificate.SharedKeys.v23899,
       maskMove835)]⟩,
     ⟨(blockIndex 17), (blockIndex 209), mark17, mark209, template82, [
       (EN.Certificate.SharedKeys.v22442, maskMove301), (EN.Certificate.SharedKeys.v23877,
       maskMove835)]⟩,
     ⟨(blockIndex 17), (blockIndex 210), mark17, mark210, template82, [
       (EN.Certificate.SharedKeys.v22479, maskMove301), (EN.Certificate.SharedKeys.v23909,
       maskMove835)]⟩,
     ⟨(blockIndex 17), (blockIndex 211), mark17, mark211, template82, [
       (EN.Certificate.SharedKeys.v22480, maskMove301), (EN.Certificate.SharedKeys.v23910,
       maskMove835)]⟩,
     ⟨(blockIndex 17), (blockIndex 212), mark17, mark212, template82, [
       (EN.Certificate.SharedKeys.v22474, maskMove301), (EN.Certificate.SharedKeys.v23903,
       maskMove835)]⟩,
     ⟨(blockIndex 17), (blockIndex 213), mark17, mark213, template82, [
       (EN.Certificate.SharedKeys.v22481, maskMove301), (EN.Certificate.SharedKeys.v23911,
       maskMove835)]⟩,
     ⟨(blockIndex 17), (blockIndex 214), mark17, mark214, template82, [
       (EN.Certificate.SharedKeys.v22477, maskMove301), (EN.Certificate.SharedKeys.v23907,
       maskMove835)]⟩,
     ⟨(blockIndex 17), (blockIndex 234), mark17, mark234, template85, [
       (EN.Certificate.SharedKeys.v23084, maskMove342), (EN.Certificate.SharedKeys.v24023,
       maskMove866)]⟩,
     ⟨(blockIndex 17), (blockIndex 236), mark17, mark236, template85, [
       (EN.Certificate.SharedKeys.v23092, maskMove342), (EN.Certificate.SharedKeys.v24030,
       maskMove866)]⟩,
     ⟨(blockIndex 17), (blockIndex 237), mark17, mark237, template85, [
       (EN.Certificate.SharedKeys.v23098, maskMove342), (EN.Certificate.SharedKeys.v24037,
       maskMove866)]⟩,
     ⟨(blockIndex 17), (blockIndex 238), mark17, mark238, template85, [
       (EN.Certificate.SharedKeys.v23114, maskMove342), (EN.Certificate.SharedKeys.v24049,
       maskMove866)]⟩,
     ⟨(blockIndex 17), (blockIndex 239), mark17, mark239, template85, [
       (EN.Certificate.SharedKeys.v23115, maskMove342), (EN.Certificate.SharedKeys.v24050,
       maskMove866)]⟩,
     ⟨(blockIndex 17), (blockIndex 240), mark17, mark240, template85, [
       (EN.Certificate.SharedKeys.v23108, maskMove342), (EN.Certificate.SharedKeys.v24042,
       maskMove866)]⟩,
     ⟨(blockIndex 17), (blockIndex 243), mark17, mark243, template85, [
       (EN.Certificate.SharedKeys.v23112, maskMove342), (EN.Certificate.SharedKeys.v24047,
       maskMove866)]⟩,
     ⟨(blockIndex 17), (blockIndex 244), mark17, mark244, template86, [
       (EN.Certificate.SharedKeys.v23135, maskMove343), (EN.Certificate.SharedKeys.v24068,
       maskMove868)]⟩,
     ⟨(blockIndex 17), (blockIndex 246), mark17, mark246, template86, [
       (EN.Certificate.SharedKeys.v23143, maskMove343), (EN.Certificate.SharedKeys.v24075,
       maskMove868)]⟩,
     ⟨(blockIndex 17), (blockIndex 247), mark17, mark247, template86, [
       (EN.Certificate.SharedKeys.v23149, maskMove343), (EN.Certificate.SharedKeys.v24082,
       maskMove868)]⟩,
     ⟨(blockIndex 17), (blockIndex 248), mark17, mark248, template86, [
       (EN.Certificate.SharedKeys.v23125, maskMove343), (EN.Certificate.SharedKeys.v24059,
       maskMove868)]⟩,
     ⟨(blockIndex 17), (blockIndex 249), mark17, mark249, template86, [
       (EN.Certificate.SharedKeys.v23165, maskMove343), (EN.Certificate.SharedKeys.v24094,
       maskMove868)]⟩,
     ⟨(blockIndex 17), (blockIndex 250), mark17, mark250, template86, [
       (EN.Certificate.SharedKeys.v23166, maskMove343), (EN.Certificate.SharedKeys.v24095,
       maskMove868)]⟩,
     ⟨(blockIndex 17), (blockIndex 251), mark17, mark251, template86, [
       (EN.Certificate.SharedKeys.v23159, maskMove343), (EN.Certificate.SharedKeys.v24087,
       maskMove868)]⟩,
     ⟨(blockIndex 17), (blockIndex 254), mark17, mark254, template86, [
       (EN.Certificate.SharedKeys.v23163, maskMove343), (EN.Certificate.SharedKeys.v24092,
       maskMove868)]⟩,
     ⟨(blockIndex 17), (blockIndex 255), mark17, mark255, template105, [
       (EN.Certificate.SharedKeys.v22412, maskMove427), (EN.Certificate.SharedKeys.v23851,
       maskMove941)]⟩,
     ⟨(blockIndex 17), (blockIndex 257), mark17, mark257, template105, [
       (EN.Certificate.SharedKeys.v22403, maskMove427), (EN.Certificate.SharedKeys.v23843,
       maskMove941)]⟩,
     ⟨(blockIndex 17), (blockIndex 258), mark17, mark258, template105, [
       (EN.Certificate.SharedKeys.v22418, maskMove427), (EN.Certificate.SharedKeys.v23858,
       maskMove941)]⟩,
     ⟨(blockIndex 17), (blockIndex 259), mark17, mark259, template105, [
       (EN.Certificate.SharedKeys.v22434, maskMove427), (EN.Certificate.SharedKeys.v23870,
       maskMove941)]⟩,
     ⟨(blockIndex 17), (blockIndex 260), mark17, mark260, template105, [
       (EN.Certificate.SharedKeys.v22433, maskMove427), (EN.Certificate.SharedKeys.v23869,
       maskMove941)]⟩,
     ⟨(blockIndex 17), (blockIndex 262), mark17, mark262, template105, [
       (EN.Certificate.SharedKeys.v22427, maskMove427), (EN.Certificate.SharedKeys.v23862,
       maskMove941)]⟩,
     ⟨(blockIndex 17), (blockIndex 263), mark17, mark263, template105, [
       (EN.Certificate.SharedKeys.v22430, maskMove427), (EN.Certificate.SharedKeys.v23866,
       maskMove941)]⟩,
     ⟨(blockIndex 17), (blockIndex 264), mark17, mark264, template106, [
       (EN.Certificate.SharedKeys.v22460, maskMove428), (EN.Certificate.SharedKeys.v23893,
       maskMove942)]⟩,
     ⟨(blockIndex 17), (blockIndex 266), mark17, mark266, template106, [
       (EN.Certificate.SharedKeys.v22451, maskMove428), (EN.Certificate.SharedKeys.v23885,
       maskMove942)]⟩] (by checked_rfl)

end Representatives1536

namespace Representatives1568


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 267), mark17, mark267, template106, [
      (EN.Certificate.SharedKeys.v22466, maskMove428), (EN.Certificate.SharedKeys.v23900,
      maskMove942)]⟩,
     ⟨(blockIndex 17), (blockIndex 268), mark17, mark268, template106, [
       (EN.Certificate.SharedKeys.v22443, maskMove428), (EN.Certificate.SharedKeys.v23878,
       maskMove942)]⟩,
     ⟨(blockIndex 17), (blockIndex 269), mark17, mark269, template106, [
       (EN.Certificate.SharedKeys.v22482, maskMove428), (EN.Certificate.SharedKeys.v23912,
       maskMove942)]⟩,
     ⟨(blockIndex 17), (blockIndex 270), mark17, mark270, template106, [
       (EN.Certificate.SharedKeys.v22481, maskMove428), (EN.Certificate.SharedKeys.v23911,
       maskMove942)]⟩,
     ⟨(blockIndex 17), (blockIndex 272), mark17, mark272, template106, [
       (EN.Certificate.SharedKeys.v22475, maskMove428), (EN.Certificate.SharedKeys.v23904,
       maskMove942)]⟩,
     ⟨(blockIndex 17), (blockIndex 273), mark17, mark273, template106, [
       (EN.Certificate.SharedKeys.v22478, maskMove428), (EN.Certificate.SharedKeys.v23908,
       maskMove942)]⟩,
     ⟨(blockIndex 17), (blockIndex 274), mark17, mark274, template107, [
       (EN.Certificate.SharedKeys.v23085, maskMove434), (EN.Certificate.SharedKeys.v24024,
       maskMove948)]⟩,
     ⟨(blockIndex 17), (blockIndex 275), mark17, mark275, template107, [
       (EN.Certificate.SharedKeys.v23093, maskMove434), (EN.Certificate.SharedKeys.v24031,
       maskMove948)]⟩,
     ⟨(blockIndex 17), (blockIndex 276), mark17, mark276, template107, [
       (EN.Certificate.SharedKeys.v23086, maskMove435), (EN.Certificate.SharedKeys.v24025,
       maskMove949)]⟩,
     ⟨(blockIndex 17), (blockIndex 277), mark17, mark277, template107, [
       (EN.Certificate.SharedKeys.v23099, maskMove434), (EN.Certificate.SharedKeys.v24038,
       maskMove948)]⟩,
     ⟨(blockIndex 17), (blockIndex 278), mark17, mark278, template107, [
       (EN.Certificate.SharedKeys.v23116, maskMove434), (EN.Certificate.SharedKeys.v24051,
       maskMove948)]⟩,
     ⟨(blockIndex 17), (blockIndex 279), mark17, mark279, template107, [
       (EN.Certificate.SharedKeys.v23115, maskMove434), (EN.Certificate.SharedKeys.v24050,
       maskMove948)]⟩,
     ⟨(blockIndex 17), (blockIndex 280), mark17, mark280, template107, [
       (EN.Certificate.SharedKeys.v23109, maskMove434), (EN.Certificate.SharedKeys.v24043,
       maskMove948)]⟩,
     ⟨(blockIndex 17), (blockIndex 281), mark17, mark281, template107, [
       (EN.Certificate.SharedKeys.v23117, maskMove434), (EN.Certificate.SharedKeys.v24052,
       maskMove948)]⟩,
     ⟨(blockIndex 17), (blockIndex 282), mark17, mark282, template107, [
       (EN.Certificate.SharedKeys.v23110, maskMove435), (EN.Certificate.SharedKeys.v24044,
       maskMove949)]⟩,
     ⟨(blockIndex 17), (blockIndex 283), mark17, mark283, template107, [
       (EN.Certificate.SharedKeys.v23113, maskMove434), (EN.Certificate.SharedKeys.v24048,
       maskMove948)]⟩,
     ⟨(blockIndex 17), (blockIndex 284), mark17, mark284, template108, [
       (EN.Certificate.SharedKeys.v23136, maskMove436), (EN.Certificate.SharedKeys.v24069,
       maskMove950)]⟩,
     ⟨(blockIndex 17), (blockIndex 285), mark17, mark285, template108, [
       (EN.Certificate.SharedKeys.v23144, maskMove436), (EN.Certificate.SharedKeys.v24076,
       maskMove950)]⟩,
     ⟨(blockIndex 17), (blockIndex 286), mark17, mark286, template108, [
       (EN.Certificate.SharedKeys.v23137, maskMove437), (EN.Certificate.SharedKeys.v24070,
       maskMove951)]⟩,
     ⟨(blockIndex 17), (blockIndex 287), mark17, mark287, template108, [
       (EN.Certificate.SharedKeys.v23150, maskMove436), (EN.Certificate.SharedKeys.v24083,
       maskMove950)]⟩,
     ⟨(blockIndex 17), (blockIndex 288), mark17, mark288, template108, [
       (EN.Certificate.SharedKeys.v23126, maskMove436), (EN.Certificate.SharedKeys.v24060,
       maskMove950)]⟩,
     ⟨(blockIndex 17), (blockIndex 289), mark17, mark289, template108, [
       (EN.Certificate.SharedKeys.v23167, maskMove436), (EN.Certificate.SharedKeys.v24096,
       maskMove950)]⟩,
     ⟨(blockIndex 17), (blockIndex 290), mark17, mark290, template108, [
       (EN.Certificate.SharedKeys.v23166, maskMove436), (EN.Certificate.SharedKeys.v24095,
       maskMove950)]⟩,
     ⟨(blockIndex 17), (blockIndex 291), mark17, mark291, template108, [
       (EN.Certificate.SharedKeys.v23160, maskMove436), (EN.Certificate.SharedKeys.v24088,
       maskMove950)]⟩,
     ⟨(blockIndex 17), (blockIndex 292), mark17, mark292, template108, [
       (EN.Certificate.SharedKeys.v23168, maskMove436), (EN.Certificate.SharedKeys.v24097,
       maskMove950)]⟩,
     ⟨(blockIndex 17), (blockIndex 293), mark17, mark293, template108, [
       (EN.Certificate.SharedKeys.v23161, maskMove437), (EN.Certificate.SharedKeys.v24089,
       maskMove951)]⟩,
     ⟨(blockIndex 17), (blockIndex 294), mark17, mark294, template108, [
       (EN.Certificate.SharedKeys.v23164, maskMove436), (EN.Certificate.SharedKeys.v24093,
       maskMove950)]⟩,
     ⟨(blockIndex 17), (blockIndex 316), mark17, mark316, template89, [
       (EN.Certificate.SharedKeys.v23428, maskMove468), (EN.Certificate.SharedKeys.v24104,
       maskMove987)]⟩,
     ⟨(blockIndex 17), (blockIndex 318), mark17, mark318, template89, [
       (EN.Certificate.SharedKeys.v23429, maskMove469), (EN.Certificate.SharedKeys.v24105,
       maskMove989)]⟩,
     ⟨(blockIndex 17), (blockIndex 319), mark17, mark319, template89, [
       (EN.Certificate.SharedKeys.v23434, maskMove468), (EN.Certificate.SharedKeys.v24110,
       maskMove987)]⟩,
     ⟨(blockIndex 17), (blockIndex 320), mark17, mark320, template89, [
       (EN.Certificate.SharedKeys.v23446, maskMove468), (EN.Certificate.SharedKeys.v24111,
       maskMove987)]⟩,
     ⟨(blockIndex 17), (blockIndex 321), mark17, mark321, template89, [
       (EN.Certificate.SharedKeys.v23447, maskMove468), (EN.Certificate.SharedKeys.v24112,
       maskMove987)]⟩] (by checked_rfl)

end Representatives1568

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives1600


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 322), mark17, mark322, template89, [
      (EN.Certificate.SharedKeys.v23442, maskMove468), (EN.Certificate.SharedKeys.v24104,
      maskMove990)]⟩,
     ⟨(blockIndex 17), (blockIndex 325), mark17, mark325, template89, [
       (EN.Certificate.SharedKeys.v23443, maskMove469), (EN.Certificate.SharedKeys.v24105,
       maskMove992)]⟩,
     ⟨(blockIndex 17), (blockIndex 326), mark17, mark326, template89, [
       (EN.Certificate.SharedKeys.v23445, maskMove468), (EN.Certificate.SharedKeys.v24110,
       maskMove990)]⟩,
     ⟨(blockIndex 17), (blockIndex 327), mark17, mark327, template90, [
       (EN.Certificate.SharedKeys.v23462, maskMove470), (EN.Certificate.SharedKeys.v24123,
       maskMove993)]⟩,
     ⟨(blockIndex 17), (blockIndex 329), mark17, mark329, template90, [
       (EN.Certificate.SharedKeys.v23463, maskMove471), (EN.Certificate.SharedKeys.v24124,
       maskMove995)]⟩,
     ⟨(blockIndex 17), (blockIndex 330), mark17, mark330, template90, [
       (EN.Certificate.SharedKeys.v23468, maskMove470), (EN.Certificate.SharedKeys.v24129,
       maskMove993)]⟩,
     ⟨(blockIndex 17), (blockIndex 331), mark17, mark331, template90, [
       (EN.Certificate.SharedKeys.v23454, maskMove470), (EN.Certificate.SharedKeys.v24116,
       maskMove993)]⟩,
     ⟨(blockIndex 17), (blockIndex 332), mark17, mark332, template90, [
       (EN.Certificate.SharedKeys.v23480, maskMove470), (EN.Certificate.SharedKeys.v24130,
       maskMove993)]⟩,
     ⟨(blockIndex 17), (blockIndex 333), mark17, mark333, template90, [
       (EN.Certificate.SharedKeys.v23481, maskMove470), (EN.Certificate.SharedKeys.v24131,
       maskMove993)]⟩,
     ⟨(blockIndex 17), (blockIndex 334), mark17, mark334, template90, [
       (EN.Certificate.SharedKeys.v23476, maskMove470), (EN.Certificate.SharedKeys.v24123,
       maskMove996)]⟩,
     ⟨(blockIndex 17), (blockIndex 337), mark17, mark337, template90, [
       (EN.Certificate.SharedKeys.v23477, maskMove471), (EN.Certificate.SharedKeys.v24124,
       maskMove998)]⟩,
     ⟨(blockIndex 17), (blockIndex 338), mark17, mark338, template90, [
       (EN.Certificate.SharedKeys.v23479, maskMove470), (EN.Certificate.SharedKeys.v24129,
       maskMove996)]⟩,
     ⟨(blockIndex 22), (blockIndex 22), mark22, mark22, template109, [
       (EN.Certificate.SharedKeys.v02286, maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 23), mark22, mark23, template110, [
       (EN.Certificate.SharedKeys.v05887, maskMove17)]⟩,
     ⟨(blockIndex 22), (blockIndex 24), mark22, mark24, template109, [
       (EN.Certificate.SharedKeys.v02301, maskMove2)]⟩,
     ⟨(blockIndex 22), (blockIndex 25), mark22, mark25, template110, [
       (EN.Certificate.SharedKeys.v05893, maskMove17)]⟩,
     ⟨(blockIndex 22), (blockIndex 28), mark22, mark28, template109, [
       (EN.Certificate.SharedKeys.v02318, maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 29), mark22, mark29, template110, [
       (EN.Certificate.SharedKeys.v05899, maskMove17)]⟩,
     ⟨(blockIndex 22), (blockIndex 30), mark22, mark30, template109, [
       (EN.Certificate.SharedKeys.v02338, maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 31), mark22, mark31, template110, [
       (EN.Certificate.SharedKeys.v05894, maskMove19)]⟩,
     ⟨(blockIndex 22), (blockIndex 34), mark22, mark34, template110, [
       (EN.Certificate.SharedKeys.v05900, maskMove19)]⟩,
     ⟨(blockIndex 22), (blockIndex 35), mark22, mark35, template109, [
       (EN.Certificate.SharedKeys.v02355, maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 36), mark22, mark36, template110, [
       (EN.Certificate.SharedKeys.v05904, maskMove17)]⟩,
     ⟨(blockIndex 22), (blockIndex 37), mark22, mark37, template111, [
       (EN.Certificate.SharedKeys.v06815, maskMove21)]⟩,
     ⟨(blockIndex 22), (blockIndex 38), mark22, mark38, template111, [
       (EN.Certificate.SharedKeys.v06822, maskMove21)]⟩,
     ⟨(blockIndex 22), (blockIndex 40), mark22, mark40, template111, [
       (EN.Certificate.SharedKeys.v06834, maskMove21)]⟩,
     ⟨(blockIndex 22), (blockIndex 41), mark22, mark41, template111, [
       (EN.Certificate.SharedKeys.v06828, maskMove21)]⟩,
     ⟨(blockIndex 22), (blockIndex 42), mark22, mark42, template111, [
       (EN.Certificate.SharedKeys.v06841, maskMove21)]⟩,
     ⟨(blockIndex 22), (blockIndex 44), mark22, mark44, template111, [
       (EN.Certificate.SharedKeys.v06847, maskMove21)]⟩,
     ⟨(blockIndex 22), (blockIndex 45), mark22, mark45, template111, [
       (EN.Certificate.SharedKeys.v06853, maskMove21)]⟩,
     ⟨(blockIndex 22), (blockIndex 46), mark22, mark46, template112, [
       (EN.Certificate.SharedKeys.v02285, maskMove1)]⟩,
     ⟨(blockIndex 22), (blockIndex 47), mark22, mark47, template113, [
       (EN.Certificate.SharedKeys.v05909, maskMove23)]⟩] (by checked_rfl)

end Representatives1600

namespace Representatives1632


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 48), mark22, mark48, template112, [
      (EN.Certificate.SharedKeys.v02302, maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 49), mark22, mark49, template113, [
       (EN.Certificate.SharedKeys.v05892, maskMove23)]⟩,
     ⟨(blockIndex 22), (blockIndex 50), mark22, mark50, template112, [
       (EN.Certificate.SharedKeys.v02300, maskMove3)]⟩,
     ⟨(blockIndex 22), (blockIndex 51), mark22, mark51, template113, [
       (EN.Certificate.SharedKeys.v05915, maskMove24)]⟩,
     ⟨(blockIndex 22), (blockIndex 52), mark22, mark52, template112, [
       (EN.Certificate.SharedKeys.v02317, maskMove1)]⟩,
     ⟨(blockIndex 22), (blockIndex 53), mark22, mark53, template113, [
       (EN.Certificate.SharedKeys.v05922, maskMove23)]⟩,
     ⟨(blockIndex 22), (blockIndex 54), mark22, mark54, template112, [
       (EN.Certificate.SharedKeys.v02337, maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 55), mark22, mark55, template113, [
       (EN.Certificate.SharedKeys.v05928, maskMove23)]⟩,
     ⟨(blockIndex 22), (blockIndex 56), mark22, mark56, template112, [
       (EN.Certificate.SharedKeys.v02336, maskMove1)]⟩,
     ⟨(blockIndex 22), (blockIndex 57), mark22, mark57, template113, [
       (EN.Certificate.SharedKeys.v05945, maskMove23)]⟩,
     ⟨(blockIndex 22), (blockIndex 58), mark22, mark58, template112, [
       (EN.Certificate.SharedKeys.v02354, maskMove1)]⟩,
     ⟨(blockIndex 22), (blockIndex 59), mark22, mark59, template113, [
       (EN.Certificate.SharedKeys.v05932, maskMove26)]⟩,
     ⟨(blockIndex 22), (blockIndex 60), mark22, mark60, template113, [
       (EN.Certificate.SharedKeys.v05938, maskMove23)]⟩,
     ⟨(blockIndex 22), (blockIndex 61), mark22, mark61, template114, [
       (EN.Certificate.SharedKeys.v06859, maskMove27)]⟩,
     ⟨(blockIndex 22), (blockIndex 62), mark22, mark62, template114, [
       (EN.Certificate.SharedKeys.v06821, maskMove27)]⟩,
     ⟨(blockIndex 22), (blockIndex 63), mark22, mark63, template114, [
       (EN.Certificate.SharedKeys.v06865, maskMove28)]⟩,
     ⟨(blockIndex 22), (blockIndex 64), mark22, mark64, template114, [
       (EN.Certificate.SharedKeys.v06879, maskMove27)]⟩,
     ⟨(blockIndex 22), (blockIndex 65), mark22, mark65, template114, [
       (EN.Certificate.SharedKeys.v06872, maskMove27)]⟩,
     ⟨(blockIndex 22), (blockIndex 66), mark22, mark66, template114, [
       (EN.Certificate.SharedKeys.v06886, maskMove27)]⟩,
     ⟨(blockIndex 22), (blockIndex 67), mark22, mark67, template114, [
       (EN.Certificate.SharedKeys.v06907, maskMove27)]⟩,
     ⟨(blockIndex 22), (blockIndex 68), mark22, mark68, template114, [
       (EN.Certificate.SharedKeys.v06893, maskMove27)]⟩,
     ⟨(blockIndex 22), (blockIndex 69), mark22, mark69, template114, [
       (EN.Certificate.SharedKeys.v06900, maskMove27)]⟩,
     ⟨(blockIndex 22), (blockIndex 70), mark22, mark70, template115, [
       (EN.Certificate.SharedKeys.v08913, maskMove29)]⟩,
     ⟨(blockIndex 22), (blockIndex 71), mark22, mark71, template115, [
       (EN.Certificate.SharedKeys.v08919, maskMove30)]⟩,
     ⟨(blockIndex 22), (blockIndex 72), mark22, mark72, template115, [
       (EN.Certificate.SharedKeys.v08926, maskMove29)]⟩,
     ⟨(blockIndex 22), (blockIndex 73), mark22, mark73, template115, [
       (EN.Certificate.SharedKeys.v08933, maskMove29)]⟩,
     ⟨(blockIndex 22), (blockIndex 74), mark22, mark74, template115, [
       (EN.Certificate.SharedKeys.v08940, maskMove29)]⟩,
     ⟨(blockIndex 22), (blockIndex 75), mark22, mark75, template115, [
       (EN.Certificate.SharedKeys.v08947, maskMove29)]⟩,
     ⟨(blockIndex 22), (blockIndex 76), mark22, mark76, template115, [
       (EN.Certificate.SharedKeys.v08954, maskMove29)]⟩,
     ⟨(blockIndex 22), (blockIndex 77), mark22, mark77, template115, [
       (EN.Certificate.SharedKeys.v08961, maskMove29)]⟩,
     ⟨(blockIndex 22), (blockIndex 78), mark22, mark78, template115, [
       (EN.Certificate.SharedKeys.v08968, maskMove29)]⟩,
     ⟨(blockIndex 22), (blockIndex 79), mark22, mark79, template116, [
       (EN.Certificate.SharedKeys.v09362, maskMove31)]⟩] (by checked_rfl)

end Representatives1632

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives1664


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 80), mark22, mark80, template116, [
      (EN.Certificate.SharedKeys.v09367, maskMove33)]⟩,
     ⟨(blockIndex 22), (blockIndex 81), mark22, mark81, template116, [
       (EN.Certificate.SharedKeys.v09374, maskMove31)]⟩,
     ⟨(blockIndex 22), (blockIndex 82), mark22, mark82, template116, [
       (EN.Certificate.SharedKeys.v09380, maskMove31)]⟩,
     ⟨(blockIndex 22), (blockIndex 83), mark22, mark83, template116, [
       (EN.Certificate.SharedKeys.v09374, maskMove32)]⟩,
     ⟨(blockIndex 22), (blockIndex 84), mark22, mark84, template116, [
       (EN.Certificate.SharedKeys.v09386, maskMove31)]⟩,
     ⟨(blockIndex 22), (blockIndex 85), mark22, mark85, template116, [
       (EN.Certificate.SharedKeys.v09393, maskMove31)]⟩,
     ⟨(blockIndex 22), (blockIndex 86), mark22, mark86, template116, [
       (EN.Certificate.SharedKeys.v09393, maskMove32)]⟩,
     ⟨(blockIndex 22), (blockIndex 87), mark22, mark87, template116, [
       (EN.Certificate.SharedKeys.v09400, maskMove31)]⟩,
     ⟨(blockIndex 22), (blockIndex 88), mark22, mark88, template116, [
       (EN.Certificate.SharedKeys.v09400, maskMove32)]⟩,
     ⟨(blockIndex 22), (blockIndex 132), mark22, mark132, template117, [
       (EN.Certificate.SharedKeys.v08973, maskMove47)]⟩,
     ⟨(blockIndex 22), (blockIndex 133), mark22, mark133, template117, [
       (EN.Certificate.SharedKeys.v08924, maskMove47)]⟩,
     ⟨(blockIndex 22), (blockIndex 135), mark22, mark135, template117, [
       (EN.Certificate.SharedKeys.v08979, maskMove47)]⟩,
     ⟨(blockIndex 22), (blockIndex 136), mark22, mark136, template117, [
       (EN.Certificate.SharedKeys.v08991, maskMove47)]⟩,
     ⟨(blockIndex 22), (blockIndex 138), mark22, mark138, template117, [
       (EN.Certificate.SharedKeys.v08985, maskMove47)]⟩,
     ⟨(blockIndex 22), (blockIndex 139), mark22, mark139, template117, [
       (EN.Certificate.SharedKeys.v08998, maskMove47)]⟩,
     ⟨(blockIndex 22), (blockIndex 141), mark22, mark141, template118, [
       (EN.Certificate.SharedKeys.v09405, maskMove49)]⟩,
     ⟨(blockIndex 22), (blockIndex 142), mark22, mark142, template118, [
       (EN.Certificate.SharedKeys.v09372, maskMove49)]⟩,
     ⟨(blockIndex 22), (blockIndex 144), mark22, mark144, template118, [
       (EN.Certificate.SharedKeys.v09416, maskMove49)]⟩,
     ⟨(blockIndex 22), (blockIndex 145), mark22, mark145, template118, [
       (EN.Certificate.SharedKeys.v09410, maskMove51)]⟩,
     ⟨(blockIndex 22), (blockIndex 146), mark22, mark146, template118, [
       (EN.Certificate.SharedKeys.v09428, maskMove49)]⟩,
     ⟨(blockIndex 22), (blockIndex 148), mark22, mark148, template118, [
       (EN.Certificate.SharedKeys.v09422, maskMove49)]⟩,
     ⟨(blockIndex 22), (blockIndex 149), mark22, mark149, template118, [
       (EN.Certificate.SharedKeys.v09435, maskMove49)]⟩,
     ⟨(blockIndex 22), (blockIndex 151), mark22, mark151, template119, [
       (EN.Certificate.SharedKeys.v12141, maskMove53)]⟩,
     ⟨(blockIndex 22), (blockIndex 152), mark22, mark152, template119, [
       (EN.Certificate.SharedKeys.v12147, maskMove54)]⟩,
     ⟨(blockIndex 22), (blockIndex 154), mark22, mark154, template119, [
       (EN.Certificate.SharedKeys.v12153, maskMove53)]⟩,
     ⟨(blockIndex 22), (blockIndex 155), mark22, mark155, template119, [
       (EN.Certificate.SharedKeys.v12160, maskMove53)]⟩,
     ⟨(blockIndex 22), (blockIndex 157), mark22, mark157, template119, [
       (EN.Certificate.SharedKeys.v12166, maskMove53)]⟩,
     ⟨(blockIndex 22), (blockIndex 158), mark22, mark158, template119, [
       (EN.Certificate.SharedKeys.v12172, maskMove53)]⟩,
     ⟨(blockIndex 22), (blockIndex 159), mark22, mark159, template119, [
       (EN.Certificate.SharedKeys.v12179, maskMove53)]⟩,
     ⟨(blockIndex 22), (blockIndex 161), mark22, mark161, template120, [
       (EN.Certificate.SharedKeys.v12238, maskMove58)]⟩,
     ⟨(blockIndex 22), (blockIndex 162), mark22, mark162, template120, [
       (EN.Certificate.SharedKeys.v12243, maskMove61)]⟩,
     ⟨(blockIndex 22), (blockIndex 164), mark22, mark164, template120, [
       (EN.Certificate.SharedKeys.v12248, maskMove58)]⟩] (by checked_rfl)

end Representatives1664

namespace Representatives1696


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 165), mark22, mark165, template120, [
      (EN.Certificate.SharedKeys.v12243, maskMove64)]⟩,
     ⟨(blockIndex 22), (blockIndex 166), mark22, mark166, template120, [
       (EN.Certificate.SharedKeys.v12254, maskMove58)]⟩,
     ⟨(blockIndex 22), (blockIndex 168), mark22, mark168, template120, [
       (EN.Certificate.SharedKeys.v12254, maskMove60)]⟩,
     ⟨(blockIndex 22), (blockIndex 169), mark22, mark169, template120, [
       (EN.Certificate.SharedKeys.v12260, maskMove58)]⟩,
     ⟨(blockIndex 22), (blockIndex 170), mark22, mark170, template120, [
       (EN.Certificate.SharedKeys.v12260, maskMove59)]⟩,
     ⟨(blockIndex 22), (blockIndex 172), mark22, mark172, template121, [
       (EN.Certificate.SharedKeys.v02284, maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 173), mark22, mark173, template122, [
       (EN.Certificate.SharedKeys.v11985, maskMove74)]⟩,
     ⟨(blockIndex 22), (blockIndex 174), mark22, mark174, template121, [
       (EN.Certificate.SharedKeys.v02299, maskMove2)]⟩,
     ⟨(blockIndex 22), (blockIndex 175), mark22, mark175, template122, [
       (EN.Certificate.SharedKeys.v11991, maskMove75)]⟩,
     ⟨(blockIndex 22), (blockIndex 178), mark22, mark178, template121, [
       (EN.Certificate.SharedKeys.v02316, maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 179), mark22, mark179, template122, [
       (EN.Certificate.SharedKeys.v11956, maskMove74)]⟩,
     ⟨(blockIndex 22), (blockIndex 180), mark22, mark180, template121, [
       (EN.Certificate.SharedKeys.v02335, maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 181), mark22, mark181, template122, [
       (EN.Certificate.SharedKeys.v11998, maskMove74)]⟩,
     ⟨(blockIndex 22), (blockIndex 184), mark22, mark184, template121, [
       (EN.Certificate.SharedKeys.v02353, maskMove0)]⟩,
     ⟨(blockIndex 22), (blockIndex 185), mark22, mark185, template122, [
       (EN.Certificate.SharedKeys.v12004, maskMove74)]⟩,
     ⟨(blockIndex 22), (blockIndex 186), mark22, mark186, template122, [
       (EN.Certificate.SharedKeys.v11973, maskMove74)]⟩,
     ⟨(blockIndex 22), (blockIndex 187), mark22, mark187, template123, [
       (EN.Certificate.SharedKeys.v12474, maskMove79)]⟩,
     ⟨(blockIndex 22), (blockIndex 188), mark22, mark188, template123, [
       (EN.Certificate.SharedKeys.v12479, maskMove81)]⟩,
     ⟨(blockIndex 22), (blockIndex 190), mark22, mark190, template123, [
       (EN.Certificate.SharedKeys.v12453, maskMove79)]⟩,
     ⟨(blockIndex 22), (blockIndex 191), mark22, mark191, template123, [
       (EN.Certificate.SharedKeys.v12453, maskMove80)]⟩,
     ⟨(blockIndex 22), (blockIndex 192), mark22, mark192, template123, [
       (EN.Certificate.SharedKeys.v12490, maskMove79)]⟩,
     ⟨(blockIndex 22), (blockIndex 194), mark22, mark194, template123, [
       (EN.Certificate.SharedKeys.v12495, maskMove79)]⟩,
     ⟨(blockIndex 22), (blockIndex 195), mark22, mark195, template123, [
       (EN.Certificate.SharedKeys.v12484, maskMove79)]⟩,
     ⟨(blockIndex 22), (blockIndex 196), mark22, mark196, template124, [
       (EN.Certificate.SharedKeys.v13033, maskMove89)]⟩,
     ⟨(blockIndex 22), (blockIndex 197), mark22, mark197, template124, [
       (EN.Certificate.SharedKeys.v13038, maskMove89)]⟩,
     ⟨(blockIndex 22), (blockIndex 199), mark22, mark199, template124, [
       (EN.Certificate.SharedKeys.v13044, maskMove89)]⟩,
     ⟨(blockIndex 22), (blockIndex 200), mark22, mark200, template124, [
       (EN.Certificate.SharedKeys.v13040, maskMove91)]⟩,
     ⟨(blockIndex 22), (blockIndex 202), mark22, mark202, template124, [
       (EN.Certificate.SharedKeys.v13046, maskMove91)]⟩,
     ⟨(blockIndex 22), (blockIndex 203), mark22, mark203, template124, [
       (EN.Certificate.SharedKeys.v13054, maskMove89)]⟩,
     ⟨(blockIndex 22), (blockIndex 204), mark22, mark204, template124, [
       (EN.Certificate.SharedKeys.v13050, maskMove89)]⟩,
     ⟨(blockIndex 22), (blockIndex 205), mark22, mark205, template125, [
       (EN.Certificate.SharedKeys.v13192, maskMove92)]⟩,
     ⟨(blockIndex 22), (blockIndex 206), mark22, mark206, template125, [
       (EN.Certificate.SharedKeys.v13199, maskMove92)]⟩] (by checked_rfl)

end Representatives1696

end EN.Certificate.ReplayFlagActions.Block341
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives1728


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 208), mark22, mark208, template125, [
      (EN.Certificate.SharedKeys.v13205, maskMove92)]⟩,
     ⟨(blockIndex 22), (blockIndex 209), mark22, mark209, template125, [
       (EN.Certificate.SharedKeys.v13148, maskMove92)]⟩,
     ⟨(blockIndex 22), (blockIndex 210), mark22, mark210, template125, [
       (EN.Certificate.SharedKeys.v13224, maskMove92)]⟩,
     ⟨(blockIndex 22), (blockIndex 212), mark22, mark212, template125, [
       (EN.Certificate.SharedKeys.v13211, maskMove92)]⟩,
     ⟨(blockIndex 22), (blockIndex 213), mark22, mark213, template125, [
       (EN.Certificate.SharedKeys.v13230, maskMove92)]⟩,
     ⟨(blockIndex 22), (blockIndex 214), mark22, mark214, template125, [
       (EN.Certificate.SharedKeys.v13217, maskMove92)]⟩,
     ⟨(blockIndex 22), (blockIndex 215), mark22, mark215, template126, [
       (EN.Certificate.SharedKeys.v13058, maskMove94)]⟩,
     ⟨(blockIndex 22), (blockIndex 216), mark22, mark216, template126, [
       (EN.Certificate.SharedKeys.v13037, maskMove94)]⟩,
     ⟨(blockIndex 22), (blockIndex 217), mark22, mark217, template126, [
       (EN.Certificate.SharedKeys.v13064, maskMove95)]⟩,
     ⟨(blockIndex 22), (blockIndex 218), mark22, mark218, template126, [
       (EN.Certificate.SharedKeys.v13071, maskMove94)]⟩,
     ⟨(blockIndex 22), (blockIndex 219), mark22, mark219, template126, [
       (EN.Certificate.SharedKeys.v13092, maskMove96)]⟩,
     ⟨(blockIndex 22), (blockIndex 220), mark22, mark220, template126, [
       (EN.Certificate.SharedKeys.v13101, maskMove94)]⟩,
     ⟨(blockIndex 22), (blockIndex 221), mark22, mark221, template126, [
       (EN.Certificate.SharedKeys.v13096, maskMove97)]⟩,
     ⟨(blockIndex 22), (blockIndex 222), mark22, mark222, template126, [
       (EN.Certificate.SharedKeys.v13078, maskMove94)]⟩,
     ⟨(blockIndex 22), (blockIndex 223), mark22, mark223, template126, [
       (EN.Certificate.SharedKeys.v13085, maskMove94)]⟩,
     ⟨(blockIndex 22), (blockIndex 224), mark22, mark224, template127, [
       (EN.Certificate.SharedKeys.v13236, maskMove98)]⟩,
     ⟨(blockIndex 22), (blockIndex 225), mark22, mark225, template127, [
       (EN.Certificate.SharedKeys.v13198, maskMove98)]⟩,
     ⟨(blockIndex 22), (blockIndex 226), mark22, mark226, template127, [
       (EN.Certificate.SharedKeys.v13242, maskMove99)]⟩,
     ⟨(blockIndex 22), (blockIndex 227), mark22, mark227, template127, [
       (EN.Certificate.SharedKeys.v13249, maskMove98)]⟩,
     ⟨(blockIndex 22), (blockIndex 228), mark22, mark228, template127, [
       (EN.Certificate.SharedKeys.v13154, maskMove98)]⟩,
     ⟨(blockIndex 22), (blockIndex 229), mark22, mark229, template127, [
       (EN.Certificate.SharedKeys.v13270, maskMove98)]⟩,
     ⟨(blockIndex 22), (blockIndex 230), mark22, mark230, template127, [
       (EN.Certificate.SharedKeys.v13284, maskMove98)]⟩,
     ⟨(blockIndex 22), (blockIndex 231), mark22, mark231, template127, [
       (EN.Certificate.SharedKeys.v13277, maskMove98)]⟩,
     ⟨(blockIndex 22), (blockIndex 232), mark22, mark232, template127, [
       (EN.Certificate.SharedKeys.v13256, maskMove98)]⟩,
     ⟨(blockIndex 22), (blockIndex 233), mark22, mark233, template127, [
       (EN.Certificate.SharedKeys.v13263, maskMove98)]⟩,
     ⟨(blockIndex 22), (blockIndex 234), mark22, mark234, template128, [
       (EN.Certificate.SharedKeys.v13830, maskMove100)]⟩,
     ⟨(blockIndex 22), (blockIndex 235), mark22, mark235, template128, [
       (EN.Certificate.SharedKeys.v13836, maskMove101)]⟩,
     ⟨(blockIndex 22), (blockIndex 236), mark22, mark236, template128, [
       (EN.Certificate.SharedKeys.v13843, maskMove100)]⟩,
     ⟨(blockIndex 22), (blockIndex 237), mark22, mark237, template128, [
       (EN.Certificate.SharedKeys.v13850, maskMove100)]⟩,
     ⟨(blockIndex 22), (blockIndex 238), mark22, mark238, template128, [
       (EN.Certificate.SharedKeys.v13878, maskMove100)]⟩,
     ⟨(blockIndex 22), (blockIndex 239), mark22, mark239, template128, [
       (EN.Certificate.SharedKeys.v13885, maskMove100)]⟩,
     ⟨(blockIndex 22), (blockIndex 240), mark22, mark240, template128, [
       (EN.Certificate.SharedKeys.v13857, maskMove100)]⟩] (by checked_rfl)

end Representatives1728

namespace Representatives1760


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 241), mark22, mark241, template128, [
      (EN.Certificate.SharedKeys.v13892, maskMove100)]⟩,
     ⟨(blockIndex 22), (blockIndex 242), mark22, mark242, template128, [
       (EN.Certificate.SharedKeys.v13864, maskMove100)]⟩,
     ⟨(blockIndex 22), (blockIndex 243), mark22, mark243, template128, [
       (EN.Certificate.SharedKeys.v13871, maskMove100)]⟩,
     ⟨(blockIndex 22), (blockIndex 244), mark22, mark244, template129, [
       (EN.Certificate.SharedKeys.v14106, maskMove102)]⟩,
     ⟨(blockIndex 22), (blockIndex 245), mark22, mark245, template129, [
       (EN.Certificate.SharedKeys.v14112, maskMove103)]⟩,
     ⟨(blockIndex 22), (blockIndex 246), mark22, mark246, template129, [
       (EN.Certificate.SharedKeys.v14119, maskMove102)]⟩,
     ⟨(blockIndex 22), (blockIndex 247), mark22, mark247, template129, [
       (EN.Certificate.SharedKeys.v14126, maskMove102)]⟩,
     ⟨(blockIndex 22), (blockIndex 248), mark22, mark248, template129, [
       (EN.Certificate.SharedKeys.v14061, maskMove102)]⟩,
     ⟨(blockIndex 22), (blockIndex 249), mark22, mark249, template129, [
       (EN.Certificate.SharedKeys.v14154, maskMove102)]⟩,
     ⟨(blockIndex 22), (blockIndex 250), mark22, mark250, template129, [
       (EN.Certificate.SharedKeys.v14161, maskMove102)]⟩,
     ⟨(blockIndex 22), (blockIndex 251), mark22, mark251, template129, [
       (EN.Certificate.SharedKeys.v14133, maskMove102)]⟩,
     ⟨(blockIndex 22), (blockIndex 252), mark22, mark252, template129, [
       (EN.Certificate.SharedKeys.v14168, maskMove102)]⟩,
     ⟨(blockIndex 22), (blockIndex 253), mark22, mark253, template129, [
       (EN.Certificate.SharedKeys.v14140, maskMove102)]⟩,
     ⟨(blockIndex 22), (blockIndex 254), mark22, mark254, template129, [
       (EN.Certificate.SharedKeys.v14147, maskMove102)]⟩,
     ⟨(blockIndex 22), (blockIndex 295), mark22, mark295, template130, [
       (EN.Certificate.SharedKeys.v13897, maskMove114)]⟩,
     ⟨(blockIndex 22), (blockIndex 296), mark22, mark296, template130, [
       (EN.Certificate.SharedKeys.v13841, maskMove114)]⟩,
     ⟨(blockIndex 22), (blockIndex 298), mark22, mark298, template130, [
       (EN.Certificate.SharedKeys.v13903, maskMove114)]⟩,
     ⟨(blockIndex 22), (blockIndex 299), mark22, mark299, template130, [
       (EN.Certificate.SharedKeys.v13928, maskMove114)]⟩,
     ⟨(blockIndex 22), (blockIndex 301), mark22, mark301, template130, [
       (EN.Certificate.SharedKeys.v13922, maskMove114)]⟩,
     ⟨(blockIndex 22), (blockIndex 302), mark22, mark302, template130, [
       (EN.Certificate.SharedKeys.v13909, maskMove114)]⟩,
     ⟨(blockIndex 22), (blockIndex 304), mark22, mark304, template130, [
       (EN.Certificate.SharedKeys.v13916, maskMove114)]⟩,
     ⟨(blockIndex 22), (blockIndex 305), mark22, mark305, template131, [
       (EN.Certificate.SharedKeys.v14173, maskMove116)]⟩,
     ⟨(blockIndex 22), (blockIndex 306), mark22, mark306, template131, [
       (EN.Certificate.SharedKeys.v14117, maskMove116)]⟩,
     ⟨(blockIndex 22), (blockIndex 308), mark22, mark308, template131, [
       (EN.Certificate.SharedKeys.v14179, maskMove116)]⟩,
     ⟨(blockIndex 22), (blockIndex 309), mark22, mark309, template131, [
       (EN.Certificate.SharedKeys.v14066, maskMove116)]⟩,
     ⟨(blockIndex 22), (blockIndex 310), mark22, mark310, template131, [
       (EN.Certificate.SharedKeys.v14204, maskMove116)]⟩,
     ⟨(blockIndex 22), (blockIndex 312), mark22, mark312, template131, [
       (EN.Certificate.SharedKeys.v14198, maskMove116)]⟩,
     ⟨(blockIndex 22), (blockIndex 313), mark22, mark313, template131, [
       (EN.Certificate.SharedKeys.v14185, maskMove116)]⟩,
     ⟨(blockIndex 22), (blockIndex 315), mark22, mark315, template131, [
       (EN.Certificate.SharedKeys.v14192, maskMove116)]⟩,
     ⟨(blockIndex 22), (blockIndex 316), mark22, mark316, template132, [
       (EN.Certificate.SharedKeys.v14330, maskMove118)]⟩,
     ⟨(blockIndex 22), (blockIndex 317), mark22, mark317, template132, [
       (EN.Certificate.SharedKeys.v14336, maskMove119)]⟩,
     ⟨(blockIndex 22), (blockIndex 319), mark22, mark319, template132, [
       (EN.Certificate.SharedKeys.v14342, maskMove118)]⟩] (by checked_rfl)

end Representatives1760

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives1792


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 320), mark22, mark320, template132, [
      (EN.Certificate.SharedKeys.v14365, maskMove118)]⟩,
     ⟨(blockIndex 22), (blockIndex 322), mark22, mark322, template132, [
       (EN.Certificate.SharedKeys.v14348, maskMove118)]⟩,
     ⟨(blockIndex 22), (blockIndex 323), mark22, mark323, template132, [
       (EN.Certificate.SharedKeys.v14371, maskMove118)]⟩,
     ⟨(blockIndex 22), (blockIndex 324), mark22, mark324, template132, [
       (EN.Certificate.SharedKeys.v14353, maskMove124)]⟩,
     ⟨(blockIndex 22), (blockIndex 326), mark22, mark326, template132, [
       (EN.Certificate.SharedKeys.v14358, maskMove118)]⟩,
     ⟨(blockIndex 22), (blockIndex 327), mark22, mark327, template133, [
       (EN.Certificate.SharedKeys.v14422, maskMove128)]⟩,
     ⟨(blockIndex 22), (blockIndex 328), mark22, mark328, template133, [
       (EN.Certificate.SharedKeys.v14428, maskMove129)]⟩,
     ⟨(blockIndex 22), (blockIndex 330), mark22, mark330, template133, [
       (EN.Certificate.SharedKeys.v14434, maskMove128)]⟩,
     ⟨(blockIndex 22), (blockIndex 331), mark22, mark331, template133, [
       (EN.Certificate.SharedKeys.v14406, maskMove128)]⟩,
     ⟨(blockIndex 22), (blockIndex 332), mark22, mark332, template133, [
       (EN.Certificate.SharedKeys.v14457, maskMove128)]⟩,
     ⟨(blockIndex 22), (blockIndex 334), mark22, mark334, template133, [
       (EN.Certificate.SharedKeys.v14440, maskMove128)]⟩,
     ⟨(blockIndex 22), (blockIndex 335), mark22, mark335, template133, [
       (EN.Certificate.SharedKeys.v14463, maskMove128)]⟩,
     ⟨(blockIndex 22), (blockIndex 336), mark22, mark336, template133, [
       (EN.Certificate.SharedKeys.v14445, maskMove134)]⟩,
     ⟨(blockIndex 22), (blockIndex 338), mark22, mark338, template133, [
       (EN.Certificate.SharedKeys.v14450, maskMove128)]⟩,
     ⟨(blockIndex 23), (blockIndex 23), mark23, mark23, template134, [
       (EN.Certificate.SharedKeys.v16485, maskMove149), (EN.Certificate.SharedKeys.v24293,
       maskMove686)]⟩,
     ⟨(blockIndex 23), (blockIndex 24), mark23, mark24, template135, [
       (EN.Certificate.SharedKeys.v05893, maskMove17)]⟩,
     ⟨(blockIndex 23), (blockIndex 25), mark23, mark25, template134, [
       (EN.Certificate.SharedKeys.v16488, maskMove149), (EN.Certificate.SharedKeys.v24294,
       maskMove686)]⟩,
     ⟨(blockIndex 23), (blockIndex 28), mark23, mark28, template135, [
       (EN.Certificate.SharedKeys.v05899, maskMove17)]⟩,
     ⟨(blockIndex 23), (blockIndex 29), mark23, mark29, template134, [
       (EN.Certificate.SharedKeys.v16489, maskMove149), (EN.Certificate.SharedKeys.v24295,
       maskMove686)]⟩,
     ⟨(blockIndex 23), (blockIndex 30), mark23, mark30, template135, [
       (EN.Certificate.SharedKeys.v05894, maskMove19)]⟩,
     ⟨(blockIndex 23), (blockIndex 31), mark23, mark31, template134, [
       (EN.Certificate.SharedKeys.v16486, maskMove149), (EN.Certificate.SharedKeys.v24297,
       maskMove686)]⟩,
     ⟨(blockIndex 23), (blockIndex 34), mark23, mark34, template134, [
       (EN.Certificate.SharedKeys.v16487, maskMove150), (EN.Certificate.SharedKeys.v24296,
       maskMove687)]⟩,
     ⟨(blockIndex 23), (blockIndex 35), mark23, mark35, template135, [
       (EN.Certificate.SharedKeys.v05904, maskMove17)]⟩,
     ⟨(blockIndex 23), (blockIndex 36), mark23, mark36, template134, [
       (EN.Certificate.SharedKeys.v16490, maskMove149), (EN.Certificate.SharedKeys.v24299,
       maskMove686)]⟩,
     ⟨(blockIndex 23), (blockIndex 37), mark23, mark37, template136, [
       (EN.Certificate.SharedKeys.v17254, maskMove152), (EN.Certificate.SharedKeys.v24364,
       maskMove688)]⟩,
     ⟨(blockIndex 23), (blockIndex 38), mark23, mark38, template136, [
       (EN.Certificate.SharedKeys.v17255, maskMove152), (EN.Certificate.SharedKeys.v24366,
       maskMove688)]⟩,
     ⟨(blockIndex 23), (blockIndex 40), mark23, mark40, template136, [
       (EN.Certificate.SharedKeys.v17257, maskMove152), (EN.Certificate.SharedKeys.v24367,
       maskMove688)]⟩,
     ⟨(blockIndex 23), (blockIndex 41), mark23, mark41, template136, [
       (EN.Certificate.SharedKeys.v17256, maskMove152), (EN.Certificate.SharedKeys.v24365,
       maskMove688)]⟩,
     ⟨(blockIndex 23), (blockIndex 42), mark23, mark42, template136, [
       (EN.Certificate.SharedKeys.v17255, maskMove154), (EN.Certificate.SharedKeys.v24369,
       maskMove688)]⟩,
     ⟨(blockIndex 23), (blockIndex 44), mark23, mark44, template136, [
       (EN.Certificate.SharedKeys.v17256, maskMove154), (EN.Certificate.SharedKeys.v24368,
       maskMove688)]⟩,
     ⟨(blockIndex 23), (blockIndex 45), mark23, mark45, template136, [
       (EN.Certificate.SharedKeys.v17258, maskMove152), (EN.Certificate.SharedKeys.v24372,
       maskMove688)]⟩,
     ⟨(blockIndex 23), (blockIndex 46), mark23, mark46, template137, [
       (EN.Certificate.SharedKeys.v05886, maskMove18)]⟩] (by checked_rfl)

end Representatives1792

namespace Representatives1824


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 47), mark23, mark47, template138, [
      (EN.Certificate.SharedKeys.v18374, maskMove159), (EN.Certificate.SharedKeys.v26027,
      maskMove696)]⟩,
     ⟨(blockIndex 23), (blockIndex 49), mark23, mark49, template138, [
       (EN.Certificate.SharedKeys.v18375, maskMove159), (EN.Certificate.SharedKeys.v26028,
       maskMove696)]⟩,
     ⟨(blockIndex 23), (blockIndex 50), mark23, mark50, template137, [
       (EN.Certificate.SharedKeys.v05891, maskMove18)]⟩,
     ⟨(blockIndex 23), (blockIndex 51), mark23, mark51, template138, [
       (EN.Certificate.SharedKeys.v18376, maskMove159), (EN.Certificate.SharedKeys.v26029,
       maskMove696)]⟩,
     ⟨(blockIndex 23), (blockIndex 52), mark23, mark52, template137, [
       (EN.Certificate.SharedKeys.v05898, maskMove18)]⟩,
     ⟨(blockIndex 23), (blockIndex 53), mark23, mark53, template138, [
       (EN.Certificate.SharedKeys.v18377, maskMove159), (EN.Certificate.SharedKeys.v26030,
       maskMove696)]⟩,
     ⟨(blockIndex 23), (blockIndex 54), mark23, mark54, template137, [
       (EN.Certificate.SharedKeys.v05892, maskMove19)]⟩,
     ⟨(blockIndex 23), (blockIndex 55), mark23, mark55, template138, [
       (EN.Certificate.SharedKeys.v18375, maskMove161), (EN.Certificate.SharedKeys.v26031,
       maskMove696)]⟩,
     ⟨(blockIndex 23), (blockIndex 56), mark23, mark56, template137, [
       (EN.Certificate.SharedKeys.v05891, maskMove20)]⟩,
     ⟨(blockIndex 23), (blockIndex 57), mark23, mark57, template138, [
       (EN.Certificate.SharedKeys.v18376, maskMove161), (EN.Certificate.SharedKeys.v26033,
       maskMove696)]⟩,
     ⟨(blockIndex 23), (blockIndex 58), mark23, mark58, template137, [
       (EN.Certificate.SharedKeys.v05903, maskMove18)]⟩,
     ⟨(blockIndex 23), (blockIndex 59), mark23, mark59, template138, [
       (EN.Certificate.SharedKeys.v18378, maskMove159), (EN.Certificate.SharedKeys.v26035,
       maskMove696)]⟩,
     ⟨(blockIndex 23), (blockIndex 60), mark23, mark60, template138, [
       (EN.Certificate.SharedKeys.v18379, maskMove159), (EN.Certificate.SharedKeys.v26034,
       maskMove696)]⟩,
     ⟨(blockIndex 23), (blockIndex 61), mark23, mark61, template139, [
       (EN.Certificate.SharedKeys.v18557, maskMove165), (EN.Certificate.SharedKeys.v26216,
       maskMove698)]⟩,
     ⟨(blockIndex 23), (blockIndex 62), mark23, mark62, template139, [
       (EN.Certificate.SharedKeys.v18558, maskMove165), (EN.Certificate.SharedKeys.v26217,
       maskMove698)]⟩,
     ⟨(blockIndex 23), (blockIndex 63), mark23, mark63, template139, [
       (EN.Certificate.SharedKeys.v18559, maskMove165), (EN.Certificate.SharedKeys.v26219,
       maskMove698)]⟩,
     ⟨(blockIndex 23), (blockIndex 64), mark23, mark64, template139, [
       (EN.Certificate.SharedKeys.v18561, maskMove165), (EN.Certificate.SharedKeys.v26220,
       maskMove698)]⟩,
     ⟨(blockIndex 23), (blockIndex 65), mark23, mark65, template139, [
       (EN.Certificate.SharedKeys.v18560, maskMove165), (EN.Certificate.SharedKeys.v26218,
       maskMove698)]⟩,
     ⟨(blockIndex 23), (blockIndex 66), mark23, mark66, template139, [
       (EN.Certificate.SharedKeys.v18562, maskMove165), (EN.Certificate.SharedKeys.v26221,
       maskMove698)]⟩,
     ⟨(blockIndex 23), (blockIndex 67), mark23, mark67, template139, [
       (EN.Certificate.SharedKeys.v18563, maskMove165), (EN.Certificate.SharedKeys.v26223,
       maskMove698)]⟩,
     ⟨(blockIndex 23), (blockIndex 68), mark23, mark68, template139, [
       (EN.Certificate.SharedKeys.v18565, maskMove165), (EN.Certificate.SharedKeys.v26225,
       maskMove698)]⟩,
     ⟨(blockIndex 23), (blockIndex 69), mark23, mark69, template139, [
       (EN.Certificate.SharedKeys.v18566, maskMove165), (EN.Certificate.SharedKeys.v26224,
       maskMove698)]⟩,
     ⟨(blockIndex 23), (blockIndex 70), mark23, mark70, template140, [
       (EN.Certificate.SharedKeys.v18557, maskMove174), (EN.Certificate.SharedKeys.v26773,
       maskMove703)]⟩,
     ⟨(blockIndex 23), (blockIndex 71), mark23, mark71, template140, [
       (EN.Certificate.SharedKeys.v18562, maskMove174), (EN.Certificate.SharedKeys.v26774,
       maskMove703)]⟩,
     ⟨(blockIndex 23), (blockIndex 72), mark23, mark72, template140, [
       (EN.Certificate.SharedKeys.v18563, maskMove174), (EN.Certificate.SharedKeys.v26775,
       maskMove703)]⟩,
     ⟨(blockIndex 23), (blockIndex 73), mark23, mark73, template140, [
       (EN.Certificate.SharedKeys.v18564, maskMove174), (EN.Certificate.SharedKeys.v26776,
       maskMove703)]⟩,
     ⟨(blockIndex 23), (blockIndex 74), mark23, mark74, template140, [
       (EN.Certificate.SharedKeys.v18558, maskMove174), (EN.Certificate.SharedKeys.v26778,
       maskMove703)]⟩,
     ⟨(blockIndex 23), (blockIndex 75), mark23, mark75, template140, [
       (EN.Certificate.SharedKeys.v18559, maskMove174), (EN.Certificate.SharedKeys.v26779,
       maskMove703)]⟩,
     ⟨(blockIndex 23), (blockIndex 76), mark23, mark76, template140, [
       (EN.Certificate.SharedKeys.v18560, maskMove174), (EN.Certificate.SharedKeys.v26777,
       maskMove703)]⟩,
     ⟨(blockIndex 23), (blockIndex 77), mark23, mark77, template140, [
       (EN.Certificate.SharedKeys.v18565, maskMove174), (EN.Certificate.SharedKeys.v26783,
       maskMove703)]⟩,
     ⟨(blockIndex 23), (blockIndex 78), mark23, mark78, template140, [
       (EN.Certificate.SharedKeys.v18566, maskMove174), (EN.Certificate.SharedKeys.v26781,
       maskMove703)]⟩,
     ⟨(blockIndex 23), (blockIndex 79), mark23, mark79, template141, [
       (EN.Certificate.SharedKeys.v19355, maskMove176), (EN.Certificate.SharedKeys.v26905,
       maskMove705)]⟩] (by checked_rfl)

end Representatives1824

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives1856


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 80), mark23, mark80, template141, [
      (EN.Certificate.SharedKeys.v19356, maskMove176), (EN.Certificate.SharedKeys.v26907,
      maskMove705)]⟩,
     ⟨(blockIndex 23), (blockIndex 81), mark23, mark81, template141, [
       (EN.Certificate.SharedKeys.v19357, maskMove176), (EN.Certificate.SharedKeys.v26908,
       maskMove705)]⟩,
     ⟨(blockIndex 23), (blockIndex 82), mark23, mark82, template141, [
       (EN.Certificate.SharedKeys.v19358, maskMove176), (EN.Certificate.SharedKeys.v26909,
       maskMove705)]⟩,
     ⟨(blockIndex 23), (blockIndex 83), mark23, mark83, template141, [
       (EN.Certificate.SharedKeys.v19357, maskMove177), (EN.Certificate.SharedKeys.v26906,
       maskMove705)]⟩,
     ⟨(blockIndex 23), (blockIndex 84), mark23, mark84, template141, [
       (EN.Certificate.SharedKeys.v19356, maskMove178), (EN.Certificate.SharedKeys.v26911,
       maskMove705)]⟩,
     ⟨(blockIndex 23), (blockIndex 85), mark23, mark85, template141, [
       (EN.Certificate.SharedKeys.v19357, maskMove178), (EN.Certificate.SharedKeys.v26912,
       maskMove705)]⟩,
     ⟨(blockIndex 23), (blockIndex 86), mark23, mark86, template141, [
       (EN.Certificate.SharedKeys.v19357, maskMove179), (EN.Certificate.SharedKeys.v26910,
       maskMove705)]⟩,
     ⟨(blockIndex 23), (blockIndex 87), mark23, mark87, template141, [
       (EN.Certificate.SharedKeys.v19359, maskMove176), (EN.Certificate.SharedKeys.v26916,
       maskMove705)]⟩,
     ⟨(blockIndex 23), (blockIndex 88), mark23, mark88, template141, [
       (EN.Certificate.SharedKeys.v19359, maskMove177), (EN.Certificate.SharedKeys.v26914,
       maskMove705)]⟩,
     ⟨(blockIndex 23), (blockIndex 132), mark23, mark132, template142, [
       (EN.Certificate.SharedKeys.v22500, maskMove223), (EN.Certificate.SharedKeys.v30324,
       maskMove744)]⟩,
     ⟨(blockIndex 23), (blockIndex 133), mark23, mark133, template142, [
       (EN.Certificate.SharedKeys.v22501, maskMove223), (EN.Certificate.SharedKeys.v30325,
       maskMove744)]⟩,
     ⟨(blockIndex 23), (blockIndex 135), mark23, mark135, template142, [
       (EN.Certificate.SharedKeys.v22502, maskMove223), (EN.Certificate.SharedKeys.v30326,
       maskMove744)]⟩,
     ⟨(blockIndex 23), (blockIndex 136), mark23, mark136, template142, [
       (EN.Certificate.SharedKeys.v22501, maskMove225), (EN.Certificate.SharedKeys.v30327,
       maskMove744)]⟩,
     ⟨(blockIndex 23), (blockIndex 138), mark23, mark138, template142, [
       (EN.Certificate.SharedKeys.v22503, maskMove223), (EN.Certificate.SharedKeys.v30331,
       maskMove744)]⟩,
     ⟨(blockIndex 23), (blockIndex 139), mark23, mark139, template142, [
       (EN.Certificate.SharedKeys.v22504, maskMove223), (EN.Certificate.SharedKeys.v30329,
       maskMove744)]⟩,
     ⟨(blockIndex 23), (blockIndex 141), mark23, mark141, template143, [
       (EN.Certificate.SharedKeys.v22612, maskMove228), (EN.Certificate.SharedKeys.v30366,
       maskMove748)]⟩,
     ⟨(blockIndex 23), (blockIndex 142), mark23, mark142, template143, [
       (EN.Certificate.SharedKeys.v22613, maskMove228), (EN.Certificate.SharedKeys.v30368,
       maskMove748)]⟩,
     ⟨(blockIndex 23), (blockIndex 144), mark23, mark144, template143, [
       (EN.Certificate.SharedKeys.v22615, maskMove228), (EN.Certificate.SharedKeys.v30369,
       maskMove748)]⟩,
     ⟨(blockIndex 23), (blockIndex 145), mark23, mark145, template143, [
       (EN.Certificate.SharedKeys.v22614, maskMove228), (EN.Certificate.SharedKeys.v30367,
       maskMove748)]⟩,
     ⟨(blockIndex 23), (blockIndex 146), mark23, mark146, template143, [
       (EN.Certificate.SharedKeys.v22616, maskMove228), (EN.Certificate.SharedKeys.v30370,
       maskMove748)]⟩,
     ⟨(blockIndex 23), (blockIndex 148), mark23, mark148, template143, [
       (EN.Certificate.SharedKeys.v22618, maskMove228), (EN.Certificate.SharedKeys.v30374,
       maskMove748)]⟩,
     ⟨(blockIndex 23), (blockIndex 149), mark23, mark149, template143, [
       (EN.Certificate.SharedKeys.v22619, maskMove228), (EN.Certificate.SharedKeys.v30372,
       maskMove748)]⟩,
     ⟨(blockIndex 23), (blockIndex 151), mark23, mark151, template144, [
       (EN.Certificate.SharedKeys.v22612, maskMove243), (EN.Certificate.SharedKeys.v30776,
       maskMove758)]⟩,
     ⟨(blockIndex 23), (blockIndex 152), mark23, mark152, template144, [
       (EN.Certificate.SharedKeys.v22616, maskMove243), (EN.Certificate.SharedKeys.v30777,
       maskMove758)]⟩,
     ⟨(blockIndex 23), (blockIndex 154), mark23, mark154, template144, [
       (EN.Certificate.SharedKeys.v22617, maskMove243), (EN.Certificate.SharedKeys.v30778,
       maskMove758)]⟩,
     ⟨(blockIndex 23), (blockIndex 155), mark23, mark155, template144, [
       (EN.Certificate.SharedKeys.v22613, maskMove243), (EN.Certificate.SharedKeys.v30780,
       maskMove758)]⟩,
     ⟨(blockIndex 23), (blockIndex 157), mark23, mark157, template144, [
       (EN.Certificate.SharedKeys.v22614, maskMove243), (EN.Certificate.SharedKeys.v30779,
       maskMove758)]⟩,
     ⟨(blockIndex 23), (blockIndex 158), mark23, mark158, template144, [
       (EN.Certificate.SharedKeys.v22618, maskMove243), (EN.Certificate.SharedKeys.v30784,
       maskMove758)]⟩,
     ⟨(blockIndex 23), (blockIndex 159), mark23, mark159, template144, [
       (EN.Certificate.SharedKeys.v22619, maskMove243), (EN.Certificate.SharedKeys.v30782,
       maskMove758)]⟩,
     ⟨(blockIndex 23), (blockIndex 161), mark23, mark161, template145, [
       (EN.Certificate.SharedKeys.v23182, maskMove247), (EN.Certificate.SharedKeys.v30827,
       maskMove762)]⟩,
     ⟨(blockIndex 23), (blockIndex 162), mark23, mark162, template145, [
       (EN.Certificate.SharedKeys.v23183, maskMove247), (EN.Certificate.SharedKeys.v30829,
       maskMove762)]⟩,
     ⟨(blockIndex 23), (blockIndex 164), mark23, mark164, template145, [
       (EN.Certificate.SharedKeys.v23184, maskMove247), (EN.Certificate.SharedKeys.v30830,
       maskMove762)]⟩] (by checked_rfl)

end Representatives1856

namespace Representatives1888


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 165), mark23, mark165, template145, [
      (EN.Certificate.SharedKeys.v23183, maskMove250), (EN.Certificate.SharedKeys.v30828,
      maskMove762)]⟩,
     ⟨(blockIndex 23), (blockIndex 166), mark23, mark166, template145, [
       (EN.Certificate.SharedKeys.v23183, maskMove251), (EN.Certificate.SharedKeys.v30832,
       maskMove762)]⟩,
     ⟨(blockIndex 23), (blockIndex 168), mark23, mark168, template145, [
       (EN.Certificate.SharedKeys.v23183, maskMove253), (EN.Certificate.SharedKeys.v30831,
       maskMove762)]⟩,
     ⟨(blockIndex 23), (blockIndex 169), mark23, mark169, template145, [
       (EN.Certificate.SharedKeys.v23185, maskMove247), (EN.Certificate.SharedKeys.v30836,
       maskMove762)]⟩,
     ⟨(blockIndex 23), (blockIndex 170), mark23, mark170, template145, [
       (EN.Certificate.SharedKeys.v23185, maskMove248), (EN.Certificate.SharedKeys.v30834,
       maskMove762)]⟩,
     ⟨(blockIndex 23), (blockIndex 172), mark23, mark172, template146, [
       (EN.Certificate.SharedKeys.v05885, maskMove17)]⟩,
     ⟨(blockIndex 23), (blockIndex 173), mark23, mark173, template147, [
       (EN.Certificate.SharedKeys.v21958, maskMove289), (EN.Certificate.SharedKeys.v31635,
       maskMove823)]⟩,
     ⟨(blockIndex 23), (blockIndex 174), mark23, mark174, template146, [
       (EN.Certificate.SharedKeys.v05889, maskMove17)]⟩,
     ⟨(blockIndex 23), (blockIndex 175), mark23, mark175, template147, [
       (EN.Certificate.SharedKeys.v21963, maskMove289), (EN.Certificate.SharedKeys.v31636,
       maskMove823)]⟩,
     ⟨(blockIndex 23), (blockIndex 178), mark23, mark178, template146, [
       (EN.Certificate.SharedKeys.v05896, maskMove17)]⟩,
     ⟨(blockIndex 23), (blockIndex 179), mark23, mark179, template147, [
       (EN.Certificate.SharedKeys.v21961, maskMove289), (EN.Certificate.SharedKeys.v31637,
       maskMove823)]⟩,
     ⟨(blockIndex 23), (blockIndex 180), mark23, mark180, template146, [
       (EN.Certificate.SharedKeys.v05890, maskMove19)]⟩,
     ⟨(blockIndex 23), (blockIndex 181), mark23, mark181, template147, [
       (EN.Certificate.SharedKeys.v21959, maskMove289), (EN.Certificate.SharedKeys.v31636,
       maskMove825)]⟩,
     ⟨(blockIndex 23), (blockIndex 184), mark23, mark184, template146, [
       (EN.Certificate.SharedKeys.v05902, maskMove17)]⟩,
     ⟨(blockIndex 23), (blockIndex 185), mark23, mark185, template147, [
       (EN.Certificate.SharedKeys.v21964, maskMove289), (EN.Certificate.SharedKeys.v31638,
       maskMove823)]⟩,
     ⟨(blockIndex 23), (blockIndex 186), mark23, mark186, template147, [
       (EN.Certificate.SharedKeys.v21962, maskMove289), (EN.Certificate.SharedKeys.v31629,
       maskMove825)]⟩,
     ⟨(blockIndex 23), (blockIndex 187), mark23, mark187, template148, [
       (EN.Certificate.SharedKeys.v24293, maskMove293), (EN.Certificate.SharedKeys.v31674,
       maskMove828)]⟩,
     ⟨(blockIndex 23), (blockIndex 188), mark23, mark188, template148, [
       (EN.Certificate.SharedKeys.v24297, maskMove293), (EN.Certificate.SharedKeys.v31675,
       maskMove828)]⟩,
     ⟨(blockIndex 23), (blockIndex 190), mark23, mark190, template148, [
       (EN.Certificate.SharedKeys.v24296, maskMove293), (EN.Certificate.SharedKeys.v31676,
       maskMove828)]⟩,
     ⟨(blockIndex 23), (blockIndex 191), mark23, mark191, template148, [
       (EN.Certificate.SharedKeys.v24296, maskMove294), (EN.Certificate.SharedKeys.v31653,
       maskMove828)]⟩,
     ⟨(blockIndex 23), (blockIndex 192), mark23, mark192, template148, [
       (EN.Certificate.SharedKeys.v24294, maskMove293), (EN.Certificate.SharedKeys.v31677,
       maskMove828)]⟩,
     ⟨(blockIndex 23), (blockIndex 194), mark23, mark194, template148, [
       (EN.Certificate.SharedKeys.v24299, maskMove293), (EN.Certificate.SharedKeys.v31679,
       maskMove828)]⟩,
     ⟨(blockIndex 23), (blockIndex 195), mark23, mark195, template148, [
       (EN.Certificate.SharedKeys.v24298, maskMove293), (EN.Certificate.SharedKeys.v31668,
       maskMove828)]⟩,
     ⟨(blockIndex 23), (blockIndex 196), mark23, mark196, template149, [
       (EN.Certificate.SharedKeys.v22396, maskMove303), (EN.Certificate.SharedKeys.v31674,
       maskMove838)]⟩,
     ⟨(blockIndex 23), (blockIndex 197), mark23, mark197, template149, [
       (EN.Certificate.SharedKeys.v22402, maskMove303), (EN.Certificate.SharedKeys.v31677,
       maskMove838)]⟩,
     ⟨(blockIndex 23), (blockIndex 199), mark23, mark199, template149, [
       (EN.Certificate.SharedKeys.v22400, maskMove303), (EN.Certificate.SharedKeys.v31678,
       maskMove838)]⟩,
     ⟨(blockIndex 23), (blockIndex 200), mark23, mark200, template149, [
       (EN.Certificate.SharedKeys.v22397, maskMove303), (EN.Certificate.SharedKeys.v31675,
       maskMove838)]⟩,
     ⟨(blockIndex 23), (blockIndex 202), mark23, mark202, template149, [
       (EN.Certificate.SharedKeys.v22398, maskMove303), (EN.Certificate.SharedKeys.v31653,
       maskMove838)]⟩,
     ⟨(blockIndex 23), (blockIndex 203), mark23, mark203, template149, [
       (EN.Certificate.SharedKeys.v22403, maskMove303), (EN.Certificate.SharedKeys.v31679,
       maskMove838)]⟩,
     ⟨(blockIndex 23), (blockIndex 204), mark23, mark204, template149, [
       (EN.Certificate.SharedKeys.v22401, maskMove303), (EN.Certificate.SharedKeys.v31661,
       maskMove838)]⟩,
     ⟨(blockIndex 23), (blockIndex 205), mark23, mark205, template150, [
       (EN.Certificate.SharedKeys.v24364, maskMove308), (EN.Certificate.SharedKeys.v31716,
       maskMove842)]⟩,
     ⟨(blockIndex 23), (blockIndex 206), mark23, mark206, template150, [
       (EN.Certificate.SharedKeys.v24369, maskMove308), (EN.Certificate.SharedKeys.v31717,
       maskMove842)]⟩] (by checked_rfl)

end Representatives1888

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives1920


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 208), mark23, mark208, template150, [
      (EN.Certificate.SharedKeys.v24370, maskMove308), (EN.Certificate.SharedKeys.v31718,
      maskMove842)]⟩,
     ⟨(blockIndex 23), (blockIndex 209), mark23, mark209, template150, [
       (EN.Certificate.SharedKeys.v24368, maskMove308), (EN.Certificate.SharedKeys.v31702,
       maskMove842)]⟩,
     ⟨(blockIndex 23), (blockIndex 210), mark23, mark210, template150, [
       (EN.Certificate.SharedKeys.v24366, maskMove308), (EN.Certificate.SharedKeys.v31717,
       maskMove844)]⟩,
     ⟨(blockIndex 23), (blockIndex 212), mark23, mark212, template150, [
       (EN.Certificate.SharedKeys.v24365, maskMove308), (EN.Certificate.SharedKeys.v31702,
       maskMove844)]⟩,
     ⟨(blockIndex 23), (blockIndex 213), mark23, mark213, template150, [
       (EN.Certificate.SharedKeys.v24372, maskMove308), (EN.Certificate.SharedKeys.v31719,
       maskMove842)]⟩,
     ⟨(blockIndex 23), (blockIndex 214), mark23, mark214, template150, [
       (EN.Certificate.SharedKeys.v24371, maskMove308), (EN.Certificate.SharedKeys.v31710,
       maskMove844)]⟩,
     ⟨(blockIndex 23), (blockIndex 215), mark23, mark215, template151, [
       (EN.Certificate.SharedKeys.v26027, maskMove337), (EN.Certificate.SharedKeys.v31748,
       maskMove861)]⟩,
     ⟨(blockIndex 23), (blockIndex 216), mark23, mark216, template151, [
       (EN.Certificate.SharedKeys.v26031, maskMove337), (EN.Certificate.SharedKeys.v31749,
       maskMove861)]⟩,
     ⟨(blockIndex 23), (blockIndex 217), mark23, mark217, template151, [
       (EN.Certificate.SharedKeys.v26033, maskMove337), (EN.Certificate.SharedKeys.v31750,
       maskMove861)]⟩,
     ⟨(blockIndex 23), (blockIndex 218), mark23, mark218, template151, [
       (EN.Certificate.SharedKeys.v26032, maskMove337), (EN.Certificate.SharedKeys.v31751,
       maskMove861)]⟩,
     ⟨(blockIndex 23), (blockIndex 219), mark23, mark219, template151, [
       (EN.Certificate.SharedKeys.v26028, maskMove337), (EN.Certificate.SharedKeys.v31749,
       maskMove862)]⟩,
     ⟨(blockIndex 23), (blockIndex 220), mark23, mark220, template151, [
       (EN.Certificate.SharedKeys.v26029, maskMove337), (EN.Certificate.SharedKeys.v31750,
       maskMove862)]⟩,
     ⟨(blockIndex 23), (blockIndex 221), mark23, mark221, template151, [
       (EN.Certificate.SharedKeys.v26035, maskMove337), (EN.Certificate.SharedKeys.v31752,
       maskMove861)]⟩,
     ⟨(blockIndex 23), (blockIndex 222), mark23, mark222, template151, [
       (EN.Certificate.SharedKeys.v26034, maskMove337), (EN.Certificate.SharedKeys.v31733,
       maskMove861)]⟩,
     ⟨(blockIndex 23), (blockIndex 223), mark23, mark223, template151, [
       (EN.Certificate.SharedKeys.v26036, maskMove337), (EN.Certificate.SharedKeys.v31740,
       maskMove862)]⟩,
     ⟨(blockIndex 23), (blockIndex 224), mark23, mark224, template152, [
       (EN.Certificate.SharedKeys.v26773, maskMove340), (EN.Certificate.SharedKeys.v31811,
       maskMove864)]⟩,
     ⟨(blockIndex 23), (blockIndex 225), mark23, mark225, template152, [
       (EN.Certificate.SharedKeys.v26778, maskMove340), (EN.Certificate.SharedKeys.v31812,
       maskMove864)]⟩,
     ⟨(blockIndex 23), (blockIndex 226), mark23, mark226, template152, [
       (EN.Certificate.SharedKeys.v26779, maskMove340), (EN.Certificate.SharedKeys.v31813,
       maskMove864)]⟩,
     ⟨(blockIndex 23), (blockIndex 227), mark23, mark227, template152, [
       (EN.Certificate.SharedKeys.v26780, maskMove340), (EN.Certificate.SharedKeys.v31814,
       maskMove864)]⟩,
     ⟨(blockIndex 23), (blockIndex 228), mark23, mark228, template152, [
       (EN.Certificate.SharedKeys.v26777, maskMove340), (EN.Certificate.SharedKeys.v31773,
       maskMove864)]⟩,
     ⟨(blockIndex 23), (blockIndex 229), mark23, mark229, template152, [
       (EN.Certificate.SharedKeys.v26774, maskMove340), (EN.Certificate.SharedKeys.v31815,
       maskMove864)]⟩,
     ⟨(blockIndex 23), (blockIndex 230), mark23, mark230, template152, [
       (EN.Certificate.SharedKeys.v26775, maskMove340), (EN.Certificate.SharedKeys.v31816,
       maskMove864)]⟩,
     ⟨(blockIndex 23), (blockIndex 231), mark23, mark231, template152, [
       (EN.Certificate.SharedKeys.v26783, maskMove340), (EN.Certificate.SharedKeys.v31818,
       maskMove864)]⟩,
     ⟨(blockIndex 23), (blockIndex 232), mark23, mark232, template152, [
       (EN.Certificate.SharedKeys.v26781, maskMove340), (EN.Certificate.SharedKeys.v31784,
       maskMove864)]⟩,
     ⟨(blockIndex 23), (blockIndex 233), mark23, mark233, template152, [
       (EN.Certificate.SharedKeys.v26782, maskMove340), (EN.Certificate.SharedKeys.v31803,
       maskMove864)]⟩,
     ⟨(blockIndex 23), (blockIndex 234), mark23, mark234, template153, [
       (EN.Certificate.SharedKeys.v26216, maskMove344), (EN.Certificate.SharedKeys.v31811,
       maskMove870)]⟩,
     ⟨(blockIndex 23), (blockIndex 235), mark23, mark235, template153, [
       (EN.Certificate.SharedKeys.v26221, maskMove344), (EN.Certificate.SharedKeys.v31815,
       maskMove870)]⟩,
     ⟨(blockIndex 23), (blockIndex 236), mark23, mark236, template153, [
       (EN.Certificate.SharedKeys.v26223, maskMove344), (EN.Certificate.SharedKeys.v31816,
       maskMove870)]⟩,
     ⟨(blockIndex 23), (blockIndex 237), mark23, mark237, template153, [
       (EN.Certificate.SharedKeys.v26222, maskMove344), (EN.Certificate.SharedKeys.v31817,
       maskMove870)]⟩,
     ⟨(blockIndex 23), (blockIndex 238), mark23, mark238, template153, [
       (EN.Certificate.SharedKeys.v26217, maskMove344), (EN.Certificate.SharedKeys.v31812,
       maskMove870)]⟩,
     ⟨(blockIndex 23), (blockIndex 239), mark23, mark239, template153, [
       (EN.Certificate.SharedKeys.v26219, maskMove344), (EN.Certificate.SharedKeys.v31813,
       maskMove870)]⟩,
     ⟨(blockIndex 23), (blockIndex 240), mark23, mark240, template153, [
       (EN.Certificate.SharedKeys.v26218, maskMove344), (EN.Certificate.SharedKeys.v31773,
       maskMove870)]⟩] (by checked_rfl)

end Representatives1920

namespace Representatives1952


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 241), mark23, mark241, template153, [
      (EN.Certificate.SharedKeys.v26225, maskMove344), (EN.Certificate.SharedKeys.v31818,
      maskMove870)]⟩,
     ⟨(blockIndex 23), (blockIndex 242), mark23, mark242, template153, [
       (EN.Certificate.SharedKeys.v26224, maskMove344), (EN.Certificate.SharedKeys.v31784,
       maskMove870)]⟩,
     ⟨(blockIndex 23), (blockIndex 243), mark23, mark243, template153, [
       (EN.Certificate.SharedKeys.v26226, maskMove344), (EN.Certificate.SharedKeys.v31794,
       maskMove870)]⟩,
     ⟨(blockIndex 23), (blockIndex 244), mark23, mark244, template154, [
       (EN.Certificate.SharedKeys.v26905, maskMove346), (EN.Certificate.SharedKeys.v31877,
       maskMove872)]⟩,
     ⟨(blockIndex 23), (blockIndex 245), mark23, mark245, template154, [
       (EN.Certificate.SharedKeys.v26911, maskMove346), (EN.Certificate.SharedKeys.v31878,
       maskMove872)]⟩,
     ⟨(blockIndex 23), (blockIndex 246), mark23, mark246, template154, [
       (EN.Certificate.SharedKeys.v26912, maskMove346), (EN.Certificate.SharedKeys.v31879,
       maskMove872)]⟩,
     ⟨(blockIndex 23), (blockIndex 247), mark23, mark247, template154, [
       (EN.Certificate.SharedKeys.v26913, maskMove346), (EN.Certificate.SharedKeys.v31880,
       maskMove872)]⟩,
     ⟨(blockIndex 23), (blockIndex 248), mark23, mark248, template154, [
       (EN.Certificate.SharedKeys.v26910, maskMove346), (EN.Certificate.SharedKeys.v31852,
       maskMove872)]⟩,
     ⟨(blockIndex 23), (blockIndex 249), mark23, mark249, template154, [
       (EN.Certificate.SharedKeys.v26907, maskMove346), (EN.Certificate.SharedKeys.v31878,
       maskMove873)]⟩,
     ⟨(blockIndex 23), (blockIndex 250), mark23, mark250, template154, [
       (EN.Certificate.SharedKeys.v26908, maskMove346), (EN.Certificate.SharedKeys.v31879,
       maskMove873)]⟩,
     ⟨(blockIndex 23), (blockIndex 251), mark23, mark251, template154, [
       (EN.Certificate.SharedKeys.v26906, maskMove346), (EN.Certificate.SharedKeys.v31852,
       maskMove873)]⟩,
     ⟨(blockIndex 23), (blockIndex 252), mark23, mark252, template154, [
       (EN.Certificate.SharedKeys.v26916, maskMove346), (EN.Certificate.SharedKeys.v31881,
       maskMove872)]⟩,
     ⟨(blockIndex 23), (blockIndex 253), mark23, mark253, template154, [
       (EN.Certificate.SharedKeys.v26914, maskMove346), (EN.Certificate.SharedKeys.v31862,
       maskMove872)]⟩,
     ⟨(blockIndex 23), (blockIndex 254), mark23, mark254, template154, [
       (EN.Certificate.SharedKeys.v26915, maskMove346), (EN.Certificate.SharedKeys.v31869,
       maskMove873)]⟩,
     ⟨(blockIndex 23), (blockIndex 295), mark23, mark295, template155, [
       (EN.Certificate.SharedKeys.v30324, maskMove459), (EN.Certificate.SharedKeys.v31914,
       maskMove977)]⟩,
     ⟨(blockIndex 23), (blockIndex 296), mark23, mark296, template155, [
       (EN.Certificate.SharedKeys.v30327, maskMove459), (EN.Certificate.SharedKeys.v31915,
       maskMove977)]⟩,
     ⟨(blockIndex 23), (blockIndex 298), mark23, mark298, template155, [
       (EN.Certificate.SharedKeys.v30328, maskMove459), (EN.Certificate.SharedKeys.v31916,
       maskMove977)]⟩,
     ⟨(blockIndex 23), (blockIndex 299), mark23, mark299, template155, [
       (EN.Certificate.SharedKeys.v30325, maskMove459), (EN.Certificate.SharedKeys.v31915,
       maskMove979)]⟩,
     ⟨(blockIndex 23), (blockIndex 301), mark23, mark301, template155, [
       (EN.Certificate.SharedKeys.v30331, maskMove459), (EN.Certificate.SharedKeys.v31917,
       maskMove977)]⟩,
     ⟨(blockIndex 23), (blockIndex 302), mark23, mark302, template155, [
       (EN.Certificate.SharedKeys.v30329, maskMove459), (EN.Certificate.SharedKeys.v31901,
       maskMove977)]⟩,
     ⟨(blockIndex 23), (blockIndex 304), mark23, mark304, template155, [
       (EN.Certificate.SharedKeys.v30330, maskMove459), (EN.Certificate.SharedKeys.v31908,
       maskMove979)]⟩,
     ⟨(blockIndex 23), (blockIndex 305), mark23, mark305, template156, [
       (EN.Certificate.SharedKeys.v30776, maskMove463), (EN.Certificate.SharedKeys.v31966,
       maskMove983)]⟩,
     ⟨(blockIndex 23), (blockIndex 306), mark23, mark306, template156, [
       (EN.Certificate.SharedKeys.v30780, maskMove463), (EN.Certificate.SharedKeys.v31967,
       maskMove983)]⟩,
     ⟨(blockIndex 23), (blockIndex 308), mark23, mark308, template156, [
       (EN.Certificate.SharedKeys.v30781, maskMove463), (EN.Certificate.SharedKeys.v31968,
       maskMove983)]⟩,
     ⟨(blockIndex 23), (blockIndex 309), mark23, mark309, template156, [
       (EN.Certificate.SharedKeys.v30779, maskMove463), (EN.Certificate.SharedKeys.v31933,
       maskMove983)]⟩,
     ⟨(blockIndex 23), (blockIndex 310), mark23, mark310, template156, [
       (EN.Certificate.SharedKeys.v30777, maskMove463), (EN.Certificate.SharedKeys.v31969,
       maskMove983)]⟩,
     ⟨(blockIndex 23), (blockIndex 312), mark23, mark312, template156, [
       (EN.Certificate.SharedKeys.v30784, maskMove463), (EN.Certificate.SharedKeys.v31971,
       maskMove983)]⟩,
     ⟨(blockIndex 23), (blockIndex 313), mark23, mark313, template156, [
       (EN.Certificate.SharedKeys.v30782, maskMove463), (EN.Certificate.SharedKeys.v31943,
       maskMove983)]⟩,
     ⟨(blockIndex 23), (blockIndex 315), mark23, mark315, template156, [
       (EN.Certificate.SharedKeys.v30783, maskMove463), (EN.Certificate.SharedKeys.v31960,
       maskMove983)]⟩,
     ⟨(blockIndex 23), (blockIndex 316), mark23, mark316, template157, [
       (EN.Certificate.SharedKeys.v30366, maskMove472), (EN.Certificate.SharedKeys.v31966,
       maskMove999)]⟩,
     ⟨(blockIndex 23), (blockIndex 317), mark23, mark317, template157, [
       (EN.Certificate.SharedKeys.v30370, maskMove472), (EN.Certificate.SharedKeys.v31969,
       maskMove999)]⟩,
     ⟨(blockIndex 23), (blockIndex 319), mark23, mark319, template157, [
       (EN.Certificate.SharedKeys.v30371, maskMove472), (EN.Certificate.SharedKeys.v31970,
       maskMove999)]⟩] (by checked_rfl)

end Representatives1952

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives1984


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 320), mark23, mark320, template157, [
      (EN.Certificate.SharedKeys.v30368, maskMove472), (EN.Certificate.SharedKeys.v31967,
      maskMove999)]⟩,
     ⟨(blockIndex 23), (blockIndex 322), mark23, mark322, template157, [
       (EN.Certificate.SharedKeys.v30367, maskMove472), (EN.Certificate.SharedKeys.v31933,
       maskMove999)]⟩,
     ⟨(blockIndex 23), (blockIndex 323), mark23, mark323, template157, [
       (EN.Certificate.SharedKeys.v30374, maskMove472), (EN.Certificate.SharedKeys.v31971,
       maskMove999)]⟩,
     ⟨(blockIndex 23), (blockIndex 324), mark23, mark324, template157, [
       (EN.Certificate.SharedKeys.v30372, maskMove472), (EN.Certificate.SharedKeys.v31943,
       maskMove999)]⟩,
     ⟨(blockIndex 23), (blockIndex 326), mark23, mark326, template157, [
       (EN.Certificate.SharedKeys.v30373, maskMove472), (EN.Certificate.SharedKeys.v31953,
       maskMove999)]⟩,
     ⟨(blockIndex 23), (blockIndex 327), mark23, mark327, template158, [
       (EN.Certificate.SharedKeys.v30827, maskMove477), (EN.Certificate.SharedKeys.v32017,
       maskMove1005)]⟩,
     ⟨(blockIndex 23), (blockIndex 328), mark23, mark328, template158, [
       (EN.Certificate.SharedKeys.v30832, maskMove477), (EN.Certificate.SharedKeys.v32018,
       maskMove1005)]⟩,
     ⟨(blockIndex 23), (blockIndex 330), mark23, mark330, template158, [
       (EN.Certificate.SharedKeys.v30833, maskMove477), (EN.Certificate.SharedKeys.v32019,
       maskMove1005)]⟩,
     ⟨(blockIndex 23), (blockIndex 331), mark23, mark331, template158, [
       (EN.Certificate.SharedKeys.v30831, maskMove477), (EN.Certificate.SharedKeys.v31995,
       maskMove1005)]⟩,
     ⟨(blockIndex 23), (blockIndex 332), mark23, mark332, template158, [
       (EN.Certificate.SharedKeys.v30829, maskMove477), (EN.Certificate.SharedKeys.v32018,
       maskMove1007)]⟩,
     ⟨(blockIndex 23), (blockIndex 334), mark23, mark334, template158, [
       (EN.Certificate.SharedKeys.v30828, maskMove477), (EN.Certificate.SharedKeys.v31995,
       maskMove1007)]⟩,
     ⟨(blockIndex 23), (blockIndex 335), mark23, mark335, template158, [
       (EN.Certificate.SharedKeys.v30836, maskMove477), (EN.Certificate.SharedKeys.v32020,
       maskMove1005)]⟩,
     ⟨(blockIndex 23), (blockIndex 336), mark23, mark336, template158, [
       (EN.Certificate.SharedKeys.v30834, maskMove477), (EN.Certificate.SharedKeys.v32004,
       maskMove1005)]⟩,
     ⟨(blockIndex 23), (blockIndex 338), mark23, mark338, template158, [
       (EN.Certificate.SharedKeys.v30835, maskMove477), (EN.Certificate.SharedKeys.v32011,
       maskMove1007)]⟩,
     ⟨(blockIndex 24), (blockIndex 24), mark24, mark24, template109, [
       (EN.Certificate.SharedKeys.v02281, maskMove4)]⟩,
     ⟨(blockIndex 24), (blockIndex 25), mark24, mark25, template110, [
       (EN.Certificate.SharedKeys.v05910, maskMove17)]⟩,
     ⟨(blockIndex 24), (blockIndex 26), mark24, mark26, template109, [
       (EN.Certificate.SharedKeys.v02297, maskMove5)]⟩,
     ⟨(blockIndex 24), (blockIndex 27), mark24, mark27, template110, [
       (EN.Certificate.SharedKeys.v05916, maskMove17)]⟩,
     ⟨(blockIndex 24), (blockIndex 28), mark24, mark28, template109, [
       (EN.Certificate.SharedKeys.v02313, maskMove4)]⟩,
     ⟨(blockIndex 24), (blockIndex 29), mark24, mark29, template110, [
       (EN.Certificate.SharedKeys.v05923, maskMove17)]⟩,
     ⟨(blockIndex 24), (blockIndex 30), mark24, mark30, template109, [
       (EN.Certificate.SharedKeys.v02333, maskMove2)]⟩,
     ⟨(blockIndex 24), (blockIndex 31), mark24, mark31, template110, [
       (EN.Certificate.SharedKeys.v05929, maskMove17)]⟩,
     ⟨(blockIndex 24), (blockIndex 32), mark24, mark32, template109, [
       (EN.Certificate.SharedKeys.v02350, maskMove4)]⟩,
     ⟨(blockIndex 24), (blockIndex 33), mark24, mark33, template110, [
       (EN.Certificate.SharedKeys.v05933, maskMove17)]⟩,
     ⟨(blockIndex 24), (blockIndex 34), mark24, mark34, template110, [
       (EN.Certificate.SharedKeys.v05939, maskMove17)]⟩,
     ⟨(blockIndex 24), (blockIndex 35), mark24, mark35, template109, [
       (EN.Certificate.SharedKeys.v02329, maskMove4)]⟩,
     ⟨(blockIndex 24), (blockIndex 36), mark24, mark36, template110, [
       (EN.Certificate.SharedKeys.v05946, maskMove17)]⟩,
     ⟨(blockIndex 24), (blockIndex 37), mark24, mark37, template111, [
       (EN.Certificate.SharedKeys.v06822, maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 38), mark24, mark38, template111, [
       (EN.Certificate.SharedKeys.v06860, maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 39), mark24, mark39, template111, [
       (EN.Certificate.SharedKeys.v06866, maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 40), mark24, mark40, template111, [
       (EN.Certificate.SharedKeys.v06880, maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 41), mark24, mark41, template111, [
       (EN.Certificate.SharedKeys.v06873, maskMove21)]⟩] (by checked_rfl)

end Representatives1984

namespace Representatives2016


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 42), mark24, mark42, template111, [
      (EN.Certificate.SharedKeys.v06887, maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 43), mark24, mark43, template111, [
       (EN.Certificate.SharedKeys.v06894, maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 44), mark24, mark44, template111, [
       (EN.Certificate.SharedKeys.v06901, maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 45), mark24, mark45, template111, [
       (EN.Certificate.SharedKeys.v06908, maskMove21)]⟩,
     ⟨(blockIndex 24), (blockIndex 46), mark24, mark46, template112, [
       (EN.Certificate.SharedKeys.v02302, maskMove0)]⟩,
     ⟨(blockIndex 24), (blockIndex 47), mark24, mark47, template113, [
       (EN.Certificate.SharedKeys.v05892, maskMove23)]⟩,
     ⟨(blockIndex 24), (blockIndex 50), mark24, mark50, template112, [
       (EN.Certificate.SharedKeys.v02300, maskMove5)]⟩,
     ⟨(blockIndex 24), (blockIndex 51), mark24, mark51, template113, [
       (EN.Certificate.SharedKeys.v05891, maskMove24)]⟩,
     ⟨(blockIndex 24), (blockIndex 52), mark24, mark52, template112, [
       (EN.Certificate.SharedKeys.v02317, maskMove4)]⟩,
     ⟨(blockIndex 24), (blockIndex 53), mark24, mark53, template113, [
       (EN.Certificate.SharedKeys.v05898, maskMove24)]⟩,
     ⟨(blockIndex 24), (blockIndex 54), mark24, mark54, template112, [
       (EN.Certificate.SharedKeys.v02337, maskMove2)]⟩,
     ⟨(blockIndex 24), (blockIndex 55), mark24, mark55, template113, [
       (EN.Certificate.SharedKeys.v05892, maskMove25)]⟩,
     ⟨(blockIndex 24), (blockIndex 56), mark24, mark56, template112, [
       (EN.Certificate.SharedKeys.v02354, maskMove4)]⟩,
     ⟨(blockIndex 24), (blockIndex 57), mark24, mark57, template113, [
       (EN.Certificate.SharedKeys.v05903, maskMove24)]⟩,
     ⟨(blockIndex 24), (blockIndex 58), mark24, mark58, template112, [
       (EN.Certificate.SharedKeys.v02336, maskMove4)]⟩,
     ⟨(blockIndex 24), (blockIndex 59), mark24, mark59, template113, [
       (EN.Certificate.SharedKeys.v05891, maskMove26)]⟩,
     ⟨(blockIndex 24), (blockIndex 60), mark24, mark60, template113, [
       (EN.Certificate.SharedKeys.v05898, maskMove26)]⟩,
     ⟨(blockIndex 24), (blockIndex 61), mark24, mark61, template114, [
       (EN.Certificate.SharedKeys.v06821, maskMove27)]⟩,
     ⟨(blockIndex 24), (blockIndex 62), mark24, mark62, template114, [
       (EN.Certificate.SharedKeys.v06814, maskMove28)]⟩,
     ⟨(blockIndex 24), (blockIndex 63), mark24, mark63, template114, [
       (EN.Certificate.SharedKeys.v06820, maskMove28)]⟩,
     ⟨(blockIndex 24), (blockIndex 64), mark24, mark64, template114, [
       (EN.Certificate.SharedKeys.v06833, maskMove28)]⟩,
     ⟨(blockIndex 24), (blockIndex 65), mark24, mark65, template114, [
       (EN.Certificate.SharedKeys.v06827, maskMove28)]⟩,
     ⟨(blockIndex 24), (blockIndex 66), mark24, mark66, template114, [
       (EN.Certificate.SharedKeys.v06840, maskMove27)]⟩,
     ⟨(blockIndex 24), (blockIndex 67), mark24, mark67, template114, [
       (EN.Certificate.SharedKeys.v06852, maskMove28)]⟩,
     ⟨(blockIndex 24), (blockIndex 68), mark24, mark68, template114, [
       (EN.Certificate.SharedKeys.v06839, maskMove28)]⟩,
     ⟨(blockIndex 24), (blockIndex 69), mark24, mark69, template114, [
       (EN.Certificate.SharedKeys.v06846, maskMove28)]⟩,
     ⟨(blockIndex 24), (blockIndex 70), mark24, mark70, template115, [
       (EN.Certificate.SharedKeys.v08919, maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 71), mark24, mark71, template115, [
       (EN.Certificate.SharedKeys.v08912, maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 72), mark24, mark72, template115, [
       (EN.Certificate.SharedKeys.v08925, maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 73), mark24, mark73, template115, [
       (EN.Certificate.SharedKeys.v08932, maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 74), mark24, mark74, template115, [
       (EN.Certificate.SharedKeys.v08939, maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 75), mark24, mark75, template115, [
       (EN.Certificate.SharedKeys.v08960, maskMove30)]⟩] (by checked_rfl)

end Representatives2016

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives2048


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 76), mark24, mark76, template115, [
      (EN.Certificate.SharedKeys.v08967, maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 77), mark24, mark77, template115, [
       (EN.Certificate.SharedKeys.v08946, maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 78), mark24, mark78, template115, [
       (EN.Certificate.SharedKeys.v08953, maskMove30)]⟩,
     ⟨(blockIndex 24), (blockIndex 79), mark24, mark79, template116, [
       (EN.Certificate.SharedKeys.v09367, maskMove33)]⟩,
     ⟨(blockIndex 24), (blockIndex 80), mark24, mark80, template116, [
       (EN.Certificate.SharedKeys.v09361, maskMove33)]⟩,
     ⟨(blockIndex 24), (blockIndex 81), mark24, mark81, template116, [
       (EN.Certificate.SharedKeys.v09373, maskMove33)]⟩,
     ⟨(blockIndex 24), (blockIndex 82), mark24, mark82, template116, [
       (EN.Certificate.SharedKeys.v09379, maskMove33)]⟩,
     ⟨(blockIndex 24), (blockIndex 83), mark24, mark83, template116, [
       (EN.Certificate.SharedKeys.v09373, maskMove34)]⟩,
     ⟨(blockIndex 24), (blockIndex 84), mark24, mark84, template116, [
       (EN.Certificate.SharedKeys.v09385, maskMove33)]⟩,
     ⟨(blockIndex 24), (blockIndex 85), mark24, mark85, template116, [
       (EN.Certificate.SharedKeys.v09399, maskMove33)]⟩,
     ⟨(blockIndex 24), (blockIndex 86), mark24, mark86, template116, [
       (EN.Certificate.SharedKeys.v09399, maskMove34)]⟩,
     ⟨(blockIndex 24), (blockIndex 87), mark24, mark87, template116, [
       (EN.Certificate.SharedKeys.v09392, maskMove33)]⟩,
     ⟨(blockIndex 24), (blockIndex 88), mark24, mark88, template116, [
       (EN.Certificate.SharedKeys.v09392, maskMove34)]⟩,
     ⟨(blockIndex 24), (blockIndex 90), mark24, mark90, template159, [
       (EN.Certificate.SharedKeys.v05915, maskMove36)]⟩,
     ⟨(blockIndex 24), (blockIndex 91), mark24, mark91, template160, [
       (EN.Certificate.SharedKeys.v02282, maskMove2)]⟩,
     ⟨(blockIndex 24), (blockIndex 92), mark24, mark92, template159, [
       (EN.Certificate.SharedKeys.v05908, maskMove36)]⟩,
     ⟨(blockIndex 24), (blockIndex 95), mark24, mark95, template160, [
       (EN.Certificate.SharedKeys.v02314, maskMove2)]⟩,
     ⟨(blockIndex 24), (blockIndex 96), mark24, mark96, template159, [
       (EN.Certificate.SharedKeys.v05921, maskMove36)]⟩,
     ⟨(blockIndex 24), (blockIndex 97), mark24, mark97, template160, [
       (EN.Certificate.SharedKeys.v02332, maskMove2)]⟩,
     ⟨(blockIndex 24), (blockIndex 98), mark24, mark98, template159, [
       (EN.Certificate.SharedKeys.v05944, maskMove36)]⟩,
     ⟨(blockIndex 24), (blockIndex 99), mark24, mark99, template160, [
       (EN.Certificate.SharedKeys.v02351, maskMove2)]⟩,
     ⟨(blockIndex 24), (blockIndex 100), mark24, mark100, template159, [
       (EN.Certificate.SharedKeys.v05932, maskMove36)]⟩,
     ⟨(blockIndex 24), (blockIndex 101), mark24, mark101, template160, [
       (EN.Certificate.SharedKeys.v02332, maskMove4)]⟩,
     ⟨(blockIndex 24), (blockIndex 102), mark24, mark102, template159, [
       (EN.Certificate.SharedKeys.v05927, maskMove36)]⟩,
     ⟨(blockIndex 24), (blockIndex 103), mark24, mark103, template159, [
       (EN.Certificate.SharedKeys.v05937, maskMove36)]⟩,
     ⟨(blockIndex 24), (blockIndex 104), mark24, mark104, template161, [
       (EN.Certificate.SharedKeys.v06865, maskMove40)]⟩,
     ⟨(blockIndex 24), (blockIndex 105), mark24, mark105, template161, [
       (EN.Certificate.SharedKeys.v06858, maskMove40)]⟩,
     ⟨(blockIndex 24), (blockIndex 106), mark24, mark106, template161, [
       (EN.Certificate.SharedKeys.v06820, maskMove40)]⟩,
     ⟨(blockIndex 24), (blockIndex 107), mark24, mark107, template161, [
       (EN.Certificate.SharedKeys.v06878, maskMove40)]⟩,
     ⟨(blockIndex 24), (blockIndex 108), mark24, mark108, template161, [
       (EN.Certificate.SharedKeys.v06871, maskMove40)]⟩,
     ⟨(blockIndex 24), (blockIndex 109), mark24, mark109, template161, [
       (EN.Certificate.SharedKeys.v06906, maskMove40)]⟩,
     ⟨(blockIndex 24), (blockIndex 110), mark24, mark110, template161, [
       (EN.Certificate.SharedKeys.v06892, maskMove40)]⟩] (by checked_rfl)

end Representatives2048

namespace Representatives2080


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 111), mark24, mark111, template161, [
      (EN.Certificate.SharedKeys.v06885, maskMove40)]⟩,
     ⟨(blockIndex 24), (blockIndex 112), mark24, mark112, template161, [
       (EN.Certificate.SharedKeys.v06899, maskMove40)]⟩,
     ⟨(blockIndex 24), (blockIndex 113), mark24, mark113, template162, [
       (EN.Certificate.SharedKeys.v08926, maskMove41)]⟩,
     ⟨(blockIndex 24), (blockIndex 114), mark24, mark114, template162, [
       (EN.Certificate.SharedKeys.v08974, maskMove42)]⟩,
     ⟨(blockIndex 24), (blockIndex 115), mark24, mark115, template162, [
       (EN.Certificate.SharedKeys.v08925, maskMove42)]⟩,
     ⟨(blockIndex 24), (blockIndex 116), mark24, mark116, template162, [
       (EN.Certificate.SharedKeys.v08980, maskMove42)]⟩,
     ⟨(blockIndex 24), (blockIndex 117), mark24, mark117, template162, [
       (EN.Certificate.SharedKeys.v08993, maskMove41)]⟩,
     ⟨(blockIndex 24), (blockIndex 118), mark24, mark118, template162, [
       (EN.Certificate.SharedKeys.v08986, maskMove42)]⟩,
     ⟨(blockIndex 24), (blockIndex 119), mark24, mark119, template162, [
       (EN.Certificate.SharedKeys.v09000, maskMove41)]⟩,
     ⟨(blockIndex 24), (blockIndex 120), mark24, mark120, template162, [
       (EN.Certificate.SharedKeys.v08992, maskMove42)]⟩,
     ⟨(blockIndex 24), (blockIndex 121), mark24, mark121, template162, [
       (EN.Certificate.SharedKeys.v08999, maskMove42)]⟩,
     ⟨(blockIndex 24), (blockIndex 122), mark24, mark122, template163, [
       (EN.Certificate.SharedKeys.v09374, maskMove43)]⟩,
     ⟨(blockIndex 24), (blockIndex 123), mark24, mark123, template163, [
       (EN.Certificate.SharedKeys.v09406, maskMove45)]⟩,
     ⟨(blockIndex 24), (blockIndex 124), mark24, mark124, template163, [
       (EN.Certificate.SharedKeys.v09373, maskMove45)]⟩,
     ⟨(blockIndex 24), (blockIndex 125), mark24, mark125, template163, [
       (EN.Certificate.SharedKeys.v09417, maskMove45)]⟩,
     ⟨(blockIndex 24), (blockIndex 126), mark24, mark126, template163, [
       (EN.Certificate.SharedKeys.v09411, maskMove45)]⟩,
     ⟨(blockIndex 24), (blockIndex 127), mark24, mark127, template163, [
       (EN.Certificate.SharedKeys.v09430, maskMove43)]⟩,
     ⟨(blockIndex 24), (blockIndex 128), mark24, mark128, template163, [
       (EN.Certificate.SharedKeys.v09423, maskMove45)]⟩,
     ⟨(blockIndex 24), (blockIndex 129), mark24, mark129, template163, [
       (EN.Certificate.SharedKeys.v09437, maskMove43)]⟩,
     ⟨(blockIndex 24), (blockIndex 130), mark24, mark130, template163, [
       (EN.Certificate.SharedKeys.v09429, maskMove45)]⟩,
     ⟨(blockIndex 24), (blockIndex 131), mark24, mark131, template163, [
       (EN.Certificate.SharedKeys.v09436, maskMove45)]⟩,
     ⟨(blockIndex 24), (blockIndex 132), mark24, mark132, template117, [
       (EN.Certificate.SharedKeys.v08924, maskMove47)]⟩,
     ⟨(blockIndex 24), (blockIndex 133), mark24, mark133, template117, [
       (EN.Certificate.SharedKeys.v08911, maskMove47)]⟩,
     ⟨(blockIndex 24), (blockIndex 134), mark24, mark134, template117, [
       (EN.Certificate.SharedKeys.v08918, maskMove47)]⟩,
     ⟨(blockIndex 24), (blockIndex 135), mark24, mark135, template117, [
       (EN.Certificate.SharedKeys.v08931, maskMove47)]⟩,
     ⟨(blockIndex 24), (blockIndex 136), mark24, mark136, template117, [
       (EN.Certificate.SharedKeys.v08945, maskMove47)]⟩,
     ⟨(blockIndex 24), (blockIndex 137), mark24, mark137, template117, [
       (EN.Certificate.SharedKeys.v08959, maskMove47)]⟩,
     ⟨(blockIndex 24), (blockIndex 138), mark24, mark138, template117, [
       (EN.Certificate.SharedKeys.v08938, maskMove47)]⟩,
     ⟨(blockIndex 24), (blockIndex 139), mark24, mark139, template117, [
       (EN.Certificate.SharedKeys.v08952, maskMove47)]⟩,
     ⟨(blockIndex 24), (blockIndex 140), mark24, mark140, template117, [
       (EN.Certificate.SharedKeys.v08966, maskMove47)]⟩,
     ⟨(blockIndex 24), (blockIndex 141), mark24, mark141, template118, [
       (EN.Certificate.SharedKeys.v09372, maskMove49)]⟩,
     ⟨(blockIndex 24), (blockIndex 142), mark24, mark142, template118, [
       (EN.Certificate.SharedKeys.v09360, maskMove51)]⟩] (by checked_rfl)

end Representatives2080

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives2112


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 143), mark24, mark143, template118, [
      (EN.Certificate.SharedKeys.v09366, maskMove51)]⟩,
     ⟨(blockIndex 24), (blockIndex 144), mark24, mark144, template118, [
       (EN.Certificate.SharedKeys.v09378, maskMove51)]⟩,
     ⟨(blockIndex 24), (blockIndex 145), mark24, mark145, template118, [
       (EN.Certificate.SharedKeys.v09371, maskMove51)]⟩,
     ⟨(blockIndex 24), (blockIndex 146), mark24, mark146, template118, [
       (EN.Certificate.SharedKeys.v09391, maskMove49)]⟩,
     ⟨(blockIndex 24), (blockIndex 147), mark24, mark147, template118, [
       (EN.Certificate.SharedKeys.v09398, maskMove49)]⟩,
     ⟨(blockIndex 24), (blockIndex 148), mark24, mark148, template118, [
       (EN.Certificate.SharedKeys.v09384, maskMove51)]⟩,
     ⟨(blockIndex 24), (blockIndex 149), mark24, mark149, template118, [
       (EN.Certificate.SharedKeys.v09390, maskMove51)]⟩,
     ⟨(blockIndex 24), (blockIndex 150), mark24, mark150, template118, [
       (EN.Certificate.SharedKeys.v09397, maskMove51)]⟩,
     ⟨(blockIndex 24), (blockIndex 151), mark24, mark151, template119, [
       (EN.Certificate.SharedKeys.v12147, maskMove54)]⟩,
     ⟨(blockIndex 24), (blockIndex 152), mark24, mark152, template119, [
       (EN.Certificate.SharedKeys.v12140, maskMove56)]⟩,
     ⟨(blockIndex 24), (blockIndex 153), mark24, mark153, template119, [
       (EN.Certificate.SharedKeys.v12146, maskMove57)]⟩,
     ⟨(blockIndex 24), (blockIndex 154), mark24, mark154, template119, [
       (EN.Certificate.SharedKeys.v12152, maskMove56)]⟩,
     ⟨(blockIndex 24), (blockIndex 155), mark24, mark155, template119, [
       (EN.Certificate.SharedKeys.v12159, maskMove54)]⟩,
     ⟨(blockIndex 24), (blockIndex 156), mark24, mark156, template119, [
       (EN.Certificate.SharedKeys.v12171, maskMove56)]⟩,
     ⟨(blockIndex 24), (blockIndex 157), mark24, mark157, template119, [
       (EN.Certificate.SharedKeys.v12178, maskMove54)]⟩,
     ⟨(blockIndex 24), (blockIndex 158), mark24, mark158, template119, [
       (EN.Certificate.SharedKeys.v12158, maskMove56)]⟩,
     ⟨(blockIndex 24), (blockIndex 159), mark24, mark159, template119, [
       (EN.Certificate.SharedKeys.v12165, maskMove56)]⟩,
     ⟨(blockIndex 24), (blockIndex 160), mark24, mark160, template119, [
       (EN.Certificate.SharedKeys.v12177, maskMove56)]⟩,
     ⟨(blockIndex 24), (blockIndex 161), mark24, mark161, template120, [
       (EN.Certificate.SharedKeys.v12243, maskMove61)]⟩,
     ⟨(blockIndex 24), (blockIndex 162), mark24, mark162, template120, [
       (EN.Certificate.SharedKeys.v12237, maskMove70)]⟩,
     ⟨(blockIndex 24), (blockIndex 163), mark24, mark163, template120, [
       (EN.Certificate.SharedKeys.v12242, maskMove71)]⟩,
     ⟨(blockIndex 24), (blockIndex 164), mark24, mark164, template120, [
       (EN.Certificate.SharedKeys.v12247, maskMove70)]⟩,
     ⟨(blockIndex 24), (blockIndex 165), mark24, mark165, template120, [
       (EN.Certificate.SharedKeys.v12242, maskMove72)]⟩,
     ⟨(blockIndex 24), (blockIndex 166), mark24, mark166, template120, [
       (EN.Certificate.SharedKeys.v12253, maskMove61)]⟩,
     ⟨(blockIndex 24), (blockIndex 167), mark24, mark167, template120, [
       (EN.Certificate.SharedKeys.v12259, maskMove65)]⟩,
     ⟨(blockIndex 24), (blockIndex 168), mark24, mark168, template120, [
       (EN.Certificate.SharedKeys.v12259, maskMove66)]⟩,
     ⟨(blockIndex 24), (blockIndex 169), mark24, mark169, template120, [
       (EN.Certificate.SharedKeys.v12252, maskMove69)]⟩,
     ⟨(blockIndex 24), (blockIndex 170), mark24, mark170, template120, [
       (EN.Certificate.SharedKeys.v12252, maskMove70)]⟩,
     ⟨(blockIndex 24), (blockIndex 171), mark24, mark171, template120, [
       (EN.Certificate.SharedKeys.v12258, maskMove70)]⟩,
     ⟨(blockIndex 24), (blockIndex 172), mark24, mark172, template121, [
       (EN.Certificate.SharedKeys.v02299, maskMove2)]⟩,
     ⟨(blockIndex 24), (blockIndex 173), mark24, mark173, template122, [
       (EN.Certificate.SharedKeys.v11991, maskMove75)]⟩,
     ⟨(blockIndex 24), (blockIndex 174), mark24, mark174, template121, [
       (EN.Certificate.SharedKeys.v02280, maskMove4)]⟩] (by checked_rfl)

end Representatives2112

namespace Representatives2144


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 175), mark24, mark175, template122, [
      (EN.Certificate.SharedKeys.v11984, maskMove77)]⟩,
     ⟨(blockIndex 24), (blockIndex 176), mark24, mark176, template121, [
       (EN.Certificate.SharedKeys.v02296, maskMove5)]⟩,
     ⟨(blockIndex 24), (blockIndex 177), mark24, mark177, template122, [
       (EN.Certificate.SharedKeys.v11990, maskMove78)]⟩,
     ⟨(blockIndex 24), (blockIndex 178), mark24, mark178, template121, [
       (EN.Certificate.SharedKeys.v02312, maskMove4)]⟩,
     ⟨(blockIndex 24), (blockIndex 179), mark24, mark179, template122, [
       (EN.Certificate.SharedKeys.v11955, maskMove77)]⟩,
     ⟨(blockIndex 24), (blockIndex 180), mark24, mark180, template121, [
       (EN.Certificate.SharedKeys.v02331, maskMove2)]⟩,
     ⟨(blockIndex 24), (blockIndex 181), mark24, mark181, template122, [
       (EN.Certificate.SharedKeys.v11997, maskMove75)]⟩,
     ⟨(blockIndex 24), (blockIndex 182), mark24, mark182, template121, [
       (EN.Certificate.SharedKeys.v02349, maskMove4)]⟩,
     ⟨(blockIndex 24), (blockIndex 183), mark24, mark183, template122, [
       (EN.Certificate.SharedKeys.v12003, maskMove77)]⟩,
     ⟨(blockIndex 24), (blockIndex 184), mark24, mark184, template121, [
       (EN.Certificate.SharedKeys.v02328, maskMove4)]⟩,
     ⟨(blockIndex 24), (blockIndex 185), mark24, mark185, template122, [
       (EN.Certificate.SharedKeys.v11996, maskMove77)]⟩,
     ⟨(blockIndex 24), (blockIndex 186), mark24, mark186, template122, [
       (EN.Certificate.SharedKeys.v11972, maskMove77)]⟩,
     ⟨(blockIndex 24), (blockIndex 187), mark24, mark187, template123, [
       (EN.Certificate.SharedKeys.v12479, maskMove81)]⟩,
     ⟨(blockIndex 24), (blockIndex 188), mark24, mark188, template123, [
       (EN.Certificate.SharedKeys.v12473, maskMove85)]⟩,
     ⟨(blockIndex 24), (blockIndex 189), mark24, mark189, template123, [
       (EN.Certificate.SharedKeys.v12478, maskMove87)]⟩,
     ⟨(blockIndex 24), (blockIndex 190), mark24, mark190, template123, [
       (EN.Certificate.SharedKeys.v12452, maskMove85)]⟩,
     ⟨(blockIndex 24), (blockIndex 191), mark24, mark191, template123, [
       (EN.Certificate.SharedKeys.v12452, maskMove86)]⟩,
     ⟨(blockIndex 24), (blockIndex 192), mark24, mark192, template123, [
       (EN.Certificate.SharedKeys.v12489, maskMove81)]⟩,
     ⟨(blockIndex 24), (blockIndex 193), mark24, mark193, template123, [
       (EN.Certificate.SharedKeys.v12494, maskMove85)]⟩,
     ⟨(blockIndex 24), (blockIndex 194), mark24, mark194, template123, [
       (EN.Certificate.SharedKeys.v12488, maskMove85)]⟩,
     ⟨(blockIndex 24), (blockIndex 195), mark24, mark195, template123, [
       (EN.Certificate.SharedKeys.v12483, maskMove85)]⟩,
     ⟨(blockIndex 24), (blockIndex 196), mark24, mark196, template124, [
       (EN.Certificate.SharedKeys.v13038, maskMove89)]⟩,
     ⟨(blockIndex 24), (blockIndex 197), mark24, mark197, template124, [
       (EN.Certificate.SharedKeys.v13059, maskMove89)]⟩,
     ⟨(blockIndex 24), (blockIndex 198), mark24, mark198, template124, [
       (EN.Certificate.SharedKeys.v13065, maskMove89)]⟩,
     ⟨(blockIndex 24), (blockIndex 199), mark24, mark199, template124, [
       (EN.Certificate.SharedKeys.v13072, maskMove89)]⟩,
     ⟨(blockIndex 24), (blockIndex 200), mark24, mark200, template124, [
       (EN.Certificate.SharedKeys.v13093, maskMove89)]⟩,
     ⟨(blockIndex 24), (blockIndex 201), mark24, mark201, template124, [
       (EN.Certificate.SharedKeys.v13097, maskMove89)]⟩,
     ⟨(blockIndex 24), (blockIndex 202), mark24, mark202, template124, [
       (EN.Certificate.SharedKeys.v13079, maskMove89)]⟩,
     ⟨(blockIndex 24), (blockIndex 203), mark24, mark203, template124, [
       (EN.Certificate.SharedKeys.v13102, maskMove89)]⟩,
     ⟨(blockIndex 24), (blockIndex 204), mark24, mark204, template124, [
       (EN.Certificate.SharedKeys.v13086, maskMove89)]⟩,
     ⟨(blockIndex 24), (blockIndex 205), mark24, mark205, template125, [
       (EN.Certificate.SharedKeys.v13199, maskMove92)]⟩,
     ⟨(blockIndex 24), (blockIndex 206), mark24, mark206, template125, [
       (EN.Certificate.SharedKeys.v13237, maskMove92)]⟩] (by checked_rfl)

end Representatives2144

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives2176


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 207), mark24, mark207, template125, [
      (EN.Certificate.SharedKeys.v13243, maskMove92)]⟩,
     ⟨(blockIndex 24), (blockIndex 208), mark24, mark208, template125, [
       (EN.Certificate.SharedKeys.v13250, maskMove92)]⟩,
     ⟨(blockIndex 24), (blockIndex 209), mark24, mark209, template125, [
       (EN.Certificate.SharedKeys.v13155, maskMove92)]⟩,
     ⟨(blockIndex 24), (blockIndex 210), mark24, mark210, template125, [
       (EN.Certificate.SharedKeys.v13271, maskMove92)]⟩,
     ⟨(blockIndex 24), (blockIndex 211), mark24, mark211, template125, [
       (EN.Certificate.SharedKeys.v13278, maskMove92)]⟩,
     ⟨(blockIndex 24), (blockIndex 212), mark24, mark212, template125, [
       (EN.Certificate.SharedKeys.v13257, maskMove92)]⟩,
     ⟨(blockIndex 24), (blockIndex 213), mark24, mark213, template125, [
       (EN.Certificate.SharedKeys.v13285, maskMove92)]⟩,
     ⟨(blockIndex 24), (blockIndex 214), mark24, mark214, template125, [
       (EN.Certificate.SharedKeys.v13264, maskMove92)]⟩,
     ⟨(blockIndex 24), (blockIndex 215), mark24, mark215, template126, [
       (EN.Certificate.SharedKeys.v13037, maskMove94)]⟩,
     ⟨(blockIndex 24), (blockIndex 216), mark24, mark216, template126, [
       (EN.Certificate.SharedKeys.v13032, maskMove97)]⟩,
     ⟨(blockIndex 24), (blockIndex 217), mark24, mark217, template126, [
       (EN.Certificate.SharedKeys.v13036, maskMove95)]⟩,
     ⟨(blockIndex 24), (blockIndex 218), mark24, mark218, template126, [
       (EN.Certificate.SharedKeys.v13043, maskMove95)]⟩,
     ⟨(blockIndex 24), (blockIndex 219), mark24, mark219, template126, [
       (EN.Certificate.SharedKeys.v13037, maskMove96)]⟩,
     ⟨(blockIndex 24), (blockIndex 220), mark24, mark220, template126, [
       (EN.Certificate.SharedKeys.v13053, maskMove97)]⟩,
     ⟨(blockIndex 24), (blockIndex 221), mark24, mark221, template126, [
       (EN.Certificate.SharedKeys.v13036, maskMove97)]⟩,
     ⟨(blockIndex 24), (blockIndex 222), mark24, mark222, template126, [
       (EN.Certificate.SharedKeys.v13043, maskMove97)]⟩,
     ⟨(blockIndex 24), (blockIndex 223), mark24, mark223, template126, [
       (EN.Certificate.SharedKeys.v13049, maskMove97)]⟩,
     ⟨(blockIndex 24), (blockIndex 224), mark24, mark224, template127, [
       (EN.Certificate.SharedKeys.v13198, maskMove98)]⟩,
     ⟨(blockIndex 24), (blockIndex 225), mark24, mark225, template127, [
       (EN.Certificate.SharedKeys.v13191, maskMove99)]⟩,
     ⟨(blockIndex 24), (blockIndex 226), mark24, mark226, template127, [
       (EN.Certificate.SharedKeys.v13197, maskMove99)]⟩,
     ⟨(blockIndex 24), (blockIndex 227), mark24, mark227, template127, [
       (EN.Certificate.SharedKeys.v13204, maskMove99)]⟩,
     ⟨(blockIndex 24), (blockIndex 228), mark24, mark228, template127, [
       (EN.Certificate.SharedKeys.v13147, maskMove99)]⟩,
     ⟨(blockIndex 24), (blockIndex 229), mark24, mark229, template127, [
       (EN.Certificate.SharedKeys.v13223, maskMove98)]⟩,
     ⟨(blockIndex 24), (blockIndex 230), mark24, mark230, template127, [
       (EN.Certificate.SharedKeys.v13229, maskMove99)]⟩,
     ⟨(blockIndex 24), (blockIndex 231), mark24, mark231, template127, [
       (EN.Certificate.SharedKeys.v13222, maskMove99)]⟩,
     ⟨(blockIndex 24), (blockIndex 232), mark24, mark232, template127, [
       (EN.Certificate.SharedKeys.v13210, maskMove99)]⟩,
     ⟨(blockIndex 24), (blockIndex 233), mark24, mark233, template127, [
       (EN.Certificate.SharedKeys.v13216, maskMove99)]⟩,
     ⟨(blockIndex 24), (blockIndex 234), mark24, mark234, template128, [
       (EN.Certificate.SharedKeys.v13836, maskMove101)]⟩,
     ⟨(blockIndex 24), (blockIndex 235), mark24, mark235, template128, [
       (EN.Certificate.SharedKeys.v13829, maskMove101)]⟩,
     ⟨(blockIndex 24), (blockIndex 236), mark24, mark236, template128, [
       (EN.Certificate.SharedKeys.v13842, maskMove101)]⟩,
     ⟨(blockIndex 24), (blockIndex 237), mark24, mark237, template128, [
       (EN.Certificate.SharedKeys.v13849, maskMove101)]⟩,
     ⟨(blockIndex 24), (blockIndex 238), mark24, mark238, template128, [
       (EN.Certificate.SharedKeys.v13877, maskMove101)]⟩] (by checked_rfl)

end Representatives2176

namespace Representatives2208


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 239), mark24, mark239, template128, [
      (EN.Certificate.SharedKeys.v13891, maskMove101)]⟩,
     ⟨(blockIndex 24), (blockIndex 240), mark24, mark240, template128, [
       (EN.Certificate.SharedKeys.v13863, maskMove101)]⟩,
     ⟨(blockIndex 24), (blockIndex 241), mark24, mark241, template128, [
       (EN.Certificate.SharedKeys.v13884, maskMove101)]⟩,
     ⟨(blockIndex 24), (blockIndex 242), mark24, mark242, template128, [
       (EN.Certificate.SharedKeys.v13856, maskMove101)]⟩,
     ⟨(blockIndex 24), (blockIndex 243), mark24, mark243, template128, [
       (EN.Certificate.SharedKeys.v13870, maskMove101)]⟩,
     ⟨(blockIndex 24), (blockIndex 244), mark24, mark244, template129, [
       (EN.Certificate.SharedKeys.v14112, maskMove103)]⟩,
     ⟨(blockIndex 24), (blockIndex 245), mark24, mark245, template129, [
       (EN.Certificate.SharedKeys.v14105, maskMove103)]⟩,
     ⟨(blockIndex 24), (blockIndex 246), mark24, mark246, template129, [
       (EN.Certificate.SharedKeys.v14118, maskMove103)]⟩,
     ⟨(blockIndex 24), (blockIndex 247), mark24, mark247, template129, [
       (EN.Certificate.SharedKeys.v14125, maskMove103)]⟩,
     ⟨(blockIndex 24), (blockIndex 248), mark24, mark248, template129, [
       (EN.Certificate.SharedKeys.v14060, maskMove103)]⟩,
     ⟨(blockIndex 24), (blockIndex 249), mark24, mark249, template129, [
       (EN.Certificate.SharedKeys.v14153, maskMove103)]⟩,
     ⟨(blockIndex 24), (blockIndex 250), mark24, mark250, template129, [
       (EN.Certificate.SharedKeys.v14167, maskMove103)]⟩,
     ⟨(blockIndex 24), (blockIndex 251), mark24, mark251, template129, [
       (EN.Certificate.SharedKeys.v14139, maskMove103)]⟩,
     ⟨(blockIndex 24), (blockIndex 252), mark24, mark252, template129, [
       (EN.Certificate.SharedKeys.v14160, maskMove103)]⟩,
     ⟨(blockIndex 24), (blockIndex 253), mark24, mark253, template129, [
       (EN.Certificate.SharedKeys.v14132, maskMove103)]⟩,
     ⟨(blockIndex 24), (blockIndex 254), mark24, mark254, template129, [
       (EN.Certificate.SharedKeys.v14146, maskMove103)]⟩,
     ⟨(blockIndex 24), (blockIndex 255), mark24, mark255, template164, [
       (EN.Certificate.SharedKeys.v13064, maskMove105)]⟩,
     ⟨(blockIndex 24), (blockIndex 256), mark24, mark256, template164, [
       (EN.Certificate.SharedKeys.v13057, maskMove105)]⟩,
     ⟨(blockIndex 24), (blockIndex 257), mark24, mark257, template164, [
       (EN.Certificate.SharedKeys.v13036, maskMove105)]⟩,
     ⟨(blockIndex 24), (blockIndex 258), mark24, mark258, template164, [
       (EN.Certificate.SharedKeys.v13070, maskMove105)]⟩,
     ⟨(blockIndex 24), (blockIndex 259), mark24, mark259, template164, [
       (EN.Certificate.SharedKeys.v13100, maskMove105)]⟩,
     ⟨(blockIndex 24), (blockIndex 260), mark24, mark260, template164, [
       (EN.Certificate.SharedKeys.v13096, maskMove105)]⟩,
     ⟨(blockIndex 24), (blockIndex 261), mark24, mark261, template164, [
       (EN.Certificate.SharedKeys.v13091, maskMove107)]⟩,
     ⟨(blockIndex 24), (blockIndex 262), mark24, mark262, template164, [
       (EN.Certificate.SharedKeys.v13077, maskMove105)]⟩,
     ⟨(blockIndex 24), (blockIndex 263), mark24, mark263, template164, [
       (EN.Certificate.SharedKeys.v13084, maskMove105)]⟩,
     ⟨(blockIndex 24), (blockIndex 264), mark24, mark264, template165, [
       (EN.Certificate.SharedKeys.v13242, maskMove109)]⟩,
     ⟨(blockIndex 24), (blockIndex 265), mark24, mark265, template165, [
       (EN.Certificate.SharedKeys.v13235, maskMove109)]⟩,
     ⟨(blockIndex 24), (blockIndex 266), mark24, mark266, template165, [
       (EN.Certificate.SharedKeys.v13197, maskMove109)]⟩,
     ⟨(blockIndex 24), (blockIndex 267), mark24, mark267, template165, [
       (EN.Certificate.SharedKeys.v13248, maskMove109)]⟩,
     ⟨(blockIndex 24), (blockIndex 268), mark24, mark268, template165, [
       (EN.Certificate.SharedKeys.v13153, maskMove109)]⟩,
     ⟨(blockIndex 24), (blockIndex 269), mark24, mark269, template165, [
       (EN.Certificate.SharedKeys.v13283, maskMove109)]⟩,
     ⟨(blockIndex 24), (blockIndex 270), mark24, mark270, template165, [
       (EN.Certificate.SharedKeys.v13276, maskMove109)]⟩] (by checked_rfl)

end Representatives2208

end EN.Certificate.ReplayFlagActions.Block341
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives2240


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 271), mark24, mark271, template165, [
      (EN.Certificate.SharedKeys.v13269, maskMove109)]⟩,
     ⟨(blockIndex 24), (blockIndex 272), mark24, mark272, template165, [
       (EN.Certificate.SharedKeys.v13255, maskMove109)]⟩,
     ⟨(blockIndex 24), (blockIndex 273), mark24, mark273, template165, [
       (EN.Certificate.SharedKeys.v13262, maskMove109)]⟩,
     ⟨(blockIndex 24), (blockIndex 274), mark24, mark274, template166, [
       (EN.Certificate.SharedKeys.v13843, maskMove110)]⟩,
     ⟨(blockIndex 24), (blockIndex 275), mark24, mark275, template166, [
       (EN.Certificate.SharedKeys.v13898, maskMove111)]⟩,
     ⟨(blockIndex 24), (blockIndex 276), mark24, mark276, template166, [
       (EN.Certificate.SharedKeys.v13842, maskMove111)]⟩,
     ⟨(blockIndex 24), (blockIndex 277), mark24, mark277, template166, [
       (EN.Certificate.SharedKeys.v13904, maskMove111)]⟩,
     ⟨(blockIndex 24), (blockIndex 278), mark24, mark278, template166, [
       (EN.Certificate.SharedKeys.v13930, maskMove110)]⟩,
     ⟨(blockIndex 24), (blockIndex 279), mark24, mark279, template166, [
       (EN.Certificate.SharedKeys.v13923, maskMove111)]⟩,
     ⟨(blockIndex 24), (blockIndex 280), mark24, mark280, template166, [
       (EN.Certificate.SharedKeys.v13911, maskMove110)]⟩,
     ⟨(blockIndex 24), (blockIndex 281), mark24, mark281, template166, [
       (EN.Certificate.SharedKeys.v13929, maskMove111)]⟩,
     ⟨(blockIndex 24), (blockIndex 282), mark24, mark282, template166, [
       (EN.Certificate.SharedKeys.v13910, maskMove111)]⟩,
     ⟨(blockIndex 24), (blockIndex 283), mark24, mark283, template166, [
       (EN.Certificate.SharedKeys.v13917, maskMove111)]⟩,
     ⟨(blockIndex 24), (blockIndex 284), mark24, mark284, template167, [
       (EN.Certificate.SharedKeys.v14119, maskMove112)]⟩,
     ⟨(blockIndex 24), (blockIndex 285), mark24, mark285, template167, [
       (EN.Certificate.SharedKeys.v14174, maskMove113)]⟩,
     ⟨(blockIndex 24), (blockIndex 286), mark24, mark286, template167, [
       (EN.Certificate.SharedKeys.v14118, maskMove113)]⟩,
     ⟨(blockIndex 24), (blockIndex 287), mark24, mark287, template167, [
       (EN.Certificate.SharedKeys.v14180, maskMove113)]⟩,
     ⟨(blockIndex 24), (blockIndex 288), mark24, mark288, template167, [
       (EN.Certificate.SharedKeys.v14067, maskMove113)]⟩,
     ⟨(blockIndex 24), (blockIndex 289), mark24, mark289, template167, [
       (EN.Certificate.SharedKeys.v14206, maskMove112)]⟩,
     ⟨(blockIndex 24), (blockIndex 290), mark24, mark290, template167, [
       (EN.Certificate.SharedKeys.v14199, maskMove113)]⟩,
     ⟨(blockIndex 24), (blockIndex 291), mark24, mark291, template167, [
       (EN.Certificate.SharedKeys.v14187, maskMove112)]⟩,
     ⟨(blockIndex 24), (blockIndex 292), mark24, mark292, template167, [
       (EN.Certificate.SharedKeys.v14205, maskMove113)]⟩,
     ⟨(blockIndex 24), (blockIndex 293), mark24, mark293, template167, [
       (EN.Certificate.SharedKeys.v14186, maskMove113)]⟩,
     ⟨(blockIndex 24), (blockIndex 294), mark24, mark294, template167, [
       (EN.Certificate.SharedKeys.v14193, maskMove113)]⟩,
     ⟨(blockIndex 24), (blockIndex 295), mark24, mark295, template130, [
       (EN.Certificate.SharedKeys.v13841, maskMove114)]⟩,
     ⟨(blockIndex 24), (blockIndex 296), mark24, mark296, template130, [
       (EN.Certificate.SharedKeys.v13828, maskMove114)]⟩,
     ⟨(blockIndex 24), (blockIndex 297), mark24, mark297, template130, [
       (EN.Certificate.SharedKeys.v13835, maskMove114)]⟩,
     ⟨(blockIndex 24), (blockIndex 298), mark24, mark298, template130, [
       (EN.Certificate.SharedKeys.v13848, maskMove114)]⟩,
     ⟨(blockIndex 24), (blockIndex 299), mark24, mark299, template130, [
       (EN.Certificate.SharedKeys.v13883, maskMove114)]⟩,
     ⟨(blockIndex 24), (blockIndex 300), mark24, mark300, template130, [
       (EN.Certificate.SharedKeys.v13890, maskMove114)]⟩,
     ⟨(blockIndex 24), (blockIndex 301), mark24, mark301, template130, [
       (EN.Certificate.SharedKeys.v13876, maskMove114)]⟩,
     ⟨(blockIndex 24), (blockIndex 302), mark24, mark302, template130, [
       (EN.Certificate.SharedKeys.v13855, maskMove114)]⟩] (by checked_rfl)

end Representatives2240

namespace Representatives2272


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 303), mark24, mark303, template130, [
      (EN.Certificate.SharedKeys.v13862, maskMove114)]⟩,
     ⟨(blockIndex 24), (blockIndex 304), mark24, mark304, template130, [
       (EN.Certificate.SharedKeys.v13869, maskMove114)]⟩,
     ⟨(blockIndex 24), (blockIndex 305), mark24, mark305, template131, [
       (EN.Certificate.SharedKeys.v14117, maskMove116)]⟩,
     ⟨(blockIndex 24), (blockIndex 306), mark24, mark306, template131, [
       (EN.Certificate.SharedKeys.v14104, maskMove116)]⟩,
     ⟨(blockIndex 24), (blockIndex 307), mark24, mark307, template131, [
       (EN.Certificate.SharedKeys.v14111, maskMove116)]⟩,
     ⟨(blockIndex 24), (blockIndex 308), mark24, mark308, template131, [
       (EN.Certificate.SharedKeys.v14124, maskMove116)]⟩,
     ⟨(blockIndex 24), (blockIndex 309), mark24, mark309, template131, [
       (EN.Certificate.SharedKeys.v14059, maskMove116)]⟩,
     ⟨(blockIndex 24), (blockIndex 310), mark24, mark310, template131, [
       (EN.Certificate.SharedKeys.v14159, maskMove116)]⟩,
     ⟨(blockIndex 24), (blockIndex 311), mark24, mark311, template131, [
       (EN.Certificate.SharedKeys.v14166, maskMove116)]⟩,
     ⟨(blockIndex 24), (blockIndex 312), mark24, mark312, template131, [
       (EN.Certificate.SharedKeys.v14152, maskMove116)]⟩,
     ⟨(blockIndex 24), (blockIndex 313), mark24, mark313, template131, [
       (EN.Certificate.SharedKeys.v14131, maskMove116)]⟩,
     ⟨(blockIndex 24), (blockIndex 314), mark24, mark314, template131, [
       (EN.Certificate.SharedKeys.v14138, maskMove116)]⟩,
     ⟨(blockIndex 24), (blockIndex 315), mark24, mark315, template131, [
       (EN.Certificate.SharedKeys.v14145, maskMove116)]⟩,
     ⟨(blockIndex 24), (blockIndex 316), mark24, mark316, template132, [
       (EN.Certificate.SharedKeys.v14336, maskMove119)]⟩,
     ⟨(blockIndex 24), (blockIndex 317), mark24, mark317, template132, [
       (EN.Certificate.SharedKeys.v14329, maskMove121)]⟩,
     ⟨(blockIndex 24), (blockIndex 318), mark24, mark318, template132, [
       (EN.Certificate.SharedKeys.v14335, maskMove122)]⟩,
     ⟨(blockIndex 24), (blockIndex 319), mark24, mark319, template132, [
       (EN.Certificate.SharedKeys.v14341, maskMove121)]⟩,
     ⟨(blockIndex 24), (blockIndex 320), mark24, mark320, template132, [
       (EN.Certificate.SharedKeys.v14364, maskMove119)]⟩,
     ⟨(blockIndex 24), (blockIndex 321), mark24, mark321, template132, [
       (EN.Certificate.SharedKeys.v14370, maskMove121)]⟩,
     ⟨(blockIndex 24), (blockIndex 322), mark24, mark322, template132, [
       (EN.Certificate.SharedKeys.v14353, maskMove119)]⟩,
     ⟨(blockIndex 24), (blockIndex 323), mark24, mark323, template132, [
       (EN.Certificate.SharedKeys.v14363, maskMove121)]⟩,
     ⟨(blockIndex 24), (blockIndex 324), mark24, mark324, template132, [
       (EN.Certificate.SharedKeys.v14347, maskMove121)]⟩,
     ⟨(blockIndex 24), (blockIndex 325), mark24, mark325, template132, [
       (EN.Certificate.SharedKeys.v14352, maskMove121)]⟩,
     ⟨(blockIndex 24), (blockIndex 326), mark24, mark326, template132, [
       (EN.Certificate.SharedKeys.v14357, maskMove121)]⟩,
     ⟨(blockIndex 24), (blockIndex 327), mark24, mark327, template133, [
       (EN.Certificate.SharedKeys.v14428, maskMove129)]⟩,
     ⟨(blockIndex 24), (blockIndex 328), mark24, mark328, template133, [
       (EN.Certificate.SharedKeys.v14421, maskMove131)]⟩,
     ⟨(blockIndex 24), (blockIndex 329), mark24, mark329, template133, [
       (EN.Certificate.SharedKeys.v14427, maskMove132)]⟩,
     ⟨(blockIndex 24), (blockIndex 330), mark24, mark330, template133, [
       (EN.Certificate.SharedKeys.v14433, maskMove131)]⟩,
     ⟨(blockIndex 24), (blockIndex 331), mark24, mark331, template133, [
       (EN.Certificate.SharedKeys.v14405, maskMove131)]⟩,
     ⟨(blockIndex 24), (blockIndex 332), mark24, mark332, template133, [
       (EN.Certificate.SharedKeys.v14456, maskMove129)]⟩,
     ⟨(blockIndex 24), (blockIndex 333), mark24, mark333, template133, [
       (EN.Certificate.SharedKeys.v14462, maskMove131)]⟩,
     ⟨(blockIndex 24), (blockIndex 334), mark24, mark334, template133, [
       (EN.Certificate.SharedKeys.v14445, maskMove129)]⟩] (by checked_rfl)

end Representatives2272

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives2304


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 24), (blockIndex 335), mark24, mark335, template133, [
      (EN.Certificate.SharedKeys.v14455, maskMove131)]⟩,
     ⟨(blockIndex 24), (blockIndex 336), mark24, mark336, template133, [
       (EN.Certificate.SharedKeys.v14439, maskMove131)]⟩,
     ⟨(blockIndex 24), (blockIndex 337), mark24, mark337, template133, [
       (EN.Certificate.SharedKeys.v14444, maskMove131)]⟩,
     ⟨(blockIndex 24), (blockIndex 338), mark24, mark338, template133, [
       (EN.Certificate.SharedKeys.v14449, maskMove131)]⟩,
     ⟨(blockIndex 25), (blockIndex 25), mark25, mark25, template134, [
       (EN.Certificate.SharedKeys.v16503, maskMove149), (EN.Certificate.SharedKeys.v24300,
       maskMove686)]⟩,
     ⟨(blockIndex 25), (blockIndex 27), mark25, mark27, template134, [
       (EN.Certificate.SharedKeys.v16504, maskMove149), (EN.Certificate.SharedKeys.v24301,
       maskMove686)]⟩,
     ⟨(blockIndex 25), (blockIndex 28), mark25, mark28, template135, [
       (EN.Certificate.SharedKeys.v05923, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 29), mark25, mark29, template134, [
       (EN.Certificate.SharedKeys.v16505, maskMove149), (EN.Certificate.SharedKeys.v24302,
       maskMove686)]⟩,
     ⟨(blockIndex 25), (blockIndex 30), mark25, mark30, template135, [
       (EN.Certificate.SharedKeys.v05929, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 31), mark25, mark31, template134, [
       (EN.Certificate.SharedKeys.v16494, maskMove149), (EN.Certificate.SharedKeys.v24304,
       maskMove686)]⟩,
     ⟨(blockIndex 25), (blockIndex 32), mark25, mark32, template135, [
       (EN.Certificate.SharedKeys.v05933, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 33), mark25, mark33, template134, [
       (EN.Certificate.SharedKeys.v16495, maskMove151), (EN.Certificate.SharedKeys.v24305,
       maskMove686)]⟩,
     ⟨(blockIndex 25), (blockIndex 34), mark25, mark34, template134, [
       (EN.Certificate.SharedKeys.v16500, maskMove150), (EN.Certificate.SharedKeys.v24303,
       maskMove687)]⟩,
     ⟨(blockIndex 25), (blockIndex 35), mark25, mark35, template135, [
       (EN.Certificate.SharedKeys.v05946, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 36), mark25, mark36, template134, [
       (EN.Certificate.SharedKeys.v16506, maskMove149), (EN.Certificate.SharedKeys.v24307,
       maskMove686)]⟩,
     ⟨(blockIndex 25), (blockIndex 37), mark25, mark37, template136, [
       (EN.Certificate.SharedKeys.v17255, maskMove152), (EN.Certificate.SharedKeys.v24366,
       maskMove688)]⟩,
     ⟨(blockIndex 25), (blockIndex 38), mark25, mark38, template136, [
       (EN.Certificate.SharedKeys.v17259, maskMove152), (EN.Certificate.SharedKeys.v24381,
       maskMove688)]⟩,
     ⟨(blockIndex 25), (blockIndex 39), mark25, mark39, template136, [
       (EN.Certificate.SharedKeys.v17260, maskMove152), (EN.Certificate.SharedKeys.v24382,
       maskMove688)]⟩,
     ⟨(blockIndex 25), (blockIndex 40), mark25, mark40, template136, [
       (EN.Certificate.SharedKeys.v17262, maskMove152), (EN.Certificate.SharedKeys.v24383,
       maskMove688)]⟩,
     ⟨(blockIndex 25), (blockIndex 41), mark25, mark41, template136, [
       (EN.Certificate.SharedKeys.v17261, maskMove152), (EN.Certificate.SharedKeys.v24374,
       maskMove688)]⟩,
     ⟨(blockIndex 25), (blockIndex 42), mark25, mark42, template136, [
       (EN.Certificate.SharedKeys.v17263, maskMove152), (EN.Certificate.SharedKeys.v24385,
       maskMove688)]⟩,
     ⟨(blockIndex 25), (blockIndex 43), mark25, mark43, template136, [
       (EN.Certificate.SharedKeys.v17264, maskMove152), (EN.Certificate.SharedKeys.v24386,
       maskMove688)]⟩,
     ⟨(blockIndex 25), (blockIndex 44), mark25, mark44, template136, [
       (EN.Certificate.SharedKeys.v17265, maskMove152), (EN.Certificate.SharedKeys.v24384,
       maskMove688)]⟩,
     ⟨(blockIndex 25), (blockIndex 45), mark25, mark45, template136, [
       (EN.Certificate.SharedKeys.v17267, maskMove152), (EN.Certificate.SharedKeys.v24389,
       maskMove688)]⟩,
     ⟨(blockIndex 25), (blockIndex 47), mark25, mark47, template138, [
       (EN.Certificate.SharedKeys.v18375, maskMove159), (EN.Certificate.SharedKeys.v26028,
       maskMove696)]⟩,
     ⟨(blockIndex 25), (blockIndex 51), mark25, mark51, template138, [
       (EN.Certificate.SharedKeys.v18376, maskMove160), (EN.Certificate.SharedKeys.v26029,
       maskMove697)]⟩,
     ⟨(blockIndex 25), (blockIndex 52), mark25, mark52, template137, [
       (EN.Certificate.SharedKeys.v05922, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 53), mark25, mark53, template138, [
       (EN.Certificate.SharedKeys.v18377, maskMove160), (EN.Certificate.SharedKeys.v26030,
       maskMove697)]⟩,
     ⟨(blockIndex 25), (blockIndex 54), mark25, mark54, template137, [
       (EN.Certificate.SharedKeys.v05928, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 55), mark25, mark55, template138, [
       (EN.Certificate.SharedKeys.v18375, maskMove162), (EN.Certificate.SharedKeys.v26031,
       maskMove697)]⟩,
     ⟨(blockIndex 25), (blockIndex 56), mark25, mark56, template137, [
       (EN.Certificate.SharedKeys.v05932, maskMove20)]⟩,
     ⟨(blockIndex 25), (blockIndex 57), mark25, mark57, template138, [
       (EN.Certificate.SharedKeys.v18378, maskMove160), (EN.Certificate.SharedKeys.v26035,
       maskMove697)]⟩] (by checked_rfl)

end Representatives2304

namespace Representatives2336


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 58), mark25, mark58, template137, [
      (EN.Certificate.SharedKeys.v05945, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 59), mark25, mark59, template138, [
       (EN.Certificate.SharedKeys.v18376, maskMove162), (EN.Certificate.SharedKeys.v26033,
       maskMove697)]⟩,
     ⟨(blockIndex 25), (blockIndex 60), mark25, mark60, template138, [
       (EN.Certificate.SharedKeys.v18377, maskMove162), (EN.Certificate.SharedKeys.v26032,
       maskMove697)]⟩,
     ⟨(blockIndex 25), (blockIndex 61), mark25, mark61, template139, [
       (EN.Certificate.SharedKeys.v18558, maskMove165), (EN.Certificate.SharedKeys.v26217,
       maskMove698)]⟩,
     ⟨(blockIndex 25), (blockIndex 62), mark25, mark62, template139, [
       (EN.Certificate.SharedKeys.v18567, maskMove165), (EN.Certificate.SharedKeys.v26227,
       maskMove698)]⟩,
     ⟨(blockIndex 25), (blockIndex 63), mark25, mark63, template139, [
       (EN.Certificate.SharedKeys.v18568, maskMove165), (EN.Certificate.SharedKeys.v26229,
       maskMove698)]⟩,
     ⟨(blockIndex 25), (blockIndex 64), mark25, mark64, template139, [
       (EN.Certificate.SharedKeys.v18570, maskMove165), (EN.Certificate.SharedKeys.v26230,
       maskMove698)]⟩,
     ⟨(blockIndex 25), (blockIndex 65), mark25, mark65, template139, [
       (EN.Certificate.SharedKeys.v18569, maskMove165), (EN.Certificate.SharedKeys.v26228,
       maskMove698)]⟩,
     ⟨(blockIndex 25), (blockIndex 66), mark25, mark66, template139, [
       (EN.Certificate.SharedKeys.v18571, maskMove165), (EN.Certificate.SharedKeys.v26231,
       maskMove698)]⟩,
     ⟨(blockIndex 25), (blockIndex 67), mark25, mark67, template139, [
       (EN.Certificate.SharedKeys.v18572, maskMove165), (EN.Certificate.SharedKeys.v26233,
       maskMove698)]⟩,
     ⟨(blockIndex 25), (blockIndex 68), mark25, mark68, template139, [
       (EN.Certificate.SharedKeys.v18574, maskMove165), (EN.Certificate.SharedKeys.v26235,
       maskMove698)]⟩,
     ⟨(blockIndex 25), (blockIndex 69), mark25, mark69, template139, [
       (EN.Certificate.SharedKeys.v18575, maskMove165), (EN.Certificate.SharedKeys.v26234,
       maskMove698)]⟩,
     ⟨(blockIndex 25), (blockIndex 70), mark25, mark70, template140, [
       (EN.Certificate.SharedKeys.v18562, maskMove174), (EN.Certificate.SharedKeys.v26774,
       maskMove703)]⟩,
     ⟨(blockIndex 25), (blockIndex 71), mark25, mark71, template140, [
       (EN.Certificate.SharedKeys.v18597, maskMove174), (EN.Certificate.SharedKeys.v26784,
       maskMove703)]⟩,
     ⟨(blockIndex 25), (blockIndex 72), mark25, mark72, template140, [
       (EN.Certificate.SharedKeys.v18598, maskMove174), (EN.Certificate.SharedKeys.v26785,
       maskMove703)]⟩,
     ⟨(blockIndex 25), (blockIndex 73), mark25, mark73, template140, [
       (EN.Certificate.SharedKeys.v18599, maskMove174), (EN.Certificate.SharedKeys.v26786,
       maskMove703)]⟩,
     ⟨(blockIndex 25), (blockIndex 74), mark25, mark74, template140, [
       (EN.Certificate.SharedKeys.v18571, maskMove174), (EN.Certificate.SharedKeys.v26788,
       maskMove703)]⟩,
     ⟨(blockIndex 25), (blockIndex 75), mark25, mark75, template140, [
       (EN.Certificate.SharedKeys.v18579, maskMove174), (EN.Certificate.SharedKeys.v26789,
       maskMove703)]⟩,
     ⟨(blockIndex 25), (blockIndex 76), mark25, mark76, template140, [
       (EN.Certificate.SharedKeys.v18586, maskMove174), (EN.Certificate.SharedKeys.v26787,
       maskMove703)]⟩,
     ⟨(blockIndex 25), (blockIndex 77), mark25, mark77, template140, [
       (EN.Certificate.SharedKeys.v18600, maskMove174), (EN.Certificate.SharedKeys.v26793,
       maskMove703)]⟩,
     ⟨(blockIndex 25), (blockIndex 78), mark25, mark78, template140, [
       (EN.Certificate.SharedKeys.v18601, maskMove174), (EN.Certificate.SharedKeys.v26791,
       maskMove703)]⟩,
     ⟨(blockIndex 25), (blockIndex 79), mark25, mark79, template141, [
       (EN.Certificate.SharedKeys.v19356, maskMove176), (EN.Certificate.SharedKeys.v26907,
       maskMove705)]⟩,
     ⟨(blockIndex 25), (blockIndex 80), mark25, mark80, template141, [
       (EN.Certificate.SharedKeys.v19360, maskMove176), (EN.Certificate.SharedKeys.v26928,
       maskMove705)]⟩,
     ⟨(blockIndex 25), (blockIndex 81), mark25, mark81, template141, [
       (EN.Certificate.SharedKeys.v19361, maskMove176), (EN.Certificate.SharedKeys.v26929,
       maskMove705)]⟩,
     ⟨(blockIndex 25), (blockIndex 82), mark25, mark82, template141, [
       (EN.Certificate.SharedKeys.v19362, maskMove176), (EN.Certificate.SharedKeys.v26930,
       maskMove705)]⟩,
     ⟨(blockIndex 25), (blockIndex 83), mark25, mark83, template141, [
       (EN.Certificate.SharedKeys.v19361, maskMove177), (EN.Certificate.SharedKeys.v26918,
       maskMove705)]⟩,
     ⟨(blockIndex 25), (blockIndex 84), mark25, mark84, template141, [
       (EN.Certificate.SharedKeys.v19363, maskMove176), (EN.Certificate.SharedKeys.v26932,
       maskMove705)]⟩,
     ⟨(blockIndex 25), (blockIndex 85), mark25, mark85, template141, [
       (EN.Certificate.SharedKeys.v19364, maskMove176), (EN.Certificate.SharedKeys.v26933,
       maskMove705)]⟩,
     ⟨(blockIndex 25), (blockIndex 86), mark25, mark86, template141, [
       (EN.Certificate.SharedKeys.v19364, maskMove177), (EN.Certificate.SharedKeys.v26931,
       maskMove705)]⟩,
     ⟨(blockIndex 25), (blockIndex 87), mark25, mark87, template141, [
       (EN.Certificate.SharedKeys.v19366, maskMove176), (EN.Certificate.SharedKeys.v26937,
       maskMove705)]⟩,
     ⟨(blockIndex 25), (blockIndex 88), mark25, mark88, template141, [
       (EN.Certificate.SharedKeys.v19366, maskMove177), (EN.Certificate.SharedKeys.v26935,
       maskMove705)]⟩,
     ⟨(blockIndex 25), (blockIndex 92), mark25, mark92, template168, [
       (EN.Certificate.SharedKeys.v18380, maskMove196), (EN.Certificate.SharedKeys.v26037,
       maskMove718)]⟩] (by checked_rfl)

end Representatives2336

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives2368


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 95), mark25, mark95, template169, [
      (EN.Certificate.SharedKeys.v05921, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 96), mark25, mark96, template168, [
       (EN.Certificate.SharedKeys.v18381, maskMove196), (EN.Certificate.SharedKeys.v26038,
       maskMove718)]⟩,
     ⟨(blockIndex 25), (blockIndex 97), mark25, mark97, template169, [
       (EN.Certificate.SharedKeys.v05927, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 98), mark25, mark98, template168, [
       (EN.Certificate.SharedKeys.v18382, maskMove196), (EN.Certificate.SharedKeys.v26041,
       maskMove718)]⟩,
     ⟨(blockIndex 25), (blockIndex 99), mark25, mark99, template169, [
       (EN.Certificate.SharedKeys.v05932, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 100), mark25, mark100, template168, [
       (EN.Certificate.SharedKeys.v18378, maskMove200), (EN.Certificate.SharedKeys.v26039,
       maskMove718)]⟩,
     ⟨(blockIndex 25), (blockIndex 101), mark25, mark101, template169, [
       (EN.Certificate.SharedKeys.v05944, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 102), mark25, mark102, template168, [
       (EN.Certificate.SharedKeys.v18382, maskMove197), (EN.Certificate.SharedKeys.v26041,
       maskMove719)]⟩,
     ⟨(blockIndex 25), (blockIndex 103), mark25, mark103, template168, [
       (EN.Certificate.SharedKeys.v18383, maskMove197), (EN.Certificate.SharedKeys.v26040,
       maskMove719)]⟩,
     ⟨(blockIndex 25), (blockIndex 104), mark25, mark104, template170, [
       (EN.Certificate.SharedKeys.v18559, maskMove201), (EN.Certificate.SharedKeys.v26219,
       maskMove720)]⟩,
     ⟨(blockIndex 25), (blockIndex 105), mark25, mark105, template170, [
       (EN.Certificate.SharedKeys.v18576, maskMove201), (EN.Certificate.SharedKeys.v26246,
       maskMove720)]⟩,
     ⟨(blockIndex 25), (blockIndex 106), mark25, mark106, template170, [
       (EN.Certificate.SharedKeys.v18568, maskMove201), (EN.Certificate.SharedKeys.v26229,
       maskMove720)]⟩,
     ⟨(blockIndex 25), (blockIndex 107), mark25, mark107, template170, [
       (EN.Certificate.SharedKeys.v18578, maskMove201), (EN.Certificate.SharedKeys.v26247,
       maskMove720)]⟩,
     ⟨(blockIndex 25), (blockIndex 108), mark25, mark108, template170, [
       (EN.Certificate.SharedKeys.v18577, maskMove201), (EN.Certificate.SharedKeys.v26238,
       maskMove720)]⟩,
     ⟨(blockIndex 25), (blockIndex 109), mark25, mark109, template170, [
       (EN.Certificate.SharedKeys.v18580, maskMove201), (EN.Certificate.SharedKeys.v26250,
       maskMove720)]⟩,
     ⟨(blockIndex 25), (blockIndex 110), mark25, mark110, template170, [
       (EN.Certificate.SharedKeys.v18579, maskMove201), (EN.Certificate.SharedKeys.v26248,
       maskMove720)]⟩,
     ⟨(blockIndex 25), (blockIndex 111), mark25, mark111, template170, [
       (EN.Certificate.SharedKeys.v18582, maskMove201), (EN.Certificate.SharedKeys.v26252,
       maskMove720)]⟩,
     ⟨(blockIndex 25), (blockIndex 112), mark25, mark112, template170, [
       (EN.Certificate.SharedKeys.v18583, maskMove201), (EN.Certificate.SharedKeys.v26251,
       maskMove720)]⟩,
     ⟨(blockIndex 25), (blockIndex 113), mark25, mark113, template171, [
       (EN.Certificate.SharedKeys.v18563, maskMove209), (EN.Certificate.SharedKeys.v26775,
       maskMove727)]⟩,
     ⟨(blockIndex 25), (blockIndex 114), mark25, mark114, template171, [
       (EN.Certificate.SharedKeys.v18602, maskMove209), (EN.Certificate.SharedKeys.v26794,
       maskMove727)]⟩,
     ⟨(blockIndex 25), (blockIndex 115), mark25, mark115, template171, [
       (EN.Certificate.SharedKeys.v18598, maskMove209), (EN.Certificate.SharedKeys.v26785,
       maskMove727)]⟩,
     ⟨(blockIndex 25), (blockIndex 116), mark25, mark116, template171, [
       (EN.Certificate.SharedKeys.v18603, maskMove209), (EN.Certificate.SharedKeys.v26795,
       maskMove727)]⟩,
     ⟨(blockIndex 25), (blockIndex 117), mark25, mark117, template171, [
       (EN.Certificate.SharedKeys.v18580, maskMove209), (EN.Certificate.SharedKeys.v26798,
       maskMove727)]⟩,
     ⟨(blockIndex 25), (blockIndex 118), mark25, mark118, template171, [
       (EN.Certificate.SharedKeys.v18572, maskMove209), (EN.Certificate.SharedKeys.v26797,
       maskMove727)]⟩,
     ⟨(blockIndex 25), (blockIndex 119), mark25, mark119, template171, [
       (EN.Certificate.SharedKeys.v18587, maskMove209), (EN.Certificate.SharedKeys.v26796,
       maskMove727)]⟩,
     ⟨(blockIndex 25), (blockIndex 120), mark25, mark120, template171, [
       (EN.Certificate.SharedKeys.v18604, maskMove209), (EN.Certificate.SharedKeys.v26802,
       maskMove727)]⟩,
     ⟨(blockIndex 25), (blockIndex 121), mark25, mark121, template171, [
       (EN.Certificate.SharedKeys.v18605, maskMove209), (EN.Certificate.SharedKeys.v26800,
       maskMove727)]⟩,
     ⟨(blockIndex 25), (blockIndex 122), mark25, mark122, template172, [
       (EN.Certificate.SharedKeys.v19357, maskMove211), (EN.Certificate.SharedKeys.v26908,
       maskMove729)]⟩,
     ⟨(blockIndex 25), (blockIndex 123), mark25, mark123, template172, [
       (EN.Certificate.SharedKeys.v19367, maskMove211), (EN.Certificate.SharedKeys.v26938,
       maskMove729)]⟩,
     ⟨(blockIndex 25), (blockIndex 124), mark25, mark124, template172, [
       (EN.Certificate.SharedKeys.v19361, maskMove211), (EN.Certificate.SharedKeys.v26929,
       maskMove729)]⟩,
     ⟨(blockIndex 25), (blockIndex 125), mark25, mark125, template172, [
       (EN.Certificate.SharedKeys.v19369, maskMove211), (EN.Certificate.SharedKeys.v26939,
       maskMove729)]⟩,
     ⟨(blockIndex 25), (blockIndex 126), mark25, mark126, template172, [
       (EN.Certificate.SharedKeys.v19368, maskMove211), (EN.Certificate.SharedKeys.v26919,
       maskMove729)]⟩] (by checked_rfl)

end Representatives2368

namespace Representatives2400


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 127), mark25, mark127, template172, [
      (EN.Certificate.SharedKeys.v19370, maskMove211), (EN.Certificate.SharedKeys.v26942,
      maskMove729)]⟩,
     ⟨(blockIndex 25), (blockIndex 128), mark25, mark128, template172, [
       (EN.Certificate.SharedKeys.v19364, maskMove213), (EN.Certificate.SharedKeys.v26941,
       maskMove729)]⟩,
     ⟨(blockIndex 25), (blockIndex 129), mark25, mark129, template172, [
       (EN.Certificate.SharedKeys.v19371, maskMove211), (EN.Certificate.SharedKeys.v26940,
       maskMove729)]⟩,
     ⟨(blockIndex 25), (blockIndex 130), mark25, mark130, template172, [
       (EN.Certificate.SharedKeys.v19373, maskMove211), (EN.Certificate.SharedKeys.v26946,
       maskMove729)]⟩,
     ⟨(blockIndex 25), (blockIndex 131), mark25, mark131, template172, [
       (EN.Certificate.SharedKeys.v19374, maskMove211), (EN.Certificate.SharedKeys.v26944,
       maskMove729)]⟩,
     ⟨(blockIndex 25), (blockIndex 132), mark25, mark132, template142, [
       (EN.Certificate.SharedKeys.v22501, maskMove223), (EN.Certificate.SharedKeys.v30325,
       maskMove744)]⟩,
     ⟨(blockIndex 25), (blockIndex 133), mark25, mark133, template142, [
       (EN.Certificate.SharedKeys.v22505, maskMove223), (EN.Certificate.SharedKeys.v30332,
       maskMove744)]⟩,
     ⟨(blockIndex 25), (blockIndex 134), mark25, mark134, template142, [
       (EN.Certificate.SharedKeys.v22506, maskMove223), (EN.Certificate.SharedKeys.v30333,
       maskMove744)]⟩,
     ⟨(blockIndex 25), (blockIndex 135), mark25, mark135, template142, [
       (EN.Certificate.SharedKeys.v22507, maskMove223), (EN.Certificate.SharedKeys.v30334,
       maskMove744)]⟩,
     ⟨(blockIndex 25), (blockIndex 136), mark25, mark136, template142, [
       (EN.Certificate.SharedKeys.v22508, maskMove223), (EN.Certificate.SharedKeys.v30335,
       maskMove744)]⟩,
     ⟨(blockIndex 25), (blockIndex 137), mark25, mark137, template142, [
       (EN.Certificate.SharedKeys.v22509, maskMove223), (EN.Certificate.SharedKeys.v30336,
       maskMove744)]⟩,
     ⟨(blockIndex 25), (blockIndex 138), mark25, mark138, template142, [
       (EN.Certificate.SharedKeys.v22511, maskMove223), (EN.Certificate.SharedKeys.v30341,
       maskMove744)]⟩,
     ⟨(blockIndex 25), (blockIndex 139), mark25, mark139, template142, [
       (EN.Certificate.SharedKeys.v22512, maskMove223), (EN.Certificate.SharedKeys.v30338,
       maskMove744)]⟩,
     ⟨(blockIndex 25), (blockIndex 140), mark25, mark140, template142, [
       (EN.Certificate.SharedKeys.v22513, maskMove223), (EN.Certificate.SharedKeys.v30339,
       maskMove744)]⟩,
     ⟨(blockIndex 25), (blockIndex 141), mark25, mark141, template143, [
       (EN.Certificate.SharedKeys.v22613, maskMove228), (EN.Certificate.SharedKeys.v30368,
       maskMove748)]⟩,
     ⟨(blockIndex 25), (blockIndex 142), mark25, mark142, template143, [
       (EN.Certificate.SharedKeys.v22620, maskMove228), (EN.Certificate.SharedKeys.v30375,
       maskMove748)]⟩,
     ⟨(blockIndex 25), (blockIndex 143), mark25, mark143, template143, [
       (EN.Certificate.SharedKeys.v22621, maskMove228), (EN.Certificate.SharedKeys.v30376,
       maskMove748)]⟩,
     ⟨(blockIndex 25), (blockIndex 144), mark25, mark144, template143, [
       (EN.Certificate.SharedKeys.v22623, maskMove228), (EN.Certificate.SharedKeys.v30377,
       maskMove748)]⟩,
     ⟨(blockIndex 25), (blockIndex 145), mark25, mark145, template143, [
       (EN.Certificate.SharedKeys.v22622, maskMove228), (EN.Certificate.SharedKeys.v30368,
       maskMove750)]⟩,
     ⟨(blockIndex 25), (blockIndex 146), mark25, mark146, template143, [
       (EN.Certificate.SharedKeys.v22624, maskMove228), (EN.Certificate.SharedKeys.v30378,
       maskMove748)]⟩,
     ⟨(blockIndex 25), (blockIndex 147), mark25, mark147, template143, [
       (EN.Certificate.SharedKeys.v22625, maskMove228), (EN.Certificate.SharedKeys.v30379,
       maskMove748)]⟩,
     ⟨(blockIndex 25), (blockIndex 148), mark25, mark148, template143, [
       (EN.Certificate.SharedKeys.v22627, maskMove228), (EN.Certificate.SharedKeys.v30381,
       maskMove748)]⟩,
     ⟨(blockIndex 25), (blockIndex 149), mark25, mark149, template143, [
       (EN.Certificate.SharedKeys.v22628, maskMove228), (EN.Certificate.SharedKeys.v30378,
       maskMove750)]⟩,
     ⟨(blockIndex 25), (blockIndex 150), mark25, mark150, template143, [
       (EN.Certificate.SharedKeys.v22629, maskMove228), (EN.Certificate.SharedKeys.v30379,
       maskMove750)]⟩,
     ⟨(blockIndex 25), (blockIndex 151), mark25, mark151, template144, [
       (EN.Certificate.SharedKeys.v22616, maskMove243), (EN.Certificate.SharedKeys.v30777,
       maskMove758)]⟩,
     ⟨(blockIndex 25), (blockIndex 152), mark25, mark152, template144, [
       (EN.Certificate.SharedKeys.v22641, maskMove243), (EN.Certificate.SharedKeys.v30785,
       maskMove758)]⟩,
     ⟨(blockIndex 25), (blockIndex 153), mark25, mark153, template144, [
       (EN.Certificate.SharedKeys.v22642, maskMove243), (EN.Certificate.SharedKeys.v30786,
       maskMove758)]⟩,
     ⟨(blockIndex 25), (blockIndex 154), mark25, mark154, template144, [
       (EN.Certificate.SharedKeys.v22643, maskMove243), (EN.Certificate.SharedKeys.v30787,
       maskMove758)]⟩,
     ⟨(blockIndex 25), (blockIndex 155), mark25, mark155, template144, [
       (EN.Certificate.SharedKeys.v22624, maskMove243), (EN.Certificate.SharedKeys.v30789,
       maskMove758)]⟩,
     ⟨(blockIndex 25), (blockIndex 156), mark25, mark156, template144, [
       (EN.Certificate.SharedKeys.v22625, maskMove244), (EN.Certificate.SharedKeys.v30790,
       maskMove758)]⟩,
     ⟨(blockIndex 25), (blockIndex 157), mark25, mark157, template144, [
       (EN.Certificate.SharedKeys.v22632, maskMove243), (EN.Certificate.SharedKeys.v30788,
       maskMove758)]⟩,
     ⟨(blockIndex 25), (blockIndex 158), mark25, mark158, template144, [
       (EN.Certificate.SharedKeys.v22644, maskMove243), (EN.Certificate.SharedKeys.v30795,
       maskMove758)]⟩] (by checked_rfl)

end Representatives2400

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives2432


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 159), mark25, mark159, template144, [
      (EN.Certificate.SharedKeys.v22645, maskMove243), (EN.Certificate.SharedKeys.v30792,
      maskMove758)]⟩,
     ⟨(blockIndex 25), (blockIndex 160), mark25, mark160, template144, [
       (EN.Certificate.SharedKeys.v22646, maskMove243), (EN.Certificate.SharedKeys.v30793,
       maskMove758)]⟩,
     ⟨(blockIndex 25), (blockIndex 161), mark25, mark161, template145, [
       (EN.Certificate.SharedKeys.v23183, maskMove247), (EN.Certificate.SharedKeys.v30829,
       maskMove762)]⟩,
     ⟨(blockIndex 25), (blockIndex 162), mark25, mark162, template145, [
       (EN.Certificate.SharedKeys.v23186, maskMove247), (EN.Certificate.SharedKeys.v30837,
       maskMove762)]⟩,
     ⟨(blockIndex 25), (blockIndex 163), mark25, mark163, template145, [
       (EN.Certificate.SharedKeys.v23187, maskMove247), (EN.Certificate.SharedKeys.v30838,
       maskMove762)]⟩,
     ⟨(blockIndex 25), (blockIndex 164), mark25, mark164, template145, [
       (EN.Certificate.SharedKeys.v23188, maskMove247), (EN.Certificate.SharedKeys.v30839,
       maskMove762)]⟩,
     ⟨(blockIndex 25), (blockIndex 165), mark25, mark165, template145, [
       (EN.Certificate.SharedKeys.v23187, maskMove248), (EN.Certificate.SharedKeys.v30829,
       maskMove764)]⟩,
     ⟨(blockIndex 25), (blockIndex 166), mark25, mark166, template145, [
       (EN.Certificate.SharedKeys.v23189, maskMove247), (EN.Certificate.SharedKeys.v30841,
       maskMove762)]⟩,
     ⟨(blockIndex 25), (blockIndex 167), mark25, mark167, template145, [
       (EN.Certificate.SharedKeys.v23190, maskMove247), (EN.Certificate.SharedKeys.v30842,
       maskMove762)]⟩,
     ⟨(blockIndex 25), (blockIndex 168), mark25, mark168, template145, [
       (EN.Certificate.SharedKeys.v23190, maskMove248), (EN.Certificate.SharedKeys.v30840,
       maskMove762)]⟩,
     ⟨(blockIndex 25), (blockIndex 169), mark25, mark169, template145, [
       (EN.Certificate.SharedKeys.v23192, maskMove247), (EN.Certificate.SharedKeys.v30844,
       maskMove762)]⟩,
     ⟨(blockIndex 25), (blockIndex 170), mark25, mark170, template145, [
       (EN.Certificate.SharedKeys.v23192, maskMove248), (EN.Certificate.SharedKeys.v30841,
       maskMove764)]⟩,
     ⟨(blockIndex 25), (blockIndex 171), mark25, mark171, template145, [
       (EN.Certificate.SharedKeys.v23193, maskMove247), (EN.Certificate.SharedKeys.v30842,
       maskMove764)]⟩,
     ⟨(blockIndex 25), (blockIndex 172), mark25, mark172, template146, [
       (EN.Certificate.SharedKeys.v05889, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 173), mark25, mark173, template147, [
       (EN.Certificate.SharedKeys.v21963, maskMove289), (EN.Certificate.SharedKeys.v31636,
       maskMove823)]⟩,
     ⟨(blockIndex 25), (blockIndex 174), mark25, mark174, template146, [
       (EN.Certificate.SharedKeys.v05906, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 175), mark25, mark175, template147, [
       (EN.Certificate.SharedKeys.v21985, maskMove289), (EN.Certificate.SharedKeys.v31639,
       maskMove823)]⟩,
     ⟨(blockIndex 25), (blockIndex 176), mark25, mark176, template146, [
       (EN.Certificate.SharedKeys.v05913, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 177), mark25, mark177, template147, [
       (EN.Certificate.SharedKeys.v21986, maskMove289), (EN.Certificate.SharedKeys.v31640,
       maskMove823)]⟩,
     ⟨(blockIndex 25), (blockIndex 178), mark25, mark178, template146, [
       (EN.Certificate.SharedKeys.v05919, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 179), mark25, mark179, template147, [
       (EN.Certificate.SharedKeys.v21980, maskMove289), (EN.Certificate.SharedKeys.v31641,
       maskMove823)]⟩,
     ⟨(blockIndex 25), (blockIndex 180), mark25, mark180, template146, [
       (EN.Certificate.SharedKeys.v05926, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 181), mark25, mark181, template147, [
       (EN.Certificate.SharedKeys.v21970, maskMove289), (EN.Certificate.SharedKeys.v31642,
       maskMove823)]⟩,
     ⟨(blockIndex 25), (blockIndex 182), mark25, mark182, template146, [
       (EN.Certificate.SharedKeys.v05931, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 183), mark25, mark183, template147, [
       (EN.Certificate.SharedKeys.v21971, maskMove290), (EN.Certificate.SharedKeys.v31643,
       maskMove823)]⟩,
     ⟨(blockIndex 25), (blockIndex 184), mark25, mark184, template146, [
       (EN.Certificate.SharedKeys.v05942, maskMove17)]⟩,
     ⟨(blockIndex 25), (blockIndex 185), mark25, mark185, template147, [
       (EN.Certificate.SharedKeys.v21987, maskMove289), (EN.Certificate.SharedKeys.v31645,
       maskMove823)]⟩,
     ⟨(blockIndex 25), (blockIndex 186), mark25, mark186, template147, [
       (EN.Certificate.SharedKeys.v21983, maskMove289), (EN.Certificate.SharedKeys.v31632,
       maskMove825)]⟩,
     ⟨(blockIndex 25), (blockIndex 187), mark25, mark187, template148, [
       (EN.Certificate.SharedKeys.v24297, maskMove293), (EN.Certificate.SharedKeys.v31675,
       maskMove828)]⟩,
     ⟨(blockIndex 25), (blockIndex 188), mark25, mark188, template148, [
       (EN.Certificate.SharedKeys.v24318, maskMove293), (EN.Certificate.SharedKeys.v31680,
       maskMove828)]⟩,
     ⟨(blockIndex 25), (blockIndex 189), mark25, mark189, template148, [
       (EN.Certificate.SharedKeys.v24319, maskMove293), (EN.Certificate.SharedKeys.v31681,
       maskMove828)]⟩,
     ⟨(blockIndex 25), (blockIndex 190), mark25, mark190, template148, [
       (EN.Certificate.SharedKeys.v24314, maskMove293), (EN.Certificate.SharedKeys.v31682,
       maskMove828)]⟩] (by checked_rfl)

end Representatives2432

namespace Representatives2464


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 191), mark25, mark191, template148, [
      (EN.Certificate.SharedKeys.v24314, maskMove294), (EN.Certificate.SharedKeys.v31654,
      maskMove828)]⟩,
     ⟨(blockIndex 25), (blockIndex 192), mark25, mark192, template148, [
       (EN.Certificate.SharedKeys.v24304, maskMove293), (EN.Certificate.SharedKeys.v31683,
       maskMove828)]⟩,
     ⟨(blockIndex 25), (blockIndex 193), mark25, mark193, template148, [
       (EN.Certificate.SharedKeys.v24305, maskMove295), (EN.Certificate.SharedKeys.v31684,
       maskMove828)]⟩,
     ⟨(blockIndex 25), (blockIndex 194), mark25, mark194, template148, [
       (EN.Certificate.SharedKeys.v24321, maskMove293), (EN.Certificate.SharedKeys.v31686,
       maskMove828)]⟩,
     ⟨(blockIndex 25), (blockIndex 195), mark25, mark195, template148, [
       (EN.Certificate.SharedKeys.v24320, maskMove293), (EN.Certificate.SharedKeys.v31669,
       maskMove828)]⟩,
     ⟨(blockIndex 25), (blockIndex 196), mark25, mark196, template149, [
       (EN.Certificate.SharedKeys.v22402, maskMove303), (EN.Certificate.SharedKeys.v31677,
       maskMove838)]⟩,
     ⟨(blockIndex 25), (blockIndex 197), mark25, mark197, template149, [
       (EN.Certificate.SharedKeys.v22431, maskMove303), (EN.Certificate.SharedKeys.v31691,
       maskMove838)]⟩,
     ⟨(blockIndex 25), (blockIndex 198), mark25, mark198, template149, [
       (EN.Certificate.SharedKeys.v22432, maskMove303), (EN.Certificate.SharedKeys.v31692,
       maskMove838)]⟩,
     ⟨(blockIndex 25), (blockIndex 199), mark25, mark199, template149, [
       (EN.Certificate.SharedKeys.v22426, maskMove303), (EN.Certificate.SharedKeys.v31693,
       maskMove838)]⟩,
     ⟨(blockIndex 25), (blockIndex 200), mark25, mark200, template149, [
       (EN.Certificate.SharedKeys.v22410, maskMove303), (EN.Certificate.SharedKeys.v31683,
       maskMove838)]⟩,
     ⟨(blockIndex 25), (blockIndex 201), mark25, mark201, template149, [
       (EN.Certificate.SharedKeys.v22411, maskMove304), (EN.Certificate.SharedKeys.v31684,
       maskMove839)]⟩,
     ⟨(blockIndex 25), (blockIndex 202), mark25, mark202, template149, [
       (EN.Certificate.SharedKeys.v22417, maskMove303), (EN.Certificate.SharedKeys.v31656,
       maskMove838)]⟩,
     ⟨(blockIndex 25), (blockIndex 203), mark25, mark203, template149, [
       (EN.Certificate.SharedKeys.v22433, maskMove303), (EN.Certificate.SharedKeys.v31694,
       maskMove838)]⟩,
     ⟨(blockIndex 25), (blockIndex 204), mark25, mark204, template149, [
       (EN.Certificate.SharedKeys.v22429, maskMove303), (EN.Certificate.SharedKeys.v31664,
       maskMove838)]⟩,
     ⟨(blockIndex 25), (blockIndex 205), mark25, mark205, template150, [
       (EN.Certificate.SharedKeys.v24369, maskMove308), (EN.Certificate.SharedKeys.v31717,
       maskMove842)]⟩,
     ⟨(blockIndex 25), (blockIndex 206), mark25, mark206, template150, [
       (EN.Certificate.SharedKeys.v24401, maskMove308), (EN.Certificate.SharedKeys.v31720,
       maskMove842)]⟩,
     ⟨(blockIndex 25), (blockIndex 207), mark25, mark207, template150, [
       (EN.Certificate.SharedKeys.v24402, maskMove308), (EN.Certificate.SharedKeys.v31721,
       maskMove842)]⟩,
     ⟨(blockIndex 25), (blockIndex 208), mark25, mark208, template150, [
       (EN.Certificate.SharedKeys.v24403, maskMove308), (EN.Certificate.SharedKeys.v31722,
       maskMove842)]⟩,
     ⟨(blockIndex 25), (blockIndex 209), mark25, mark209, template150, [
       (EN.Certificate.SharedKeys.v24397, maskMove308), (EN.Certificate.SharedKeys.v31703,
       maskMove842)]⟩,
     ⟨(blockIndex 25), (blockIndex 210), mark25, mark210, template150, [
       (EN.Certificate.SharedKeys.v24385, maskMove308), (EN.Certificate.SharedKeys.v31723,
       maskMove842)]⟩,
     ⟨(blockIndex 25), (blockIndex 211), mark25, mark211, template150, [
       (EN.Certificate.SharedKeys.v24386, maskMove309), (EN.Certificate.SharedKeys.v31724,
       maskMove842)]⟩,
     ⟨(blockIndex 25), (blockIndex 212), mark25, mark212, template150, [
       (EN.Certificate.SharedKeys.v24377, maskMove308), (EN.Certificate.SharedKeys.v31705,
       maskMove844)]⟩,
     ⟨(blockIndex 25), (blockIndex 213), mark25, mark213, template150, [
       (EN.Certificate.SharedKeys.v24405, maskMove308), (EN.Certificate.SharedKeys.v31726,
       maskMove842)]⟩,
     ⟨(blockIndex 25), (blockIndex 214), mark25, mark214, template150, [
       (EN.Certificate.SharedKeys.v24404, maskMove308), (EN.Certificate.SharedKeys.v31713,
       maskMove844)]⟩,
     ⟨(blockIndex 25), (blockIndex 215), mark25, mark215, template151, [
       (EN.Certificate.SharedKeys.v26031, maskMove337), (EN.Certificate.SharedKeys.v31749,
       maskMove861)]⟩,
     ⟨(blockIndex 25), (blockIndex 216), mark25, mark216, template151, [
       (EN.Certificate.SharedKeys.v26048, maskMove337), (EN.Certificate.SharedKeys.v31753,
       maskMove861)]⟩,
     ⟨(blockIndex 25), (blockIndex 217), mark25, mark217, template151, [
       (EN.Certificate.SharedKeys.v26050, maskMove337), (EN.Certificate.SharedKeys.v31754,
       maskMove861)]⟩,
     ⟨(blockIndex 25), (blockIndex 218), mark25, mark218, template151, [
       (EN.Certificate.SharedKeys.v26049, maskMove337), (EN.Certificate.SharedKeys.v31755,
       maskMove861)]⟩,
     ⟨(blockIndex 25), (blockIndex 219), mark25, mark219, template151, [
       (EN.Certificate.SharedKeys.v26031, maskMove338), (EN.Certificate.SharedKeys.v31756,
       maskMove861)]⟩,
     ⟨(blockIndex 25), (blockIndex 220), mark25, mark220, template151, [
       (EN.Certificate.SharedKeys.v26039, maskMove337), (EN.Certificate.SharedKeys.v31757,
       maskMove861)]⟩,
     ⟨(blockIndex 25), (blockIndex 221), mark25, mark221, template151, [
       (EN.Certificate.SharedKeys.v26050, maskMove338), (EN.Certificate.SharedKeys.v31759,
       maskMove861)]⟩,
     ⟨(blockIndex 25), (blockIndex 222), mark25, mark222, template151, [
       (EN.Certificate.SharedKeys.v26049, maskMove338), (EN.Certificate.SharedKeys.v31734,
       maskMove861)]⟩] (by checked_rfl)

end Representatives2464

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives2496


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 223), mark25, mark223, template151, [
      (EN.Certificate.SharedKeys.v26051, maskMove337), (EN.Certificate.SharedKeys.v31744,
      maskMove862)]⟩,
     ⟨(blockIndex 25), (blockIndex 224), mark25, mark224, template152, [
       (EN.Certificate.SharedKeys.v26778, maskMove340), (EN.Certificate.SharedKeys.v31812,
       maskMove864)]⟩,
     ⟨(blockIndex 25), (blockIndex 225), mark25, mark225, template152, [
       (EN.Certificate.SharedKeys.v26818, maskMove340), (EN.Certificate.SharedKeys.v31819,
       maskMove864)]⟩,
     ⟨(blockIndex 25), (blockIndex 226), mark25, mark226, template152, [
       (EN.Certificate.SharedKeys.v26819, maskMove340), (EN.Certificate.SharedKeys.v31820,
       maskMove864)]⟩,
     ⟨(blockIndex 25), (blockIndex 227), mark25, mark227, template152, [
       (EN.Certificate.SharedKeys.v26820, maskMove340), (EN.Certificate.SharedKeys.v31821,
       maskMove864)]⟩,
     ⟨(blockIndex 25), (blockIndex 228), mark25, mark228, template152, [
       (EN.Certificate.SharedKeys.v26812, maskMove340), (EN.Certificate.SharedKeys.v31774,
       maskMove864)]⟩,
     ⟨(blockIndex 25), (blockIndex 229), mark25, mark229, template152, [
       (EN.Certificate.SharedKeys.v26788, maskMove340), (EN.Certificate.SharedKeys.v31822,
       maskMove864)]⟩,
     ⟨(blockIndex 25), (blockIndex 230), mark25, mark230, template152, [
       (EN.Certificate.SharedKeys.v26797, maskMove340), (EN.Certificate.SharedKeys.v31823,
       maskMove864)]⟩,
     ⟨(blockIndex 25), (blockIndex 231), mark25, mark231, template152, [
       (EN.Certificate.SharedKeys.v26823, maskMove340), (EN.Certificate.SharedKeys.v31825,
       maskMove864)]⟩,
     ⟨(blockIndex 25), (blockIndex 232), mark25, mark232, template152, [
       (EN.Certificate.SharedKeys.v26821, maskMove340), (EN.Certificate.SharedKeys.v31785,
       maskMove864)]⟩,
     ⟨(blockIndex 25), (blockIndex 233), mark25, mark233, template152, [
       (EN.Certificate.SharedKeys.v26822, maskMove340), (EN.Certificate.SharedKeys.v31804,
       maskMove864)]⟩,
     ⟨(blockIndex 25), (blockIndex 234), mark25, mark234, template153, [
       (EN.Certificate.SharedKeys.v26221, maskMove344), (EN.Certificate.SharedKeys.v31815,
       maskMove870)]⟩,
     ⟨(blockIndex 25), (blockIndex 235), mark25, mark235, template153, [
       (EN.Certificate.SharedKeys.v26261, maskMove344), (EN.Certificate.SharedKeys.v31837,
       maskMove870)]⟩,
     ⟨(blockIndex 25), (blockIndex 236), mark25, mark236, template153, [
       (EN.Certificate.SharedKeys.v26263, maskMove344), (EN.Certificate.SharedKeys.v31838,
       maskMove870)]⟩,
     ⟨(blockIndex 25), (blockIndex 237), mark25, mark237, template153, [
       (EN.Certificate.SharedKeys.v26262, maskMove344), (EN.Certificate.SharedKeys.v31839,
       maskMove870)]⟩,
     ⟨(blockIndex 25), (blockIndex 238), mark25, mark238, template153, [
       (EN.Certificate.SharedKeys.v26231, maskMove344), (EN.Certificate.SharedKeys.v31822,
       maskMove870)]⟩,
     ⟨(blockIndex 25), (blockIndex 239), mark25, mark239, template153, [
       (EN.Certificate.SharedKeys.v26248, maskMove344), (EN.Certificate.SharedKeys.v31828,
       maskMove870)]⟩,
     ⟨(blockIndex 25), (blockIndex 240), mark25, mark240, template153, [
       (EN.Certificate.SharedKeys.v26240, maskMove344), (EN.Certificate.SharedKeys.v31777,
       maskMove870)]⟩,
     ⟨(blockIndex 25), (blockIndex 241), mark25, mark241, template153, [
       (EN.Certificate.SharedKeys.v26265, maskMove344), (EN.Certificate.SharedKeys.v31840,
       maskMove870)]⟩,
     ⟨(blockIndex 25), (blockIndex 242), mark25, mark242, template153, [
       (EN.Certificate.SharedKeys.v26264, maskMove344), (EN.Certificate.SharedKeys.v31788,
       maskMove870)]⟩,
     ⟨(blockIndex 25), (blockIndex 243), mark25, mark243, template153, [
       (EN.Certificate.SharedKeys.v26266, maskMove344), (EN.Certificate.SharedKeys.v31798,
       maskMove870)]⟩,
     ⟨(blockIndex 25), (blockIndex 244), mark25, mark244, template154, [
       (EN.Certificate.SharedKeys.v26911, maskMove346), (EN.Certificate.SharedKeys.v31878,
       maskMove872)]⟩,
     ⟨(blockIndex 25), (blockIndex 245), mark25, mark245, template154, [
       (EN.Certificate.SharedKeys.v26962, maskMove346), (EN.Certificate.SharedKeys.v31882,
       maskMove872)]⟩,
     ⟨(blockIndex 25), (blockIndex 246), mark25, mark246, template154, [
       (EN.Certificate.SharedKeys.v26963, maskMove346), (EN.Certificate.SharedKeys.v31883,
       maskMove872)]⟩,
     ⟨(blockIndex 25), (blockIndex 247), mark25, mark247, template154, [
       (EN.Certificate.SharedKeys.v26964, maskMove346), (EN.Certificate.SharedKeys.v31884,
       maskMove872)]⟩,
     ⟨(blockIndex 25), (blockIndex 248), mark25, mark248, template154, [
       (EN.Certificate.SharedKeys.v26956, maskMove346), (EN.Certificate.SharedKeys.v31853,
       maskMove872)]⟩,
     ⟨(blockIndex 25), (blockIndex 249), mark25, mark249, template154, [
       (EN.Certificate.SharedKeys.v26932, maskMove346), (EN.Certificate.SharedKeys.v31885,
       maskMove872)]⟩,
     ⟨(blockIndex 25), (blockIndex 250), mark25, mark250, template154, [
       (EN.Certificate.SharedKeys.v26941, maskMove346), (EN.Certificate.SharedKeys.v31886,
       maskMove872)]⟩,
     ⟨(blockIndex 25), (blockIndex 251), mark25, mark251, template154, [
       (EN.Certificate.SharedKeys.v26922, maskMove346), (EN.Certificate.SharedKeys.v31856,
       maskMove873)]⟩,
     ⟨(blockIndex 25), (blockIndex 252), mark25, mark252, template154, [
       (EN.Certificate.SharedKeys.v26967, maskMove346), (EN.Certificate.SharedKeys.v31888,
       maskMove872)]⟩,
     ⟨(blockIndex 25), (blockIndex 253), mark25, mark253, template154, [
       (EN.Certificate.SharedKeys.v26965, maskMove346), (EN.Certificate.SharedKeys.v31863,
       maskMove872)]⟩,
     ⟨(blockIndex 25), (blockIndex 254), mark25, mark254, template154, [
       (EN.Certificate.SharedKeys.v26966, maskMove346), (EN.Certificate.SharedKeys.v31873,
       maskMove873)]⟩] (by checked_rfl)

end Representatives2496

namespace Representatives2528


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 255), mark25, mark255, template173, [
      (EN.Certificate.SharedKeys.v26033, maskMove429), (EN.Certificate.SharedKeys.v31750,
      maskMove943)]⟩,
     ⟨(blockIndex 25), (blockIndex 256), mark25, mark256, template173, [
       (EN.Certificate.SharedKeys.v26057, maskMove429), (EN.Certificate.SharedKeys.v31760,
       maskMove943)]⟩,
     ⟨(blockIndex 25), (blockIndex 257), mark25, mark257, template173, [
       (EN.Certificate.SharedKeys.v26050, maskMove429), (EN.Certificate.SharedKeys.v31754,
       maskMove943)]⟩,
     ⟨(blockIndex 25), (blockIndex 258), mark25, mark258, template173, [
       (EN.Certificate.SharedKeys.v26053, maskMove429), (EN.Certificate.SharedKeys.v31761,
       maskMove943)]⟩,
     ⟨(blockIndex 25), (blockIndex 259), mark25, mark259, template173, [
       (EN.Certificate.SharedKeys.v26041, maskMove429), (EN.Certificate.SharedKeys.v31762,
       maskMove943)]⟩,
     ⟨(blockIndex 25), (blockIndex 260), mark25, mark260, template173, [
       (EN.Certificate.SharedKeys.v26035, maskMove430), (EN.Certificate.SharedKeys.v31757,
       maskMove944)]⟩,
     ⟨(blockIndex 25), (blockIndex 261), mark25, mark261, template173, [
       (EN.Certificate.SharedKeys.v26058, maskMove429), (EN.Certificate.SharedKeys.v31764,
       maskMove943)]⟩,
     ⟨(blockIndex 25), (blockIndex 262), mark25, mark262, template173, [
       (EN.Certificate.SharedKeys.v26055, maskMove430), (EN.Certificate.SharedKeys.v31735,
       maskMove943)]⟩,
     ⟨(blockIndex 25), (blockIndex 263), mark25, mark263, template173, [
       (EN.Certificate.SharedKeys.v26059, maskMove429), (EN.Certificate.SharedKeys.v31745,
       maskMove944)]⟩,
     ⟨(blockIndex 25), (blockIndex 264), mark25, mark264, template174, [
       (EN.Certificate.SharedKeys.v26779, maskMove432), (EN.Certificate.SharedKeys.v31813,
       maskMove946)]⟩,
     ⟨(blockIndex 25), (blockIndex 265), mark25, mark265, template174, [
       (EN.Certificate.SharedKeys.v26824, maskMove432), (EN.Certificate.SharedKeys.v31826,
       maskMove946)]⟩,
     ⟨(blockIndex 25), (blockIndex 266), mark25, mark266, template174, [
       (EN.Certificate.SharedKeys.v26819, maskMove432), (EN.Certificate.SharedKeys.v31820,
       maskMove946)]⟩,
     ⟨(blockIndex 25), (blockIndex 267), mark25, mark267, template174, [
       (EN.Certificate.SharedKeys.v26825, maskMove432), (EN.Certificate.SharedKeys.v31827,
       maskMove946)]⟩,
     ⟨(blockIndex 25), (blockIndex 268), mark25, mark268, template174, [
       (EN.Certificate.SharedKeys.v26813, maskMove432), (EN.Certificate.SharedKeys.v31775,
       maskMove946)]⟩,
     ⟨(blockIndex 25), (blockIndex 269), mark25, mark269, template174, [
       (EN.Certificate.SharedKeys.v26798, maskMove432), (EN.Certificate.SharedKeys.v31829,
       maskMove946)]⟩,
     ⟨(blockIndex 25), (blockIndex 270), mark25, mark270, template174, [
       (EN.Certificate.SharedKeys.v26789, maskMove432), (EN.Certificate.SharedKeys.v31828,
       maskMove946)]⟩,
     ⟨(blockIndex 25), (blockIndex 271), mark25, mark271, template174, [
       (EN.Certificate.SharedKeys.v26828, maskMove432), (EN.Certificate.SharedKeys.v31831,
       maskMove946)]⟩,
     ⟨(blockIndex 25), (blockIndex 272), mark25, mark272, template174, [
       (EN.Certificate.SharedKeys.v26826, maskMove432), (EN.Certificate.SharedKeys.v31786,
       maskMove946)]⟩,
     ⟨(blockIndex 25), (blockIndex 273), mark25, mark273, template174, [
       (EN.Certificate.SharedKeys.v26827, maskMove432), (EN.Certificate.SharedKeys.v31805,
       maskMove946)]⟩,
     ⟨(blockIndex 25), (blockIndex 274), mark25, mark274, template175, [
       (EN.Certificate.SharedKeys.v26223, maskMove438), (EN.Certificate.SharedKeys.v31816,
       maskMove952)]⟩,
     ⟨(blockIndex 25), (blockIndex 275), mark25, mark275, template175, [
       (EN.Certificate.SharedKeys.v26272, maskMove438), (EN.Certificate.SharedKeys.v31841,
       maskMove952)]⟩,
     ⟨(blockIndex 25), (blockIndex 276), mark25, mark276, template175, [
       (EN.Certificate.SharedKeys.v26263, maskMove438), (EN.Certificate.SharedKeys.v31838,
       maskMove952)]⟩,
     ⟨(blockIndex 25), (blockIndex 277), mark25, mark277, template175, [
       (EN.Certificate.SharedKeys.v26268, maskMove438), (EN.Certificate.SharedKeys.v31842,
       maskMove952)]⟩,
     ⟨(blockIndex 25), (blockIndex 278), mark25, mark278, template175, [
       (EN.Certificate.SharedKeys.v26250, maskMove438), (EN.Certificate.SharedKeys.v31829,
       maskMove952)]⟩,
     ⟨(blockIndex 25), (blockIndex 279), mark25, mark279, template175, [
       (EN.Certificate.SharedKeys.v26233, maskMove438), (EN.Certificate.SharedKeys.v31823,
       maskMove952)]⟩,
     ⟨(blockIndex 25), (blockIndex 280), mark25, mark280, template175, [
       (EN.Certificate.SharedKeys.v26242, maskMove438), (EN.Certificate.SharedKeys.v31778,
       maskMove952)]⟩,
     ⟨(blockIndex 25), (blockIndex 281), mark25, mark281, template175, [
       (EN.Certificate.SharedKeys.v26274, maskMove438), (EN.Certificate.SharedKeys.v31843,
       maskMove952)]⟩,
     ⟨(blockIndex 25), (blockIndex 282), mark25, mark282, template175, [
       (EN.Certificate.SharedKeys.v26273, maskMove438), (EN.Certificate.SharedKeys.v31789,
       maskMove952)]⟩,
     ⟨(blockIndex 25), (blockIndex 283), mark25, mark283, template175, [
       (EN.Certificate.SharedKeys.v26275, maskMove438), (EN.Certificate.SharedKeys.v31799,
       maskMove952)]⟩,
     ⟨(blockIndex 25), (blockIndex 284), mark25, mark284, template176, [
       (EN.Certificate.SharedKeys.v26912, maskMove440), (EN.Certificate.SharedKeys.v31879,
       maskMove954)]⟩,
     ⟨(blockIndex 25), (blockIndex 285), mark25, mark285, template176, [
       (EN.Certificate.SharedKeys.v26968, maskMove440), (EN.Certificate.SharedKeys.v31889,
       maskMove954)]⟩,
     ⟨(blockIndex 25), (blockIndex 286), mark25, mark286, template176, [
       (EN.Certificate.SharedKeys.v26963, maskMove440), (EN.Certificate.SharedKeys.v31883,
       maskMove954)]⟩] (by checked_rfl)

end Representatives2528

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives2560


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 287), mark25, mark287, template176, [
      (EN.Certificate.SharedKeys.v26969, maskMove440), (EN.Certificate.SharedKeys.v31890,
      maskMove954)]⟩,
     ⟨(blockIndex 25), (blockIndex 288), mark25, mark288, template176, [
       (EN.Certificate.SharedKeys.v26957, maskMove440), (EN.Certificate.SharedKeys.v31854,
       maskMove954)]⟩,
     ⟨(blockIndex 25), (blockIndex 289), mark25, mark289, template176, [
       (EN.Certificate.SharedKeys.v26942, maskMove440), (EN.Certificate.SharedKeys.v31891,
       maskMove954)]⟩,
     ⟨(blockIndex 25), (blockIndex 290), mark25, mark290, template176, [
       (EN.Certificate.SharedKeys.v26933, maskMove440), (EN.Certificate.SharedKeys.v31886,
       maskMove955)]⟩,
     ⟨(blockIndex 25), (blockIndex 291), mark25, mark291, template176, [
       (EN.Certificate.SharedKeys.v26923, maskMove440), (EN.Certificate.SharedKeys.v31857,
       maskMove955)]⟩,
     ⟨(blockIndex 25), (blockIndex 292), mark25, mark292, template176, [
       (EN.Certificate.SharedKeys.v26972, maskMove440), (EN.Certificate.SharedKeys.v31893,
       maskMove954)]⟩,
     ⟨(blockIndex 25), (blockIndex 293), mark25, mark293, template176, [
       (EN.Certificate.SharedKeys.v26970, maskMove440), (EN.Certificate.SharedKeys.v31864,
       maskMove954)]⟩,
     ⟨(blockIndex 25), (blockIndex 294), mark25, mark294, template176, [
       (EN.Certificate.SharedKeys.v26971, maskMove440), (EN.Certificate.SharedKeys.v31874,
       maskMove955)]⟩,
     ⟨(blockIndex 25), (blockIndex 295), mark25, mark295, template155, [
       (EN.Certificate.SharedKeys.v30327, maskMove459), (EN.Certificate.SharedKeys.v31915,
       maskMove977)]⟩,
     ⟨(blockIndex 25), (blockIndex 296), mark25, mark296, template155, [
       (EN.Certificate.SharedKeys.v30348, maskMove459), (EN.Certificate.SharedKeys.v31918,
       maskMove977)]⟩,
     ⟨(blockIndex 25), (blockIndex 297), mark25, mark297, template155, [
       (EN.Certificate.SharedKeys.v30349, maskMove459), (EN.Certificate.SharedKeys.v31919,
       maskMove977)]⟩,
     ⟨(blockIndex 25), (blockIndex 298), mark25, mark298, template155, [
       (EN.Certificate.SharedKeys.v30350, maskMove459), (EN.Certificate.SharedKeys.v31920,
       maskMove977)]⟩,
     ⟨(blockIndex 25), (blockIndex 299), mark25, mark299, template155, [
       (EN.Certificate.SharedKeys.v30335, maskMove459), (EN.Certificate.SharedKeys.v31921,
       maskMove977)]⟩,
     ⟨(blockIndex 25), (blockIndex 300), mark25, mark300, template155, [
       (EN.Certificate.SharedKeys.v30336, maskMove460), (EN.Certificate.SharedKeys.v31922,
       maskMove977)]⟩,
     ⟨(blockIndex 25), (blockIndex 301), mark25, mark301, template155, [
       (EN.Certificate.SharedKeys.v30354, maskMove459), (EN.Certificate.SharedKeys.v31924,
       maskMove977)]⟩,
     ⟨(blockIndex 25), (blockIndex 302), mark25, mark302, template155, [
       (EN.Certificate.SharedKeys.v30351, maskMove459), (EN.Certificate.SharedKeys.v31902,
       maskMove977)]⟩,
     ⟨(blockIndex 25), (blockIndex 303), mark25, mark303, template155, [
       (EN.Certificate.SharedKeys.v30352, maskMove459), (EN.Certificate.SharedKeys.v31903,
       maskMove978)]⟩,
     ⟨(blockIndex 25), (blockIndex 304), mark25, mark304, template155, [
       (EN.Certificate.SharedKeys.v30353, maskMove459), (EN.Certificate.SharedKeys.v31911,
       maskMove979)]⟩,
     ⟨(blockIndex 25), (blockIndex 305), mark25, mark305, template156, [
       (EN.Certificate.SharedKeys.v30780, maskMove463), (EN.Certificate.SharedKeys.v31967,
       maskMove983)]⟩,
     ⟨(blockIndex 25), (blockIndex 306), mark25, mark306, template156, [
       (EN.Certificate.SharedKeys.v30809, maskMove463), (EN.Certificate.SharedKeys.v31972,
       maskMove983)]⟩,
     ⟨(blockIndex 25), (blockIndex 307), mark25, mark307, template156, [
       (EN.Certificate.SharedKeys.v30810, maskMove463), (EN.Certificate.SharedKeys.v31973,
       maskMove983)]⟩,
     ⟨(blockIndex 25), (blockIndex 308), mark25, mark308, template156, [
       (EN.Certificate.SharedKeys.v30811, maskMove463), (EN.Certificate.SharedKeys.v31974,
       maskMove983)]⟩,
     ⟨(blockIndex 25), (blockIndex 309), mark25, mark309, template156, [
       (EN.Certificate.SharedKeys.v30804, maskMove463), (EN.Certificate.SharedKeys.v31934,
       maskMove983)]⟩,
     ⟨(blockIndex 25), (blockIndex 310), mark25, mark310, template156, [
       (EN.Certificate.SharedKeys.v30789, maskMove463), (EN.Certificate.SharedKeys.v31975,
       maskMove983)]⟩,
     ⟨(blockIndex 25), (blockIndex 311), mark25, mark311, template156, [
       (EN.Certificate.SharedKeys.v30790, maskMove464), (EN.Certificate.SharedKeys.v31976,
       maskMove983)]⟩,
     ⟨(blockIndex 25), (blockIndex 312), mark25, mark312, template156, [
       (EN.Certificate.SharedKeys.v30815, maskMove463), (EN.Certificate.SharedKeys.v31978,
       maskMove983)]⟩,
     ⟨(blockIndex 25), (blockIndex 313), mark25, mark313, template156, [
       (EN.Certificate.SharedKeys.v30812, maskMove463), (EN.Certificate.SharedKeys.v31944,
       maskMove983)]⟩,
     ⟨(blockIndex 25), (blockIndex 314), mark25, mark314, template156, [
       (EN.Certificate.SharedKeys.v30813, maskMove463), (EN.Certificate.SharedKeys.v31945,
       maskMove984)]⟩,
     ⟨(blockIndex 25), (blockIndex 315), mark25, mark315, template156, [
       (EN.Certificate.SharedKeys.v30814, maskMove463), (EN.Certificate.SharedKeys.v31961,
       maskMove983)]⟩,
     ⟨(blockIndex 25), (blockIndex 316), mark25, mark316, template157, [
       (EN.Certificate.SharedKeys.v30370, maskMove472), (EN.Certificate.SharedKeys.v31969,
       maskMove999)]⟩,
     ⟨(blockIndex 25), (blockIndex 317), mark25, mark317, template157, [
       (EN.Certificate.SharedKeys.v30386, maskMove472), (EN.Certificate.SharedKeys.v31983,
       maskMove999)]⟩,
     ⟨(blockIndex 25), (blockIndex 318), mark25, mark318, template157, [
       (EN.Certificate.SharedKeys.v30387, maskMove472), (EN.Certificate.SharedKeys.v31984,
       maskMove999)]⟩] (by checked_rfl)

end Representatives2560

namespace Representatives2592


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 319), mark25, mark319, template157, [
      (EN.Certificate.SharedKeys.v30388, maskMove472), (EN.Certificate.SharedKeys.v31985,
      maskMove999)]⟩,
     ⟨(blockIndex 25), (blockIndex 320), mark25, mark320, template157, [
       (EN.Certificate.SharedKeys.v30378, maskMove472), (EN.Certificate.SharedKeys.v31975,
       maskMove999)]⟩,
     ⟨(blockIndex 25), (blockIndex 321), mark25, mark321, template157, [
       (EN.Certificate.SharedKeys.v30379, maskMove473), (EN.Certificate.SharedKeys.v31976,
       maskMove1000)]⟩,
     ⟨(blockIndex 25), (blockIndex 322), mark25, mark322, template157, [
       (EN.Certificate.SharedKeys.v30372, maskMove474), (EN.Certificate.SharedKeys.v31936,
       maskMove999)]⟩,
     ⟨(blockIndex 25), (blockIndex 323), mark25, mark323, template157, [
       (EN.Certificate.SharedKeys.v30392, maskMove472), (EN.Certificate.SharedKeys.v31986,
       maskMove999)]⟩,
     ⟨(blockIndex 25), (blockIndex 324), mark25, mark324, template157, [
       (EN.Certificate.SharedKeys.v30389, maskMove472), (EN.Certificate.SharedKeys.v31947,
       maskMove999)]⟩,
     ⟨(blockIndex 25), (blockIndex 325), mark25, mark325, template157, [
       (EN.Certificate.SharedKeys.v30390, maskMove472), (EN.Certificate.SharedKeys.v31948,
       maskMove1000)]⟩,
     ⟨(blockIndex 25), (blockIndex 326), mark25, mark326, template157, [
       (EN.Certificate.SharedKeys.v30391, maskMove472), (EN.Certificate.SharedKeys.v31956,
       maskMove999)]⟩,
     ⟨(blockIndex 25), (blockIndex 327), mark25, mark327, template158, [
       (EN.Certificate.SharedKeys.v30832, maskMove477), (EN.Certificate.SharedKeys.v32018,
       maskMove1005)]⟩,
     ⟨(blockIndex 25), (blockIndex 328), mark25, mark328, template158, [
       (EN.Certificate.SharedKeys.v30854, maskMove477), (EN.Certificate.SharedKeys.v32021,
       maskMove1005)]⟩,
     ⟨(blockIndex 25), (blockIndex 329), mark25, mark329, template158, [
       (EN.Certificate.SharedKeys.v30855, maskMove477), (EN.Certificate.SharedKeys.v32022,
       maskMove1005)]⟩,
     ⟨(blockIndex 25), (blockIndex 330), mark25, mark330, template158, [
       (EN.Certificate.SharedKeys.v30856, maskMove477), (EN.Certificate.SharedKeys.v32023,
       maskMove1005)]⟩,
     ⟨(blockIndex 25), (blockIndex 331), mark25, mark331, template158, [
       (EN.Certificate.SharedKeys.v30851, maskMove477), (EN.Certificate.SharedKeys.v31996,
       maskMove1005)]⟩,
     ⟨(blockIndex 25), (blockIndex 332), mark25, mark332, template158, [
       (EN.Certificate.SharedKeys.v30841, maskMove477), (EN.Certificate.SharedKeys.v32024,
       maskMove1005)]⟩,
     ⟨(blockIndex 25), (blockIndex 333), mark25, mark333, template158, [
       (EN.Certificate.SharedKeys.v30842, maskMove478), (EN.Certificate.SharedKeys.v32025,
       maskMove1005)]⟩,
     ⟨(blockIndex 25), (blockIndex 334), mark25, mark334, template158, [
       (EN.Certificate.SharedKeys.v30834, maskMove479), (EN.Certificate.SharedKeys.v31998,
       maskMove1007)]⟩,
     ⟨(blockIndex 25), (blockIndex 335), mark25, mark335, template158, [
       (EN.Certificate.SharedKeys.v30860, maskMove477), (EN.Certificate.SharedKeys.v32027,
       maskMove1005)]⟩,
     ⟨(blockIndex 25), (blockIndex 336), mark25, mark336, template158, [
       (EN.Certificate.SharedKeys.v30857, maskMove477), (EN.Certificate.SharedKeys.v32005,
       maskMove1005)]⟩,
     ⟨(blockIndex 25), (blockIndex 337), mark25, mark337, template158, [
       (EN.Certificate.SharedKeys.v30858, maskMove477), (EN.Certificate.SharedKeys.v32006,
       maskMove1006)]⟩,
     ⟨(blockIndex 25), (blockIndex 338), mark25, mark338, template158, [
       (EN.Certificate.SharedKeys.v30859, maskMove477), (EN.Certificate.SharedKeys.v32014,
       maskMove1007)]⟩,
     ⟨(blockIndex 28), (blockIndex 28), mark28, mark28, template109, [
       (EN.Certificate.SharedKeys.v02366, maskMove5)]⟩,
     ⟨(blockIndex 28), (blockIndex 29), mark28, mark29, template110, [
       (EN.Certificate.SharedKeys.v05952, maskMove17)]⟩,
     ⟨(blockIndex 28), (blockIndex 30), mark28, mark30, template109, [
       (EN.Certificate.SharedKeys.v02381, maskMove2)]⟩,
     ⟨(blockIndex 28), (blockIndex 31), mark28, mark31, template110, [
       (EN.Certificate.SharedKeys.v05940, maskMove19)]⟩,
     ⟨(blockIndex 28), (blockIndex 34), mark28, mark34, template110, [
       (EN.Certificate.SharedKeys.v05957, maskMove17)]⟩,
     ⟨(blockIndex 28), (blockIndex 35), mark28, mark35, template109, [
       (EN.Certificate.SharedKeys.v02377, maskMove5)]⟩,
     ⟨(blockIndex 28), (blockIndex 36), mark28, mark36, template110, [
       (EN.Certificate.SharedKeys.v05962, maskMove17)]⟩,
     ⟨(blockIndex 28), (blockIndex 37), mark28, mark37, template111, [
       (EN.Certificate.SharedKeys.v06834, maskMove21)]⟩,
     ⟨(blockIndex 28), (blockIndex 38), mark28, mark38, template111, [
       (EN.Certificate.SharedKeys.v06880, maskMove21)]⟩,
     ⟨(blockIndex 28), (blockIndex 40), mark28, mark40, template111, [
       (EN.Certificate.SharedKeys.v06945, maskMove21)]⟩,
     ⟨(blockIndex 28), (blockIndex 41), mark28, mark41, template111, [
       (EN.Certificate.SharedKeys.v06920, maskMove21)]⟩,
     ⟨(blockIndex 28), (blockIndex 42), mark28, mark42, template111, [
       (EN.Certificate.SharedKeys.v06952, maskMove21)]⟩] (by checked_rfl)

end Representatives2592

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives2624


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 44), mark28, mark44, template111, [
      (EN.Certificate.SharedKeys.v06958, maskMove21)]⟩,
     ⟨(blockIndex 28), (blockIndex 45), mark28, mark45, template111, [
       (EN.Certificate.SharedKeys.v06964, maskMove21)]⟩,
     ⟨(blockIndex 28), (blockIndex 52), mark28, mark52, template112, [
       (EN.Certificate.SharedKeys.v02367, maskMove3)]⟩,
     ⟨(blockIndex 28), (blockIndex 53), mark28, mark53, template113, [
       (EN.Certificate.SharedKeys.v05951, maskMove24)]⟩,
     ⟨(blockIndex 28), (blockIndex 54), mark28, mark54, template112, [
       (EN.Certificate.SharedKeys.v02382, maskMove0)]⟩,
     ⟨(blockIndex 28), (blockIndex 55), mark28, mark55, template113, [
       (EN.Certificate.SharedKeys.v05938, maskMove25)]⟩,
     ⟨(blockIndex 28), (blockIndex 56), mark28, mark56, template112, [
       (EN.Certificate.SharedKeys.v02380, maskMove3)]⟩,
     ⟨(blockIndex 28), (blockIndex 57), mark28, mark57, template113, [
       (EN.Certificate.SharedKeys.v05961, maskMove24)]⟩,
     ⟨(blockIndex 28), (blockIndex 58), mark28, mark58, template112, [
       (EN.Certificate.SharedKeys.v02380, maskMove5)]⟩,
     ⟨(blockIndex 28), (blockIndex 59), mark28, mark59, template113, [
       (EN.Certificate.SharedKeys.v05937, maskMove26)]⟩,
     ⟨(blockIndex 28), (blockIndex 60), mark28, mark60, template113, [
       (EN.Certificate.SharedKeys.v05956, maskMove24)]⟩,
     ⟨(blockIndex 28), (blockIndex 61), mark28, mark61, template114, [
       (EN.Certificate.SharedKeys.v06879, maskMove27)]⟩,
     ⟨(blockIndex 28), (blockIndex 62), mark28, mark62, template114, [
       (EN.Certificate.SharedKeys.v06833, maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 63), mark28, mark63, template114, [
       (EN.Certificate.SharedKeys.v06878, maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 64), mark28, mark64, template114, [
       (EN.Certificate.SharedKeys.v06944, maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 65), mark28, mark65, template114, [
       (EN.Certificate.SharedKeys.v06919, maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 66), mark28, mark66, template114, [
       (EN.Certificate.SharedKeys.v06951, maskMove27)]⟩,
     ⟨(blockIndex 28), (blockIndex 67), mark28, mark67, template114, [
       (EN.Certificate.SharedKeys.v06963, maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 68), mark28, mark68, template114, [
       (EN.Certificate.SharedKeys.v06950, maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 69), mark28, mark69, template114, [
       (EN.Certificate.SharedKeys.v06957, maskMove28)]⟩,
     ⟨(blockIndex 28), (blockIndex 70), mark28, mark70, template115, [
       (EN.Certificate.SharedKeys.v08933, maskMove29)]⟩,
     ⟨(blockIndex 28), (blockIndex 71), mark28, mark71, template115, [
       (EN.Certificate.SharedKeys.v08932, maskMove30)]⟩,
     ⟨(blockIndex 28), (blockIndex 72), mark28, mark72, template115, [
       (EN.Certificate.SharedKeys.v08980, maskMove30)]⟩,
     ⟨(blockIndex 28), (blockIndex 73), mark28, mark73, template115, [
       (EN.Certificate.SharedKeys.v09006, maskMove30)]⟩,
     ⟨(blockIndex 28), (blockIndex 74), mark28, mark74, template115, [
       (EN.Certificate.SharedKeys.v09012, maskMove30)]⟩,
     ⟨(blockIndex 28), (blockIndex 75), mark28, mark75, template115, [
       (EN.Certificate.SharedKeys.v09019, maskMove29)]⟩,
     ⟨(blockIndex 28), (blockIndex 76), mark28, mark76, template115, [
       (EN.Certificate.SharedKeys.v09026, maskMove29)]⟩,
     ⟨(blockIndex 28), (blockIndex 77), mark28, mark77, template115, [
       (EN.Certificate.SharedKeys.v09018, maskMove30)]⟩,
     ⟨(blockIndex 28), (blockIndex 78), mark28, mark78, template115, [
       (EN.Certificate.SharedKeys.v09025, maskMove30)]⟩,
     ⟨(blockIndex 28), (blockIndex 79), mark28, mark79, template116, [
       (EN.Certificate.SharedKeys.v09380, maskMove31)]⟩,
     ⟨(blockIndex 28), (blockIndex 80), mark28, mark80, template116, [
       (EN.Certificate.SharedKeys.v09379, maskMove33)]⟩,
     ⟨(blockIndex 28), (blockIndex 81), mark28, mark81, template116, [
       (EN.Certificate.SharedKeys.v09417, maskMove33)]⟩] (by checked_rfl)

end Representatives2624

namespace Representatives2656


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 82), mark28, mark82, template116, [
      (EN.Certificate.SharedKeys.v09442, maskMove33)]⟩,
     ⟨(blockIndex 28), (blockIndex 83), mark28, mark83, template116, [
       (EN.Certificate.SharedKeys.v09417, maskMove34)]⟩,
     ⟨(blockIndex 28), (blockIndex 84), mark28, mark84, template116, [
       (EN.Certificate.SharedKeys.v09447, maskMove33)]⟩,
     ⟨(blockIndex 28), (blockIndex 85), mark28, mark85, template116, [
       (EN.Certificate.SharedKeys.v09454, maskMove31)]⟩,
     ⟨(blockIndex 28), (blockIndex 86), mark28, mark86, template116, [
       (EN.Certificate.SharedKeys.v09454, maskMove32)]⟩,
     ⟨(blockIndex 28), (blockIndex 87), mark28, mark87, template116, [
       (EN.Certificate.SharedKeys.v09453, maskMove33)]⟩,
     ⟨(blockIndex 28), (blockIndex 88), mark28, mark88, template116, [
       (EN.Certificate.SharedKeys.v09453, maskMove34)]⟩,
     ⟨(blockIndex 28), (blockIndex 132), mark28, mark132, template117, [
       (EN.Certificate.SharedKeys.v08979, maskMove47)]⟩,
     ⟨(blockIndex 28), (blockIndex 133), mark28, mark133, template117, [
       (EN.Certificate.SharedKeys.v08931, maskMove47)]⟩,
     ⟨(blockIndex 28), (blockIndex 135), mark28, mark135, template117, [
       (EN.Certificate.SharedKeys.v09005, maskMove47)]⟩,
     ⟨(blockIndex 28), (blockIndex 136), mark28, mark136, template117, [
       (EN.Certificate.SharedKeys.v09017, maskMove47)]⟩,
     ⟨(blockIndex 28), (blockIndex 138), mark28, mark138, template117, [
       (EN.Certificate.SharedKeys.v09011, maskMove47)]⟩,
     ⟨(blockIndex 28), (blockIndex 139), mark28, mark139, template117, [
       (EN.Certificate.SharedKeys.v09024, maskMove47)]⟩,
     ⟨(blockIndex 28), (blockIndex 141), mark28, mark141, template118, [
       (EN.Certificate.SharedKeys.v09416, maskMove49)]⟩,
     ⟨(blockIndex 28), (blockIndex 142), mark28, mark142, template118, [
       (EN.Certificate.SharedKeys.v09378, maskMove51)]⟩,
     ⟨(blockIndex 28), (blockIndex 144), mark28, mark144, template118, [
       (EN.Certificate.SharedKeys.v09441, maskMove51)]⟩,
     ⟨(blockIndex 28), (blockIndex 145), mark28, mark145, template118, [
       (EN.Certificate.SharedKeys.v09415, maskMove51)]⟩,
     ⟨(blockIndex 28), (blockIndex 146), mark28, mark146, template118, [
       (EN.Certificate.SharedKeys.v09452, maskMove49)]⟩,
     ⟨(blockIndex 28), (blockIndex 148), mark28, mark148, template118, [
       (EN.Certificate.SharedKeys.v09446, maskMove51)]⟩,
     ⟨(blockIndex 28), (blockIndex 149), mark28, mark149, template118, [
       (EN.Certificate.SharedKeys.v09451, maskMove51)]⟩,
     ⟨(blockIndex 28), (blockIndex 151), mark28, mark151, template119, [
       (EN.Certificate.SharedKeys.v12153, maskMove53)]⟩,
     ⟨(blockIndex 28), (blockIndex 152), mark28, mark152, template119, [
       (EN.Certificate.SharedKeys.v12152, maskMove56)]⟩,
     ⟨(blockIndex 28), (blockIndex 154), mark28, mark154, template119, [
       (EN.Certificate.SharedKeys.v12184, maskMove57)]⟩,
     ⟨(blockIndex 28), (blockIndex 155), mark28, mark155, template119, [
       (EN.Certificate.SharedKeys.v12190, maskMove54)]⟩,
     ⟨(blockIndex 28), (blockIndex 157), mark28, mark157, template119, [
       (EN.Certificate.SharedKeys.v12196, maskMove53)]⟩,
     ⟨(blockIndex 28), (blockIndex 158), mark28, mark158, template119, [
       (EN.Certificate.SharedKeys.v12189, maskMove57)]⟩,
     ⟨(blockIndex 28), (blockIndex 159), mark28, mark159, template119, [
       (EN.Certificate.SharedKeys.v12195, maskMove56)]⟩,
     ⟨(blockIndex 28), (blockIndex 161), mark28, mark161, template120, [
       (EN.Certificate.SharedKeys.v12248, maskMove58)]⟩,
     ⟨(blockIndex 28), (blockIndex 162), mark28, mark162, template120, [
       (EN.Certificate.SharedKeys.v12247, maskMove70)]⟩,
     ⟨(blockIndex 28), (blockIndex 164), mark28, mark164, template120, [
       (EN.Certificate.SharedKeys.v12264, maskMove72)]⟩,
     ⟨(blockIndex 28), (blockIndex 165), mark28, mark165, template120, [
       (EN.Certificate.SharedKeys.v12247, maskMove72)]⟩,
     ⟨(blockIndex 28), (blockIndex 166), mark28, mark166, template120, [
       (EN.Certificate.SharedKeys.v12269, maskMove61)]⟩] (by checked_rfl)

end Representatives2656

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives2688


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 168), mark28, mark168, template120, [
      (EN.Certificate.SharedKeys.v12269, maskMove64)]⟩,
     ⟨(blockIndex 28), (blockIndex 169), mark28, mark169, template120, [
       (EN.Certificate.SharedKeys.v12268, maskMove71)]⟩,
     ⟨(blockIndex 28), (blockIndex 170), mark28, mark170, template120, [
       (EN.Certificate.SharedKeys.v12268, maskMove72)]⟩,
     ⟨(blockIndex 28), (blockIndex 172), mark28, mark172, template121, [
       (EN.Certificate.SharedKeys.v02316, maskMove0)]⟩,
     ⟨(blockIndex 28), (blockIndex 173), mark28, mark173, template122, [
       (EN.Certificate.SharedKeys.v11956, maskMove74)]⟩,
     ⟨(blockIndex 28), (blockIndex 174), mark28, mark174, template121, [
       (EN.Certificate.SharedKeys.v02312, maskMove4)]⟩,
     ⟨(blockIndex 28), (blockIndex 175), mark28, mark175, template122, [
       (EN.Certificate.SharedKeys.v11955, maskMove77)]⟩,
     ⟨(blockIndex 28), (blockIndex 178), mark28, mark178, template121, [
       (EN.Certificate.SharedKeys.v02365, maskMove5)]⟩,
     ⟨(blockIndex 28), (blockIndex 179), mark28, mark179, template122, [
       (EN.Certificate.SharedKeys.v11945, maskMove78)]⟩,
     ⟨(blockIndex 28), (blockIndex 180), mark28, mark180, template121, [
       (EN.Certificate.SharedKeys.v02379, maskMove2)]⟩,
     ⟨(blockIndex 28), (blockIndex 181), mark28, mark181, template122, [
       (EN.Certificate.SharedKeys.v11962, maskMove75)]⟩,
     ⟨(blockIndex 28), (blockIndex 184), mark28, mark184, template121, [
       (EN.Certificate.SharedKeys.v02376, maskMove5)]⟩,
     ⟨(blockIndex 28), (blockIndex 185), mark28, mark185, template122, [
       (EN.Certificate.SharedKeys.v11961, maskMove78)]⟩,
     ⟨(blockIndex 28), (blockIndex 186), mark28, mark186, template122, [
       (EN.Certificate.SharedKeys.v11950, maskMove78)]⟩,
     ⟨(blockIndex 28), (blockIndex 187), mark28, mark187, template123, [
       (EN.Certificate.SharedKeys.v12453, maskMove79)]⟩,
     ⟨(blockIndex 28), (blockIndex 188), mark28, mark188, template123, [
       (EN.Certificate.SharedKeys.v12452, maskMove85)]⟩,
     ⟨(blockIndex 28), (blockIndex 190), mark28, mark190, template123, [
       (EN.Certificate.SharedKeys.v12447, maskMove87)]⟩,
     ⟨(blockIndex 28), (blockIndex 191), mark28, mark191, template123, [
       (EN.Certificate.SharedKeys.v12458, maskMove87)]⟩,
     ⟨(blockIndex 28), (blockIndex 192), mark28, mark192, template123, [
       (EN.Certificate.SharedKeys.v12468, maskMove81)]⟩,
     ⟨(blockIndex 28), (blockIndex 194), mark28, mark194, template123, [
       (EN.Certificate.SharedKeys.v12467, maskMove87)]⟩,
     ⟨(blockIndex 28), (blockIndex 195), mark28, mark195, template123, [
       (EN.Certificate.SharedKeys.v12462, maskMove87)]⟩,
     ⟨(blockIndex 28), (blockIndex 196), mark28, mark196, template124, [
       (EN.Certificate.SharedKeys.v13044, maskMove89)]⟩,
     ⟨(blockIndex 28), (blockIndex 197), mark28, mark197, template124, [
       (EN.Certificate.SharedKeys.v13072, maskMove89)]⟩,
     ⟨(blockIndex 28), (blockIndex 199), mark28, mark199, template124, [
       (EN.Certificate.SharedKeys.v13108, maskMove89)]⟩,
     ⟨(blockIndex 28), (blockIndex 200), mark28, mark200, template124, [
       (EN.Certificate.SharedKeys.v13081, maskMove91)]⟩,
     ⟨(blockIndex 28), (blockIndex 202), mark28, mark202, template124, [
       (EN.Certificate.SharedKeys.v13114, maskMove89)]⟩,
     ⟨(blockIndex 28), (blockIndex 203), mark28, mark203, template124, [
       (EN.Certificate.SharedKeys.v13124, maskMove89)]⟩,
     ⟨(blockIndex 28), (blockIndex 204), mark28, mark204, template124, [
       (EN.Certificate.SharedKeys.v13118, maskMove89)]⟩,
     ⟨(blockIndex 28), (blockIndex 205), mark28, mark205, template125, [
       (EN.Certificate.SharedKeys.v13205, maskMove92)]⟩,
     ⟨(blockIndex 28), (blockIndex 206), mark28, mark206, template125, [
       (EN.Certificate.SharedKeys.v13250, maskMove92)]⟩,
     ⟨(blockIndex 28), (blockIndex 208), mark28, mark208, template125, [
       (EN.Certificate.SharedKeys.v13291, maskMove92)]⟩,
     ⟨(blockIndex 28), (blockIndex 209), mark28, mark209, template125, [
       (EN.Certificate.SharedKeys.v13161, maskMove92)]⟩] (by checked_rfl)

end Representatives2688

namespace Representatives2720


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 210), mark28, mark210, template125, [
      (EN.Certificate.SharedKeys.v13310, maskMove92)]⟩,
     ⟨(blockIndex 28), (blockIndex 212), mark28, mark212, template125, [
       (EN.Certificate.SharedKeys.v13297, maskMove92)]⟩,
     ⟨(blockIndex 28), (blockIndex 213), mark28, mark213, template125, [
       (EN.Certificate.SharedKeys.v13316, maskMove92)]⟩,
     ⟨(blockIndex 28), (blockIndex 214), mark28, mark214, template125, [
       (EN.Certificate.SharedKeys.v13303, maskMove92)]⟩,
     ⟨(blockIndex 28), (blockIndex 215), mark28, mark215, template126, [
       (EN.Certificate.SharedKeys.v13071, maskMove94)]⟩,
     ⟨(blockIndex 28), (blockIndex 216), mark28, mark216, template126, [
       (EN.Certificate.SharedKeys.v13043, maskMove95)]⟩,
     ⟨(blockIndex 28), (blockIndex 217), mark28, mark217, template126, [
       (EN.Certificate.SharedKeys.v13070, maskMove95)]⟩,
     ⟨(blockIndex 28), (blockIndex 218), mark28, mark218, template126, [
       (EN.Certificate.SharedKeys.v13107, maskMove95)]⟩,
     ⟨(blockIndex 28), (blockIndex 219), mark28, mark219, template126, [
       (EN.Certificate.SharedKeys.v13078, maskMove96)]⟩,
     ⟨(blockIndex 28), (blockIndex 220), mark28, mark220, template126, [
       (EN.Certificate.SharedKeys.v13123, maskMove95)]⟩,
     ⟨(blockIndex 28), (blockIndex 221), mark28, mark221, template126, [
       (EN.Certificate.SharedKeys.v13077, maskMove97)]⟩,
     ⟨(blockIndex 28), (blockIndex 222), mark28, mark222, template126, [
       (EN.Certificate.SharedKeys.v13113, maskMove97)]⟩,
     ⟨(blockIndex 28), (blockIndex 223), mark28, mark223, template126, [
       (EN.Certificate.SharedKeys.v13117, maskMove95)]⟩,
     ⟨(blockIndex 28), (blockIndex 224), mark28, mark224, template127, [
       (EN.Certificate.SharedKeys.v13249, maskMove98)]⟩,
     ⟨(blockIndex 28), (blockIndex 225), mark28, mark225, template127, [
       (EN.Certificate.SharedKeys.v13204, maskMove99)]⟩,
     ⟨(blockIndex 28), (blockIndex 226), mark28, mark226, template127, [
       (EN.Certificate.SharedKeys.v13248, maskMove99)]⟩,
     ⟨(blockIndex 28), (blockIndex 227), mark28, mark227, template127, [
       (EN.Certificate.SharedKeys.v13290, maskMove99)]⟩,
     ⟨(blockIndex 28), (blockIndex 228), mark28, mark228, template127, [
       (EN.Certificate.SharedKeys.v13160, maskMove99)]⟩,
     ⟨(blockIndex 28), (blockIndex 229), mark28, mark229, template127, [
       (EN.Certificate.SharedKeys.v13309, maskMove98)]⟩,
     ⟨(blockIndex 28), (blockIndex 230), mark28, mark230, template127, [
       (EN.Certificate.SharedKeys.v13315, maskMove99)]⟩,
     ⟨(blockIndex 28), (blockIndex 231), mark28, mark231, template127, [
       (EN.Certificate.SharedKeys.v13308, maskMove99)]⟩,
     ⟨(blockIndex 28), (blockIndex 232), mark28, mark232, template127, [
       (EN.Certificate.SharedKeys.v13296, maskMove99)]⟩,
     ⟨(blockIndex 28), (blockIndex 233), mark28, mark233, template127, [
       (EN.Certificate.SharedKeys.v13302, maskMove99)]⟩,
     ⟨(blockIndex 28), (blockIndex 234), mark28, mark234, template128, [
       (EN.Certificate.SharedKeys.v13850, maskMove100)]⟩,
     ⟨(blockIndex 28), (blockIndex 235), mark28, mark235, template128, [
       (EN.Certificate.SharedKeys.v13849, maskMove101)]⟩,
     ⟨(blockIndex 28), (blockIndex 236), mark28, mark236, template128, [
       (EN.Certificate.SharedKeys.v13904, maskMove101)]⟩,
     ⟨(blockIndex 28), (blockIndex 237), mark28, mark237, template128, [
       (EN.Certificate.SharedKeys.v13936, maskMove101)]⟩,
     ⟨(blockIndex 28), (blockIndex 238), mark28, mark238, template128, [
       (EN.Certificate.SharedKeys.v13955, maskMove101)]⟩,
     ⟨(blockIndex 28), (blockIndex 239), mark28, mark239, template128, [
       (EN.Certificate.SharedKeys.v13962, maskMove100)]⟩,
     ⟨(blockIndex 28), (blockIndex 240), mark28, mark240, template128, [
       (EN.Certificate.SharedKeys.v13943, maskMove100)]⟩,
     ⟨(blockIndex 28), (blockIndex 241), mark28, mark241, template128, [
       (EN.Certificate.SharedKeys.v13961, maskMove101)]⟩,
     ⟨(blockIndex 28), (blockIndex 242), mark28, mark242, template128, [
       (EN.Certificate.SharedKeys.v13942, maskMove101)]⟩] (by checked_rfl)

end Representatives2720

end EN.Certificate.ReplayFlagActions.Block341
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock341.B0008 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives2752


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 243), mark28, mark243, template128, [
      (EN.Certificate.SharedKeys.v13949, maskMove101)]⟩,
     ⟨(blockIndex 28), (blockIndex 244), mark28, mark244, template129, [
       (EN.Certificate.SharedKeys.v14126, maskMove102)]⟩,
     ⟨(blockIndex 28), (blockIndex 245), mark28, mark245, template129, [
       (EN.Certificate.SharedKeys.v14125, maskMove103)]⟩,
     ⟨(blockIndex 28), (blockIndex 246), mark28, mark246, template129, [
       (EN.Certificate.SharedKeys.v14180, maskMove103)]⟩,
     ⟨(blockIndex 28), (blockIndex 247), mark28, mark247, template129, [
       (EN.Certificate.SharedKeys.v14212, maskMove103)]⟩,
     ⟨(blockIndex 28), (blockIndex 248), mark28, mark248, template129, [
       (EN.Certificate.SharedKeys.v14073, maskMove103)]⟩,
     ⟨(blockIndex 28), (blockIndex 249), mark28, mark249, template129, [
       (EN.Certificate.SharedKeys.v14231, maskMove103)]⟩,
     ⟨(blockIndex 28), (blockIndex 250), mark28, mark250, template129, [
       (EN.Certificate.SharedKeys.v14238, maskMove102)]⟩,
     ⟨(blockIndex 28), (blockIndex 251), mark28, mark251, template129, [
       (EN.Certificate.SharedKeys.v14219, maskMove102)]⟩,
     ⟨(blockIndex 28), (blockIndex 252), mark28, mark252, template129, [
       (EN.Certificate.SharedKeys.v14237, maskMove103)]⟩,
     ⟨(blockIndex 28), (blockIndex 253), mark28, mark253, template129, [
       (EN.Certificate.SharedKeys.v14218, maskMove103)]⟩,
     ⟨(blockIndex 28), (blockIndex 254), mark28, mark254, template129, [
       (EN.Certificate.SharedKeys.v14225, maskMove103)]⟩,
     ⟨(blockIndex 28), (blockIndex 295), mark28, mark295, template130, [
       (EN.Certificate.SharedKeys.v13903, maskMove114)]⟩,
     ⟨(blockIndex 28), (blockIndex 296), mark28, mark296, template130, [
       (EN.Certificate.SharedKeys.v13848, maskMove114)]⟩,
     ⟨(blockIndex 28), (blockIndex 298), mark28, mark298, template130, [
       (EN.Certificate.SharedKeys.v13935, maskMove114)]⟩,
     ⟨(blockIndex 28), (blockIndex 299), mark28, mark299, template130, [
       (EN.Certificate.SharedKeys.v13960, maskMove114)]⟩,
     ⟨(blockIndex 28), (blockIndex 301), mark28, mark301, template130, [
       (EN.Certificate.SharedKeys.v13954, maskMove114)]⟩,
     ⟨(blockIndex 28), (blockIndex 302), mark28, mark302, template130, [
       (EN.Certificate.SharedKeys.v13941, maskMove114)]⟩,
     ⟨(blockIndex 28), (blockIndex 304), mark28, mark304, template130, [
       (EN.Certificate.SharedKeys.v13948, maskMove114)]⟩,
     ⟨(blockIndex 28), (blockIndex 305), mark28, mark305, template131, [
       (EN.Certificate.SharedKeys.v14179, maskMove116)]⟩,
     ⟨(blockIndex 28), (blockIndex 306), mark28, mark306, template131, [
       (EN.Certificate.SharedKeys.v14124, maskMove116)]⟩,
     ⟨(blockIndex 28), (blockIndex 308), mark28, mark308, template131, [
       (EN.Certificate.SharedKeys.v14211, maskMove116)]⟩,
     ⟨(blockIndex 28), (blockIndex 309), mark28, mark309, template131, [
       (EN.Certificate.SharedKeys.v14072, maskMove116)]⟩,
     ⟨(blockIndex 28), (blockIndex 310), mark28, mark310, template131, [
       (EN.Certificate.SharedKeys.v14236, maskMove116)]⟩,
     ⟨(blockIndex 28), (blockIndex 312), mark28, mark312, template131, [
       (EN.Certificate.SharedKeys.v14230, maskMove116)]⟩,
     ⟨(blockIndex 28), (blockIndex 313), mark28, mark313, template131, [
       (EN.Certificate.SharedKeys.v14217, maskMove116)]⟩,
     ⟨(blockIndex 28), (blockIndex 315), mark28, mark315, template131, [
       (EN.Certificate.SharedKeys.v14224, maskMove116)]⟩,
     ⟨(blockIndex 28), (blockIndex 316), mark28, mark316, template132, [
       (EN.Certificate.SharedKeys.v14342, maskMove118)]⟩,
     ⟨(blockIndex 28), (blockIndex 317), mark28, mark317, template132, [
       (EN.Certificate.SharedKeys.v14341, maskMove121)]⟩,
     ⟨(blockIndex 28), (blockIndex 319), mark28, mark319, template132, [
       (EN.Certificate.SharedKeys.v14376, maskMove122)]⟩,
     ⟨(blockIndex 28), (blockIndex 320), mark28, mark320, template132, [
       (EN.Certificate.SharedKeys.v14386, maskMove119)]⟩,
     ⟨(blockIndex 28), (blockIndex 322), mark28, mark322, template132, [
       (EN.Certificate.SharedKeys.v14358, maskMove123)]⟩] (by checked_rfl)

end Representatives2752

namespace Representatives2784


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 323), mark28, mark323, template132, [
      (EN.Certificate.SharedKeys.v14385, maskMove122)]⟩,
     ⟨(blockIndex 28), (blockIndex 324), mark28, mark324, template132, [
       (EN.Certificate.SharedKeys.v14357, maskMove126)]⟩,
     ⟨(blockIndex 28), (blockIndex 326), mark28, mark326, template132, [
       (EN.Certificate.SharedKeys.v14381, maskMove122)]⟩,
     ⟨(blockIndex 28), (blockIndex 327), mark28, mark327, template133, [
       (EN.Certificate.SharedKeys.v14434, maskMove128)]⟩,
     ⟨(blockIndex 28), (blockIndex 328), mark28, mark328, template133, [
       (EN.Certificate.SharedKeys.v14433, maskMove131)]⟩,
     ⟨(blockIndex 28), (blockIndex 330), mark28, mark330, template133, [
       (EN.Certificate.SharedKeys.v14468, maskMove132)]⟩,
     ⟨(blockIndex 28), (blockIndex 331), mark28, mark331, template133, [
       (EN.Certificate.SharedKeys.v14411, maskMove132)]⟩,
     ⟨(blockIndex 28), (blockIndex 332), mark28, mark332, template133, [
       (EN.Certificate.SharedKeys.v14478, maskMove129)]⟩,
     ⟨(blockIndex 28), (blockIndex 334), mark28, mark334, template133, [
       (EN.Certificate.SharedKeys.v14450, maskMove133)]⟩,
     ⟨(blockIndex 28), (blockIndex 335), mark28, mark335, template133, [
       (EN.Certificate.SharedKeys.v14477, maskMove132)]⟩,
     ⟨(blockIndex 28), (blockIndex 336), mark28, mark336, template133, [
       (EN.Certificate.SharedKeys.v14449, maskMove136)]⟩,
     ⟨(blockIndex 28), (blockIndex 338), mark28, mark338, template133, [
       (EN.Certificate.SharedKeys.v14473, maskMove132)]⟩,
     ⟨(blockIndex 29), (blockIndex 29), mark29, mark29, template134, [
       (EN.Certificate.SharedKeys.v16507, maskMove149), (EN.Certificate.SharedKeys.v24308,
       maskMove686)]⟩,
     ⟨(blockIndex 29), (blockIndex 30), mark29, mark30, template135, [
       (EN.Certificate.SharedKeys.v05940, maskMove19)]⟩,
     ⟨(blockIndex 29), (blockIndex 31), mark29, mark31, template134, [
       (EN.Certificate.SharedKeys.v16496, maskMove149), (EN.Certificate.SharedKeys.v24310,
       maskMove686)]⟩,
     ⟨(blockIndex 29), (blockIndex 34), mark29, mark34, template134, [
       (EN.Certificate.SharedKeys.v16501, maskMove150), (EN.Certificate.SharedKeys.v24309,
       maskMove687)]⟩,
     ⟨(blockIndex 29), (blockIndex 35), mark29, mark35, template135, [
       (EN.Certificate.SharedKeys.v05962, maskMove17)]⟩,
     ⟨(blockIndex 29), (blockIndex 36), mark29, mark36, template134, [
       (EN.Certificate.SharedKeys.v16508, maskMove149), (EN.Certificate.SharedKeys.v24312,
       maskMove686)]⟩,
     ⟨(blockIndex 29), (blockIndex 37), mark29, mark37, template136, [
       (EN.Certificate.SharedKeys.v17257, maskMove152), (EN.Certificate.SharedKeys.v24367,
       maskMove688)]⟩,
     ⟨(blockIndex 29), (blockIndex 38), mark29, mark38, template136, [
       (EN.Certificate.SharedKeys.v17262, maskMove152), (EN.Certificate.SharedKeys.v24383,
       maskMove688)]⟩,
     ⟨(blockIndex 29), (blockIndex 40), mark29, mark40, template136, [
       (EN.Certificate.SharedKeys.v17273, maskMove152), (EN.Certificate.SharedKeys.v24390,
       maskMove688)]⟩,
     ⟨(blockIndex 29), (blockIndex 41), mark29, mark41, template136, [
       (EN.Certificate.SharedKeys.v17269, maskMove152), (EN.Certificate.SharedKeys.v24375,
       maskMove688)]⟩,
     ⟨(blockIndex 29), (blockIndex 42), mark29, mark42, template136, [
       (EN.Certificate.SharedKeys.v17266, maskMove154), (EN.Certificate.SharedKeys.v24392,
       maskMove688)]⟩,
     ⟨(blockIndex 29), (blockIndex 44), mark29, mark44, template136, [
       (EN.Certificate.SharedKeys.v17271, maskMove154), (EN.Certificate.SharedKeys.v24391,
       maskMove688)]⟩,
     ⟨(blockIndex 29), (blockIndex 45), mark29, mark45, template136, [
       (EN.Certificate.SharedKeys.v17275, maskMove152), (EN.Certificate.SharedKeys.v24395,
       maskMove688)]⟩,
     ⟨(blockIndex 29), (blockIndex 53), mark29, mark53, template138, [
       (EN.Certificate.SharedKeys.v18384, maskMove159), (EN.Certificate.SharedKeys.v26043,
       maskMove696)]⟩,
     ⟨(blockIndex 29), (blockIndex 54), mark29, mark54, template137, [
       (EN.Certificate.SharedKeys.v05938, maskMove19)]⟩,
     ⟨(blockIndex 29), (blockIndex 55), mark29, mark55, template138, [
       (EN.Certificate.SharedKeys.v18379, maskMove164), (EN.Certificate.SharedKeys.v26044,
       maskMove696)]⟩,
     ⟨(blockIndex 29), (blockIndex 56), mark29, mark56, template137, [
       (EN.Certificate.SharedKeys.v05937, maskMove20)]⟩,
     ⟨(blockIndex 29), (blockIndex 57), mark29, mark57, template138, [
       (EN.Certificate.SharedKeys.v18383, maskMove161), (EN.Certificate.SharedKeys.v26046,
       maskMove696)]⟩,
     ⟨(blockIndex 29), (blockIndex 58), mark29, mark58, template137, [
       (EN.Certificate.SharedKeys.v05961, maskMove18)]⟩,
     ⟨(blockIndex 29), (blockIndex 59), mark29, mark59, template138, [
       (EN.Certificate.SharedKeys.v18383, maskMove162), (EN.Certificate.SharedKeys.v26046,
       maskMove697)]⟩] (by checked_rfl)

end Representatives2784

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives2816


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 60), mark29, mark60, template138, [
      (EN.Certificate.SharedKeys.v18385, maskMove160), (EN.Certificate.SharedKeys.v26045,
      maskMove697)]⟩,
     ⟨(blockIndex 29), (blockIndex 61), mark29, mark61, template139, [
       (EN.Certificate.SharedKeys.v18561, maskMove165), (EN.Certificate.SharedKeys.v26220,
       maskMove698)]⟩,
     ⟨(blockIndex 29), (blockIndex 62), mark29, mark62, template139, [
       (EN.Certificate.SharedKeys.v18570, maskMove165), (EN.Certificate.SharedKeys.v26230,
       maskMove698)]⟩,
     ⟨(blockIndex 29), (blockIndex 63), mark29, mark63, template139, [
       (EN.Certificate.SharedKeys.v18578, maskMove165), (EN.Certificate.SharedKeys.v26247,
       maskMove698)]⟩,
     ⟨(blockIndex 29), (blockIndex 64), mark29, mark64, template139, [
       (EN.Certificate.SharedKeys.v18591, maskMove165), (EN.Certificate.SharedKeys.v26254,
       maskMove698)]⟩,
     ⟨(blockIndex 29), (blockIndex 65), mark29, mark65, template139, [
       (EN.Certificate.SharedKeys.v18585, maskMove165), (EN.Certificate.SharedKeys.v26239,
       maskMove698)]⟩,
     ⟨(blockIndex 29), (blockIndex 66), mark29, mark66, template139, [
       (EN.Certificate.SharedKeys.v18592, maskMove165), (EN.Certificate.SharedKeys.v26255,
       maskMove698)]⟩,
     ⟨(blockIndex 29), (blockIndex 67), mark29, mark67, template139, [
       (EN.Certificate.SharedKeys.v18593, maskMove165), (EN.Certificate.SharedKeys.v26257,
       maskMove698)]⟩,
     ⟨(blockIndex 29), (blockIndex 68), mark29, mark68, template139, [
       (EN.Certificate.SharedKeys.v18595, maskMove165), (EN.Certificate.SharedKeys.v26259,
       maskMove698)]⟩,
     ⟨(blockIndex 29), (blockIndex 69), mark29, mark69, template139, [
       (EN.Certificate.SharedKeys.v18596, maskMove165), (EN.Certificate.SharedKeys.v26258,
       maskMove698)]⟩,
     ⟨(blockIndex 29), (blockIndex 70), mark29, mark70, template140, [
       (EN.Certificate.SharedKeys.v18564, maskMove174), (EN.Certificate.SharedKeys.v26776,
       maskMove703)]⟩,
     ⟨(blockIndex 29), (blockIndex 71), mark29, mark71, template140, [
       (EN.Certificate.SharedKeys.v18599, maskMove174), (EN.Certificate.SharedKeys.v26786,
       maskMove703)]⟩,
     ⟨(blockIndex 29), (blockIndex 72), mark29, mark72, template140, [
       (EN.Certificate.SharedKeys.v18603, maskMove174), (EN.Certificate.SharedKeys.v26795,
       maskMove703)]⟩,
     ⟨(blockIndex 29), (blockIndex 73), mark29, mark73, template140, [
       (EN.Certificate.SharedKeys.v18606, maskMove174), (EN.Certificate.SharedKeys.v26803,
       maskMove703)]⟩,
     ⟨(blockIndex 29), (blockIndex 74), mark29, mark74, template140, [
       (EN.Certificate.SharedKeys.v18573, maskMove174), (EN.Certificate.SharedKeys.v26805,
       maskMove703)]⟩,
     ⟨(blockIndex 29), (blockIndex 75), mark29, mark75, template140, [
       (EN.Certificate.SharedKeys.v18581, maskMove174), (EN.Certificate.SharedKeys.v26806,
       maskMove703)]⟩,
     ⟨(blockIndex 29), (blockIndex 76), mark29, mark76, template140, [
       (EN.Certificate.SharedKeys.v18588, maskMove174), (EN.Certificate.SharedKeys.v26804,
       maskMove703)]⟩,
     ⟨(blockIndex 29), (blockIndex 77), mark29, mark77, template140, [
       (EN.Certificate.SharedKeys.v18607, maskMove174), (EN.Certificate.SharedKeys.v26810,
       maskMove703)]⟩,
     ⟨(blockIndex 29), (blockIndex 78), mark29, mark78, template140, [
       (EN.Certificate.SharedKeys.v18608, maskMove174), (EN.Certificate.SharedKeys.v26808,
       maskMove703)]⟩,
     ⟨(blockIndex 29), (blockIndex 79), mark29, mark79, template141, [
       (EN.Certificate.SharedKeys.v19358, maskMove176), (EN.Certificate.SharedKeys.v26909,
       maskMove705)]⟩,
     ⟨(blockIndex 29), (blockIndex 80), mark29, mark80, template141, [
       (EN.Certificate.SharedKeys.v19362, maskMove176), (EN.Certificate.SharedKeys.v26930,
       maskMove705)]⟩,
     ⟨(blockIndex 29), (blockIndex 81), mark29, mark81, template141, [
       (EN.Certificate.SharedKeys.v19369, maskMove176), (EN.Certificate.SharedKeys.v26939,
       maskMove705)]⟩,
     ⟨(blockIndex 29), (blockIndex 82), mark29, mark82, template141, [
       (EN.Certificate.SharedKeys.v19375, maskMove176), (EN.Certificate.SharedKeys.v26947,
       maskMove705)]⟩,
     ⟨(blockIndex 29), (blockIndex 83), mark29, mark83, template141, [
       (EN.Certificate.SharedKeys.v19369, maskMove177), (EN.Certificate.SharedKeys.v26920,
       maskMove705)]⟩,
     ⟨(blockIndex 29), (blockIndex 84), mark29, mark84, template141, [
       (EN.Certificate.SharedKeys.v19365, maskMove178), (EN.Certificate.SharedKeys.v26949,
       maskMove705)]⟩,
     ⟨(blockIndex 29), (blockIndex 85), mark29, mark85, template141, [
       (EN.Certificate.SharedKeys.v19372, maskMove178), (EN.Certificate.SharedKeys.v26950,
       maskMove705)]⟩,
     ⟨(blockIndex 29), (blockIndex 86), mark29, mark86, template141, [
       (EN.Certificate.SharedKeys.v19372, maskMove179), (EN.Certificate.SharedKeys.v26948,
       maskMove705)]⟩,
     ⟨(blockIndex 29), (blockIndex 87), mark29, mark87, template141, [
       (EN.Certificate.SharedKeys.v19377, maskMove176), (EN.Certificate.SharedKeys.v26954,
       maskMove705)]⟩,
     ⟨(blockIndex 29), (blockIndex 88), mark29, mark88, template141, [
       (EN.Certificate.SharedKeys.v19377, maskMove177), (EN.Certificate.SharedKeys.v26952,
       maskMove705)]⟩,
     ⟨(blockIndex 29), (blockIndex 132), mark29, mark132, template142, [
       (EN.Certificate.SharedKeys.v22502, maskMove223), (EN.Certificate.SharedKeys.v30326,
       maskMove744)]⟩,
     ⟨(blockIndex 29), (blockIndex 133), mark29, mark133, template142, [
       (EN.Certificate.SharedKeys.v22507, maskMove223), (EN.Certificate.SharedKeys.v30334,
       maskMove744)]⟩,
     ⟨(blockIndex 29), (blockIndex 135), mark29, mark135, template142, [
       (EN.Certificate.SharedKeys.v22514, maskMove223), (EN.Certificate.SharedKeys.v30342,
       maskMove744)]⟩] (by checked_rfl)

end Representatives2816

namespace Representatives2848


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 136), mark29, mark136, template142, [
      (EN.Certificate.SharedKeys.v22510, maskMove225), (EN.Certificate.SharedKeys.v30343,
      maskMove744)]⟩,
     ⟨(blockIndex 29), (blockIndex 138), mark29, mark138, template142, [
       (EN.Certificate.SharedKeys.v22516, maskMove223), (EN.Certificate.SharedKeys.v30347,
       maskMove744)]⟩,
     ⟨(blockIndex 29), (blockIndex 139), mark29, mark139, template142, [
       (EN.Certificate.SharedKeys.v22517, maskMove223), (EN.Certificate.SharedKeys.v30345,
       maskMove744)]⟩,
     ⟨(blockIndex 29), (blockIndex 141), mark29, mark141, template143, [
       (EN.Certificate.SharedKeys.v22615, maskMove228), (EN.Certificate.SharedKeys.v30369,
       maskMove748)]⟩,
     ⟨(blockIndex 29), (blockIndex 142), mark29, mark142, template143, [
       (EN.Certificate.SharedKeys.v22623, maskMove228), (EN.Certificate.SharedKeys.v30377,
       maskMove748)]⟩,
     ⟨(blockIndex 29), (blockIndex 144), mark29, mark144, template143, [
       (EN.Certificate.SharedKeys.v22636, maskMove228), (EN.Certificate.SharedKeys.v30382,
       maskMove748)]⟩,
     ⟨(blockIndex 29), (blockIndex 145), mark29, mark145, template143, [
       (EN.Certificate.SharedKeys.v22631, maskMove228), (EN.Certificate.SharedKeys.v30369,
       maskMove750)]⟩,
     ⟨(blockIndex 29), (blockIndex 146), mark29, mark146, template143, [
       (EN.Certificate.SharedKeys.v22637, maskMove228), (EN.Certificate.SharedKeys.v30383,
       maskMove748)]⟩,
     ⟨(blockIndex 29), (blockIndex 148), mark29, mark148, template143, [
       (EN.Certificate.SharedKeys.v22639, maskMove228), (EN.Certificate.SharedKeys.v30385,
       maskMove748)]⟩,
     ⟨(blockIndex 29), (blockIndex 149), mark29, mark149, template143, [
       (EN.Certificate.SharedKeys.v22640, maskMove228), (EN.Certificate.SharedKeys.v30383,
       maskMove750)]⟩,
     ⟨(blockIndex 29), (blockIndex 151), mark29, mark151, template144, [
       (EN.Certificate.SharedKeys.v22617, maskMove243), (EN.Certificate.SharedKeys.v30778,
       maskMove758)]⟩,
     ⟨(blockIndex 29), (blockIndex 152), mark29, mark152, template144, [
       (EN.Certificate.SharedKeys.v22643, maskMove243), (EN.Certificate.SharedKeys.v30787,
       maskMove758)]⟩,
     ⟨(blockIndex 29), (blockIndex 154), mark29, mark154, template144, [
       (EN.Certificate.SharedKeys.v22647, maskMove243), (EN.Certificate.SharedKeys.v30796,
       maskMove758)]⟩,
     ⟨(blockIndex 29), (blockIndex 155), mark29, mark155, template144, [
       (EN.Certificate.SharedKeys.v22626, maskMove243), (EN.Certificate.SharedKeys.v30798,
       maskMove758)]⟩,
     ⟨(blockIndex 29), (blockIndex 157), mark29, mark157, template144, [
       (EN.Certificate.SharedKeys.v22633, maskMove243), (EN.Certificate.SharedKeys.v30797,
       maskMove758)]⟩,
     ⟨(blockIndex 29), (blockIndex 158), mark29, mark158, template144, [
       (EN.Certificate.SharedKeys.v22648, maskMove243), (EN.Certificate.SharedKeys.v30802,
       maskMove758)]⟩,
     ⟨(blockIndex 29), (blockIndex 159), mark29, mark159, template144, [
       (EN.Certificate.SharedKeys.v22649, maskMove243), (EN.Certificate.SharedKeys.v30800,
       maskMove758)]⟩,
     ⟨(blockIndex 29), (blockIndex 161), mark29, mark161, template145, [
       (EN.Certificate.SharedKeys.v23184, maskMove247), (EN.Certificate.SharedKeys.v30830,
       maskMove762)]⟩,
     ⟨(blockIndex 29), (blockIndex 162), mark29, mark162, template145, [
       (EN.Certificate.SharedKeys.v23188, maskMove247), (EN.Certificate.SharedKeys.v30839,
       maskMove762)]⟩,
     ⟨(blockIndex 29), (blockIndex 164), mark29, mark164, template145, [
       (EN.Certificate.SharedKeys.v23194, maskMove247), (EN.Certificate.SharedKeys.v30845,
       maskMove762)]⟩,
     ⟨(blockIndex 29), (blockIndex 165), mark29, mark165, template145, [
       (EN.Certificate.SharedKeys.v23188, maskMove250), (EN.Certificate.SharedKeys.v30830,
       maskMove764)]⟩,
     ⟨(blockIndex 29), (blockIndex 166), mark29, mark166, template145, [
       (EN.Certificate.SharedKeys.v23191, maskMove251), (EN.Certificate.SharedKeys.v30847,
       maskMove762)]⟩,
     ⟨(blockIndex 29), (blockIndex 168), mark29, mark168, template145, [
       (EN.Certificate.SharedKeys.v23191, maskMove253), (EN.Certificate.SharedKeys.v30846,
       maskMove762)]⟩,
     ⟨(blockIndex 29), (blockIndex 169), mark29, mark169, template145, [
       (EN.Certificate.SharedKeys.v23196, maskMove247), (EN.Certificate.SharedKeys.v30849,
       maskMove762)]⟩,
     ⟨(blockIndex 29), (blockIndex 170), mark29, mark170, template145, [
       (EN.Certificate.SharedKeys.v23196, maskMove248), (EN.Certificate.SharedKeys.v30847,
       maskMove764)]⟩,
     ⟨(blockIndex 29), (blockIndex 172), mark29, mark172, template146, [
       (EN.Certificate.SharedKeys.v05896, maskMove17)]⟩,
     ⟨(blockIndex 29), (blockIndex 173), mark29, mark173, template147, [
       (EN.Certificate.SharedKeys.v21961, maskMove289), (EN.Certificate.SharedKeys.v31637,
       maskMove823)]⟩,
     ⟨(blockIndex 29), (blockIndex 174), mark29, mark174, template146, [
       (EN.Certificate.SharedKeys.v05919, maskMove17)]⟩,
     ⟨(blockIndex 29), (blockIndex 175), mark29, mark175, template147, [
       (EN.Certificate.SharedKeys.v21980, maskMove289), (EN.Certificate.SharedKeys.v31641,
       maskMove823)]⟩,
     ⟨(blockIndex 29), (blockIndex 178), mark29, mark178, template146, [
       (EN.Certificate.SharedKeys.v05949, maskMove17)]⟩,
     ⟨(blockIndex 29), (blockIndex 179), mark29, mark179, template147, [
       (EN.Certificate.SharedKeys.v21978, maskMove289), (EN.Certificate.SharedKeys.v31646,
       maskMove823)]⟩,
     ⟨(blockIndex 29), (blockIndex 180), mark29, mark180, template146, [
       (EN.Certificate.SharedKeys.v05936, maskMove19)]⟩] (by checked_rfl)

end Representatives2848

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives2880


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 181), mark29, mark181, template147, [
      (EN.Certificate.SharedKeys.v21968, maskMove289), (EN.Certificate.SharedKeys.v31644,
      maskMove825)]⟩,
     ⟨(blockIndex 29), (blockIndex 184), mark29, mark184, template146, [
       (EN.Certificate.SharedKeys.v05959, maskMove17)]⟩,
     ⟨(blockIndex 29), (blockIndex 185), mark29, mark185, template147, [
       (EN.Certificate.SharedKeys.v21981, maskMove289), (EN.Certificate.SharedKeys.v31648,
       maskMove823)]⟩,
     ⟨(blockIndex 29), (blockIndex 186), mark29, mark186, template147, [
       (EN.Certificate.SharedKeys.v21979, maskMove289), (EN.Certificate.SharedKeys.v31633,
       maskMove825)]⟩,
     ⟨(blockIndex 29), (blockIndex 187), mark29, mark187, template148, [
       (EN.Certificate.SharedKeys.v24296, maskMove293), (EN.Certificate.SharedKeys.v31676,
       maskMove828)]⟩,
     ⟨(blockIndex 29), (blockIndex 188), mark29, mark188, template148, [
       (EN.Certificate.SharedKeys.v24314, maskMove293), (EN.Certificate.SharedKeys.v31682,
       maskMove828)]⟩,
     ⟨(blockIndex 29), (blockIndex 190), mark29, mark190, template148, [
       (EN.Certificate.SharedKeys.v24313, maskMove293), (EN.Certificate.SharedKeys.v31687,
       maskMove828)]⟩,
     ⟨(blockIndex 29), (blockIndex 191), mark29, mark191, template148, [
       (EN.Certificate.SharedKeys.v24315, maskMove293), (EN.Certificate.SharedKeys.v31655,
       maskMove828)]⟩,
     ⟨(blockIndex 29), (blockIndex 192), mark29, mark192, template148, [
       (EN.Certificate.SharedKeys.v24303, maskMove293), (EN.Certificate.SharedKeys.v31688,
       maskMove828)]⟩,
     ⟨(blockIndex 29), (blockIndex 194), mark29, mark194, template148, [
       (EN.Certificate.SharedKeys.v24317, maskMove293), (EN.Certificate.SharedKeys.v31690,
       maskMove828)]⟩,
     ⟨(blockIndex 29), (blockIndex 195), mark29, mark195, template148, [
       (EN.Certificate.SharedKeys.v24316, maskMove293), (EN.Certificate.SharedKeys.v31670,
       maskMove828)]⟩,
     ⟨(blockIndex 29), (blockIndex 196), mark29, mark196, template149, [
       (EN.Certificate.SharedKeys.v22400, maskMove303), (EN.Certificate.SharedKeys.v31678,
       maskMove838)]⟩,
     ⟨(blockIndex 29), (blockIndex 197), mark29, mark197, template149, [
       (EN.Certificate.SharedKeys.v22426, maskMove303), (EN.Certificate.SharedKeys.v31693,
       maskMove838)]⟩,
     ⟨(blockIndex 29), (blockIndex 199), mark29, mark199, template149, [
       (EN.Certificate.SharedKeys.v22424, maskMove303), (EN.Certificate.SharedKeys.v31695,
       maskMove838)]⟩,
     ⟨(blockIndex 29), (blockIndex 200), mark29, mark200, template149, [
       (EN.Certificate.SharedKeys.v22408, maskMove303), (EN.Certificate.SharedKeys.v31685,
       maskMove838)]⟩,
     ⟨(blockIndex 29), (blockIndex 202), mark29, mark202, template149, [
       (EN.Certificate.SharedKeys.v22415, maskMove303), (EN.Certificate.SharedKeys.v31657,
       maskMove838)]⟩,
     ⟨(blockIndex 29), (blockIndex 203), mark29, mark203, template149, [
       (EN.Certificate.SharedKeys.v22427, maskMove303), (EN.Certificate.SharedKeys.v31696,
       maskMove838)]⟩,
     ⟨(blockIndex 29), (blockIndex 204), mark29, mark204, template149, [
       (EN.Certificate.SharedKeys.v22425, maskMove303), (EN.Certificate.SharedKeys.v31665,
       maskMove838)]⟩,
     ⟨(blockIndex 29), (blockIndex 205), mark29, mark205, template150, [
       (EN.Certificate.SharedKeys.v24370, maskMove308), (EN.Certificate.SharedKeys.v31718,
       maskMove842)]⟩,
     ⟨(blockIndex 29), (blockIndex 206), mark29, mark206, template150, [
       (EN.Certificate.SharedKeys.v24403, maskMove308), (EN.Certificate.SharedKeys.v31722,
       maskMove842)]⟩,
     ⟨(blockIndex 29), (blockIndex 208), mark29, mark208, template150, [
       (EN.Certificate.SharedKeys.v24406, maskMove308), (EN.Certificate.SharedKeys.v31727,
       maskMove842)]⟩,
     ⟨(blockIndex 29), (blockIndex 209), mark29, mark209, template150, [
       (EN.Certificate.SharedKeys.v24398, maskMove308), (EN.Certificate.SharedKeys.v31704,
       maskMove842)]⟩,
     ⟨(blockIndex 29), (blockIndex 210), mark29, mark210, template150, [
       (EN.Certificate.SharedKeys.v24387, maskMove308), (EN.Certificate.SharedKeys.v31725,
       maskMove844)]⟩,
     ⟨(blockIndex 29), (blockIndex 212), mark29, mark212, template150, [
       (EN.Certificate.SharedKeys.v24378, maskMove308), (EN.Certificate.SharedKeys.v31706,
       maskMove844)]⟩,
     ⟨(blockIndex 29), (blockIndex 213), mark29, mark213, template150, [
       (EN.Certificate.SharedKeys.v24408, maskMove308), (EN.Certificate.SharedKeys.v31729,
       maskMove842)]⟩,
     ⟨(blockIndex 29), (blockIndex 214), mark29, mark214, template150, [
       (EN.Certificate.SharedKeys.v24407, maskMove308), (EN.Certificate.SharedKeys.v31714,
       maskMove844)]⟩,
     ⟨(blockIndex 29), (blockIndex 215), mark29, mark215, template151, [
       (EN.Certificate.SharedKeys.v26032, maskMove337), (EN.Certificate.SharedKeys.v31751,
       maskMove861)]⟩,
     ⟨(blockIndex 29), (blockIndex 216), mark29, mark216, template151, [
       (EN.Certificate.SharedKeys.v26049, maskMove337), (EN.Certificate.SharedKeys.v31755,
       maskMove861)]⟩,
     ⟨(blockIndex 29), (blockIndex 217), mark29, mark217, template151, [
       (EN.Certificate.SharedKeys.v26053, maskMove337), (EN.Certificate.SharedKeys.v31761,
       maskMove861)]⟩,
     ⟨(blockIndex 29), (blockIndex 218), mark29, mark218, template151, [
       (EN.Certificate.SharedKeys.v26052, maskMove337), (EN.Certificate.SharedKeys.v31765,
       maskMove861)]⟩,
     ⟨(blockIndex 29), (blockIndex 219), mark29, mark219, template151, [
       (EN.Certificate.SharedKeys.v26034, maskMove338), (EN.Certificate.SharedKeys.v31758,
       maskMove862)]⟩,
     ⟨(blockIndex 29), (blockIndex 220), mark29, mark220, template151, [
       (EN.Certificate.SharedKeys.v26040, maskMove337), (EN.Certificate.SharedKeys.v31763,
       maskMove862)]⟩] (by checked_rfl)

end Representatives2880

namespace Representatives2912


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 221), mark29, mark221, template151, [
      (EN.Certificate.SharedKeys.v26055, maskMove337), (EN.Certificate.SharedKeys.v31767,
      maskMove861)]⟩,
     ⟨(blockIndex 29), (blockIndex 222), mark29, mark222, template151, [
       (EN.Certificate.SharedKeys.v26054, maskMove337), (EN.Certificate.SharedKeys.v31736,
       maskMove861)]⟩,
     ⟨(blockIndex 29), (blockIndex 223), mark29, mark223, template151, [
       (EN.Certificate.SharedKeys.v26056, maskMove337), (EN.Certificate.SharedKeys.v31746,
       maskMove862)]⟩,
     ⟨(blockIndex 29), (blockIndex 224), mark29, mark224, template152, [
       (EN.Certificate.SharedKeys.v26780, maskMove340), (EN.Certificate.SharedKeys.v31814,
       maskMove864)]⟩,
     ⟨(blockIndex 29), (blockIndex 225), mark29, mark225, template152, [
       (EN.Certificate.SharedKeys.v26820, maskMove340), (EN.Certificate.SharedKeys.v31821,
       maskMove864)]⟩,
     ⟨(blockIndex 29), (blockIndex 226), mark29, mark226, template152, [
       (EN.Certificate.SharedKeys.v26825, maskMove340), (EN.Certificate.SharedKeys.v31827,
       maskMove864)]⟩,
     ⟨(blockIndex 29), (blockIndex 227), mark29, mark227, template152, [
       (EN.Certificate.SharedKeys.v26829, maskMove340), (EN.Certificate.SharedKeys.v31832,
       maskMove864)]⟩,
     ⟨(blockIndex 29), (blockIndex 228), mark29, mark228, template152, [
       (EN.Certificate.SharedKeys.v26814, maskMove340), (EN.Certificate.SharedKeys.v31776,
       maskMove864)]⟩,
     ⟨(blockIndex 29), (blockIndex 229), mark29, mark229, template152, [
       (EN.Certificate.SharedKeys.v26790, maskMove340), (EN.Certificate.SharedKeys.v31833,
       maskMove864)]⟩,
     ⟨(blockIndex 29), (blockIndex 230), mark29, mark230, template152, [
       (EN.Certificate.SharedKeys.v26799, maskMove340), (EN.Certificate.SharedKeys.v31834,
       maskMove864)]⟩,
     ⟨(blockIndex 29), (blockIndex 231), mark29, mark231, template152, [
       (EN.Certificate.SharedKeys.v26832, maskMove340), (EN.Certificate.SharedKeys.v31836,
       maskMove864)]⟩,
     ⟨(blockIndex 29), (blockIndex 232), mark29, mark232, template152, [
       (EN.Certificate.SharedKeys.v26830, maskMove340), (EN.Certificate.SharedKeys.v31787,
       maskMove864)]⟩,
     ⟨(blockIndex 29), (blockIndex 233), mark29, mark233, template152, [
       (EN.Certificate.SharedKeys.v26831, maskMove340), (EN.Certificate.SharedKeys.v31806,
       maskMove864)]⟩,
     ⟨(blockIndex 29), (blockIndex 234), mark29, mark234, template153, [
       (EN.Certificate.SharedKeys.v26222, maskMove344), (EN.Certificate.SharedKeys.v31817,
       maskMove870)]⟩,
     ⟨(blockIndex 29), (blockIndex 235), mark29, mark235, template153, [
       (EN.Certificate.SharedKeys.v26262, maskMove344), (EN.Certificate.SharedKeys.v31839,
       maskMove870)]⟩,
     ⟨(blockIndex 29), (blockIndex 236), mark29, mark236, template153, [
       (EN.Certificate.SharedKeys.v26268, maskMove344), (EN.Certificate.SharedKeys.v31842,
       maskMove870)]⟩,
     ⟨(blockIndex 29), (blockIndex 237), mark29, mark237, template153, [
       (EN.Certificate.SharedKeys.v26267, maskMove344), (EN.Certificate.SharedKeys.v31844,
       maskMove870)]⟩,
     ⟨(blockIndex 29), (blockIndex 238), mark29, mark238, template153, [
       (EN.Certificate.SharedKeys.v26232, maskMove344), (EN.Certificate.SharedKeys.v31824,
       maskMove870)]⟩,
     ⟨(blockIndex 29), (blockIndex 239), mark29, mark239, template153, [
       (EN.Certificate.SharedKeys.v26249, maskMove344), (EN.Certificate.SharedKeys.v31830,
       maskMove870)]⟩,
     ⟨(blockIndex 29), (blockIndex 240), mark29, mark240, template153, [
       (EN.Certificate.SharedKeys.v26241, maskMove344), (EN.Certificate.SharedKeys.v31779,
       maskMove870)]⟩,
     ⟨(blockIndex 29), (blockIndex 241), mark29, mark241, template153, [
       (EN.Certificate.SharedKeys.v26270, maskMove344), (EN.Certificate.SharedKeys.v31845,
       maskMove870)]⟩,
     ⟨(blockIndex 29), (blockIndex 242), mark29, mark242, template153, [
       (EN.Certificate.SharedKeys.v26269, maskMove344), (EN.Certificate.SharedKeys.v31790,
       maskMove870)]⟩,
     ⟨(blockIndex 29), (blockIndex 243), mark29, mark243, template153, [
       (EN.Certificate.SharedKeys.v26271, maskMove344), (EN.Certificate.SharedKeys.v31800,
       maskMove870)]⟩,
     ⟨(blockIndex 29), (blockIndex 244), mark29, mark244, template154, [
       (EN.Certificate.SharedKeys.v26913, maskMove346), (EN.Certificate.SharedKeys.v31880,
       maskMove872)]⟩,
     ⟨(blockIndex 29), (blockIndex 245), mark29, mark245, template154, [
       (EN.Certificate.SharedKeys.v26964, maskMove346), (EN.Certificate.SharedKeys.v31884,
       maskMove872)]⟩,
     ⟨(blockIndex 29), (blockIndex 246), mark29, mark246, template154, [
       (EN.Certificate.SharedKeys.v26969, maskMove346), (EN.Certificate.SharedKeys.v31890,
       maskMove872)]⟩,
     ⟨(blockIndex 29), (blockIndex 247), mark29, mark247, template154, [
       (EN.Certificate.SharedKeys.v26973, maskMove346), (EN.Certificate.SharedKeys.v31894,
       maskMove872)]⟩,
     ⟨(blockIndex 29), (blockIndex 248), mark29, mark248, template154, [
       (EN.Certificate.SharedKeys.v26958, maskMove346), (EN.Certificate.SharedKeys.v31855,
       maskMove872)]⟩,
     ⟨(blockIndex 29), (blockIndex 249), mark29, mark249, template154, [
       (EN.Certificate.SharedKeys.v26934, maskMove346), (EN.Certificate.SharedKeys.v31887,
       maskMove873)]⟩,
     ⟨(blockIndex 29), (blockIndex 250), mark29, mark250, template154, [
       (EN.Certificate.SharedKeys.v26943, maskMove346), (EN.Certificate.SharedKeys.v31892,
       maskMove873)]⟩,
     ⟨(blockIndex 29), (blockIndex 251), mark29, mark251, template154, [
       (EN.Certificate.SharedKeys.v26924, maskMove346), (EN.Certificate.SharedKeys.v31858,
       maskMove873)]⟩,
     ⟨(blockIndex 29), (blockIndex 252), mark29, mark252, template154, [
       (EN.Certificate.SharedKeys.v26976, maskMove346), (EN.Certificate.SharedKeys.v31896,
       maskMove872)]⟩] (by checked_rfl)

end Representatives2912

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives2944


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 253), mark29, mark253, template154, [
      (EN.Certificate.SharedKeys.v26974, maskMove346), (EN.Certificate.SharedKeys.v31865,
      maskMove872)]⟩,
     ⟨(blockIndex 29), (blockIndex 254), mark29, mark254, template154, [
       (EN.Certificate.SharedKeys.v26975, maskMove346), (EN.Certificate.SharedKeys.v31875,
       maskMove873)]⟩,
     ⟨(blockIndex 29), (blockIndex 295), mark29, mark295, template155, [
       (EN.Certificate.SharedKeys.v30328, maskMove459), (EN.Certificate.SharedKeys.v31916,
       maskMove977)]⟩,
     ⟨(blockIndex 29), (blockIndex 296), mark29, mark296, template155, [
       (EN.Certificate.SharedKeys.v30350, maskMove459), (EN.Certificate.SharedKeys.v31920,
       maskMove977)]⟩,
     ⟨(blockIndex 29), (blockIndex 298), mark29, mark298, template155, [
       (EN.Certificate.SharedKeys.v30355, maskMove459), (EN.Certificate.SharedKeys.v31925,
       maskMove977)]⟩,
     ⟨(blockIndex 29), (blockIndex 299), mark29, mark299, template155, [
       (EN.Certificate.SharedKeys.v30337, maskMove459), (EN.Certificate.SharedKeys.v31923,
       maskMove979)]⟩,
     ⟨(blockIndex 29), (blockIndex 301), mark29, mark301, template155, [
       (EN.Certificate.SharedKeys.v30358, maskMove459), (EN.Certificate.SharedKeys.v31927,
       maskMove977)]⟩,
     ⟨(blockIndex 29), (blockIndex 302), mark29, mark302, template155, [
       (EN.Certificate.SharedKeys.v30356, maskMove459), (EN.Certificate.SharedKeys.v31904,
       maskMove977)]⟩,
     ⟨(blockIndex 29), (blockIndex 304), mark29, mark304, template155, [
       (EN.Certificate.SharedKeys.v30357, maskMove459), (EN.Certificate.SharedKeys.v31912,
       maskMove979)]⟩,
     ⟨(blockIndex 29), (blockIndex 305), mark29, mark305, template156, [
       (EN.Certificate.SharedKeys.v30781, maskMove463), (EN.Certificate.SharedKeys.v31968,
       maskMove983)]⟩,
     ⟨(blockIndex 29), (blockIndex 306), mark29, mark306, template156, [
       (EN.Certificate.SharedKeys.v30811, maskMove463), (EN.Certificate.SharedKeys.v31974,
       maskMove983)]⟩,
     ⟨(blockIndex 29), (blockIndex 308), mark29, mark308, template156, [
       (EN.Certificate.SharedKeys.v30816, maskMove463), (EN.Certificate.SharedKeys.v31979,
       maskMove983)]⟩,
     ⟨(blockIndex 29), (blockIndex 309), mark29, mark309, template156, [
       (EN.Certificate.SharedKeys.v30805, maskMove463), (EN.Certificate.SharedKeys.v31935,
       maskMove983)]⟩,
     ⟨(blockIndex 29), (blockIndex 310), mark29, mark310, template156, [
       (EN.Certificate.SharedKeys.v30791, maskMove463), (EN.Certificate.SharedKeys.v31980,
       maskMove983)]⟩,
     ⟨(blockIndex 29), (blockIndex 312), mark29, mark312, template156, [
       (EN.Certificate.SharedKeys.v30819, maskMove463), (EN.Certificate.SharedKeys.v31982,
       maskMove983)]⟩,
     ⟨(blockIndex 29), (blockIndex 313), mark29, mark313, template156, [
       (EN.Certificate.SharedKeys.v30817, maskMove463), (EN.Certificate.SharedKeys.v31946,
       maskMove983)]⟩,
     ⟨(blockIndex 29), (blockIndex 315), mark29, mark315, template156, [
       (EN.Certificate.SharedKeys.v30818, maskMove463), (EN.Certificate.SharedKeys.v31962,
       maskMove983)]⟩,
     ⟨(blockIndex 29), (blockIndex 316), mark29, mark316, template157, [
       (EN.Certificate.SharedKeys.v30371, maskMove472), (EN.Certificate.SharedKeys.v31970,
       maskMove999)]⟩,
     ⟨(blockIndex 29), (blockIndex 317), mark29, mark317, template157, [
       (EN.Certificate.SharedKeys.v30388, maskMove472), (EN.Certificate.SharedKeys.v31985,
       maskMove999)]⟩,
     ⟨(blockIndex 29), (blockIndex 319), mark29, mark319, template157, [
       (EN.Certificate.SharedKeys.v30393, maskMove472), (EN.Certificate.SharedKeys.v31987,
       maskMove999)]⟩,
     ⟨(blockIndex 29), (blockIndex 320), mark29, mark320, template157, [
       (EN.Certificate.SharedKeys.v30380, maskMove472), (EN.Certificate.SharedKeys.v31977,
       maskMove999)]⟩,
     ⟨(blockIndex 29), (blockIndex 322), mark29, mark322, template157, [
       (EN.Certificate.SharedKeys.v30373, maskMove474), (EN.Certificate.SharedKeys.v31937,
       maskMove999)]⟩,
     ⟨(blockIndex 29), (blockIndex 323), mark29, mark323, template157, [
       (EN.Certificate.SharedKeys.v30395, maskMove472), (EN.Certificate.SharedKeys.v31988,
       maskMove999)]⟩,
     ⟨(blockIndex 29), (blockIndex 324), mark29, mark324, template157, [
       (EN.Certificate.SharedKeys.v30391, maskMove474), (EN.Certificate.SharedKeys.v31949,
       maskMove999)]⟩,
     ⟨(blockIndex 29), (blockIndex 326), mark29, mark326, template157, [
       (EN.Certificate.SharedKeys.v30394, maskMove472), (EN.Certificate.SharedKeys.v31957,
       maskMove999)]⟩,
     ⟨(blockIndex 29), (blockIndex 327), mark29, mark327, template158, [
       (EN.Certificate.SharedKeys.v30833, maskMove477), (EN.Certificate.SharedKeys.v32019,
       maskMove1005)]⟩,
     ⟨(blockIndex 29), (blockIndex 328), mark29, mark328, template158, [
       (EN.Certificate.SharedKeys.v30856, maskMove477), (EN.Certificate.SharedKeys.v32023,
       maskMove1005)]⟩,
     ⟨(blockIndex 29), (blockIndex 330), mark29, mark330, template158, [
       (EN.Certificate.SharedKeys.v30861, maskMove477), (EN.Certificate.SharedKeys.v32028,
       maskMove1005)]⟩,
     ⟨(blockIndex 29), (blockIndex 331), mark29, mark331, template158, [
       (EN.Certificate.SharedKeys.v30852, maskMove477), (EN.Certificate.SharedKeys.v31997,
       maskMove1005)]⟩,
     ⟨(blockIndex 29), (blockIndex 332), mark29, mark332, template158, [
       (EN.Certificate.SharedKeys.v30843, maskMove477), (EN.Certificate.SharedKeys.v32026,
       maskMove1007)]⟩,
     ⟨(blockIndex 29), (blockIndex 334), mark29, mark334, template158, [
       (EN.Certificate.SharedKeys.v30835, maskMove479), (EN.Certificate.SharedKeys.v31999,
       maskMove1007)]⟩,
     ⟨(blockIndex 29), (blockIndex 335), mark29, mark335, template158, [
       (EN.Certificate.SharedKeys.v30863, maskMove477), (EN.Certificate.SharedKeys.v32030,
       maskMove1005)]⟩] (by checked_rfl)

end Representatives2944

namespace Representatives2976


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 336), mark29, mark336, template158, [
      (EN.Certificate.SharedKeys.v30859, maskMove479), (EN.Certificate.SharedKeys.v32007,
      maskMove1005)]⟩,
     ⟨(blockIndex 29), (blockIndex 338), mark29, mark338, template158, [
       (EN.Certificate.SharedKeys.v30862, maskMove477), (EN.Certificate.SharedKeys.v32015,
       maskMove1007)]⟩,
     ⟨(blockIndex 30), (blockIndex 30), mark30, mark30, template109, [
       (EN.Certificate.SharedKeys.v02397, maskMove2)]⟩,
     ⟨(blockIndex 30), (blockIndex 31), mark30, mark31, template110, [
       (EN.Certificate.SharedKeys.v05911, maskMove19)]⟩,
     ⟨(blockIndex 30), (blockIndex 32), mark30, mark32, template109, [
       (EN.Certificate.SharedKeys.v02414, maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 33), mark30, mark33, template110, [
       (EN.Certificate.SharedKeys.v05917, maskMove19)]⟩,
     ⟨(blockIndex 30), (blockIndex 34), mark30, mark34, template110, [
       (EN.Certificate.SharedKeys.v05924, maskMove19)]⟩,
     ⟨(blockIndex 30), (blockIndex 35), mark30, mark35, template109, [
       (EN.Certificate.SharedKeys.v02409, maskMove4)]⟩,
     ⟨(blockIndex 30), (blockIndex 36), mark30, mark36, template110, [
       (EN.Certificate.SharedKeys.v05947, maskMove19)]⟩,
     ⟨(blockIndex 30), (blockIndex 37), mark30, mark37, template111, [
       (EN.Certificate.SharedKeys.v06841, maskMove21)]⟩,
     ⟨(blockIndex 30), (blockIndex 38), mark30, mark38, template111, [
       (EN.Certificate.SharedKeys.v06887, maskMove21)]⟩,
     ⟨(blockIndex 30), (blockIndex 39), mark30, mark39, template111, [
       (EN.Certificate.SharedKeys.v06894, maskMove22)]⟩,
     ⟨(blockIndex 30), (blockIndex 40), mark30, mark40, template111, [
       (EN.Certificate.SharedKeys.v06952, maskMove21)]⟩,
     ⟨(blockIndex 30), (blockIndex 41), mark30, mark41, template111, [
       (EN.Certificate.SharedKeys.v06927, maskMove21)]⟩,
     ⟨(blockIndex 30), (blockIndex 42), mark30, mark42, template111, [
       (EN.Certificate.SharedKeys.v06971, maskMove21)]⟩,
     ⟨(blockIndex 30), (blockIndex 43), mark30, mark43, template111, [
       (EN.Certificate.SharedKeys.v06977, maskMove21)]⟩,
     ⟨(blockIndex 30), (blockIndex 44), mark30, mark44, template111, [
       (EN.Certificate.SharedKeys.v06984, maskMove21)]⟩,
     ⟨(blockIndex 30), (blockIndex 45), mark30, mark45, template111, [
       (EN.Certificate.SharedKeys.v06991, maskMove21)]⟩,
     ⟨(blockIndex 30), (blockIndex 54), mark30, mark54, template112, [
       (EN.Certificate.SharedKeys.v02398, maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 55), mark30, mark55, template113, [
       (EN.Certificate.SharedKeys.v05909, maskMove25)]⟩,
     ⟨(blockIndex 30), (blockIndex 56), mark30, mark56, template112, [
       (EN.Certificate.SharedKeys.v02413, maskMove1)]⟩,
     ⟨(blockIndex 30), (blockIndex 57), mark30, mark57, template113, [
       (EN.Certificate.SharedKeys.v05945, maskMove25)]⟩,
     ⟨(blockIndex 30), (blockIndex 58), mark30, mark58, template112, [
       (EN.Certificate.SharedKeys.v02413, maskMove4)]⟩,
     ⟨(blockIndex 30), (blockIndex 59), mark30, mark59, template113, [
       (EN.Certificate.SharedKeys.v05915, maskMove26)]⟩,
     ⟨(blockIndex 30), (blockIndex 60), mark30, mark60, template113, [
       (EN.Certificate.SharedKeys.v05922, maskMove25)]⟩,
     ⟨(blockIndex 30), (blockIndex 61), mark30, mark61, template114, [
       (EN.Certificate.SharedKeys.v06886, maskMove27)]⟩,
     ⟨(blockIndex 30), (blockIndex 62), mark30, mark62, template114, [
       (EN.Certificate.SharedKeys.v06840, maskMove27)]⟩,
     ⟨(blockIndex 30), (blockIndex 63), mark30, mark63, template114, [
       (EN.Certificate.SharedKeys.v06892, maskMove28)]⟩,
     ⟨(blockIndex 30), (blockIndex 64), mark30, mark64, template114, [
       (EN.Certificate.SharedKeys.v06951, maskMove27)]⟩,
     ⟨(blockIndex 30), (blockIndex 65), mark30, mark65, template114, [
       (EN.Certificate.SharedKeys.v06926, maskMove27)]⟩,
     ⟨(blockIndex 30), (blockIndex 66), mark30, mark66, template114, [
       (EN.Certificate.SharedKeys.v06970, maskMove27)]⟩,
     ⟨(blockIndex 30), (blockIndex 67), mark30, mark67, template114, [
       (EN.Certificate.SharedKeys.v06990, maskMove27)]⟩] (by checked_rfl)

end Representatives2976

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives3008


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 68), mark30, mark68, template114, [
      (EN.Certificate.SharedKeys.v06976, maskMove28)]⟩,
     ⟨(blockIndex 30), (blockIndex 69), mark30, mark69, template114, [
       (EN.Certificate.SharedKeys.v06983, maskMove27)]⟩,
     ⟨(blockIndex 30), (blockIndex 70), mark30, mark70, template115, [
       (EN.Certificate.SharedKeys.v08940, maskMove29)]⟩,
     ⟨(blockIndex 30), (blockIndex 71), mark30, mark71, template115, [
       (EN.Certificate.SharedKeys.v08939, maskMove30)]⟩,
     ⟨(blockIndex 30), (blockIndex 72), mark30, mark72, template115, [
       (EN.Certificate.SharedKeys.v08986, maskMove30)]⟩,
     ⟨(blockIndex 30), (blockIndex 73), mark30, mark73, template115, [
       (EN.Certificate.SharedKeys.v09012, maskMove30)]⟩,
     ⟨(blockIndex 30), (blockIndex 74), mark30, mark74, template115, [
       (EN.Certificate.SharedKeys.v09032, maskMove30)]⟩,
     ⟨(blockIndex 30), (blockIndex 75), mark30, mark75, template115, [
       (EN.Certificate.SharedKeys.v09039, maskMove29)]⟩,
     ⟨(blockIndex 30), (blockIndex 76), mark30, mark76, template115, [
       (EN.Certificate.SharedKeys.v09046, maskMove29)]⟩,
     ⟨(blockIndex 30), (blockIndex 77), mark30, mark77, template115, [
       (EN.Certificate.SharedKeys.v09038, maskMove30)]⟩,
     ⟨(blockIndex 30), (blockIndex 78), mark30, mark78, template115, [
       (EN.Certificate.SharedKeys.v09045, maskMove30)]⟩,
     ⟨(blockIndex 30), (blockIndex 79), mark30, mark79, template116, [
       (EN.Certificate.SharedKeys.v09386, maskMove31)]⟩,
     ⟨(blockIndex 30), (blockIndex 80), mark30, mark80, template116, [
       (EN.Certificate.SharedKeys.v09385, maskMove33)]⟩,
     ⟨(blockIndex 30), (blockIndex 81), mark30, mark81, template116, [
       (EN.Certificate.SharedKeys.v09423, maskMove33)]⟩,
     ⟨(blockIndex 30), (blockIndex 82), mark30, mark82, template116, [
       (EN.Certificate.SharedKeys.v09447, maskMove33)]⟩,
     ⟨(blockIndex 30), (blockIndex 83), mark30, mark83, template116, [
       (EN.Certificate.SharedKeys.v09423, maskMove34)]⟩,
     ⟨(blockIndex 30), (blockIndex 84), mark30, mark84, template116, [
       (EN.Certificate.SharedKeys.v09459, maskMove33)]⟩,
     ⟨(blockIndex 30), (blockIndex 85), mark30, mark85, template116, [
       (EN.Certificate.SharedKeys.v09466, maskMove31)]⟩,
     ⟨(blockIndex 30), (blockIndex 86), mark30, mark86, template116, [
       (EN.Certificate.SharedKeys.v09466, maskMove32)]⟩,
     ⟨(blockIndex 30), (blockIndex 87), mark30, mark87, template116, [
       (EN.Certificate.SharedKeys.v09465, maskMove33)]⟩,
     ⟨(blockIndex 30), (blockIndex 88), mark30, mark88, template116, [
       (EN.Certificate.SharedKeys.v09465, maskMove34)]⟩,
     ⟨(blockIndex 30), (blockIndex 97), mark30, mark97, template160, [
       (EN.Certificate.SharedKeys.v02396, maskMove2)]⟩,
     ⟨(blockIndex 30), (blockIndex 98), mark30, mark98, template159, [
       (EN.Certificate.SharedKeys.v05966, maskMove36)]⟩,
     ⟨(blockIndex 30), (blockIndex 100), mark30, mark100, template159, [
       (EN.Certificate.SharedKeys.v05945, maskMove37)]⟩,
     ⟨(blockIndex 30), (blockIndex 101), mark30, mark101, template160, [
       (EN.Certificate.SharedKeys.v02410, maskMove2)]⟩,
     ⟨(blockIndex 30), (blockIndex 102), mark30, mark102, template159, [
       (EN.Certificate.SharedKeys.v05944, maskMove38)]⟩,
     ⟨(blockIndex 30), (blockIndex 103), mark30, mark103, template159, [
       (EN.Certificate.SharedKeys.v05961, maskMove38)]⟩,
     ⟨(blockIndex 30), (blockIndex 104), mark30, mark104, template161, [
       (EN.Certificate.SharedKeys.v06907, maskMove39)]⟩,
     ⟨(blockIndex 30), (blockIndex 105), mark30, mark105, template161, [
       (EN.Certificate.SharedKeys.v06906, maskMove40)]⟩,
     ⟨(blockIndex 30), (blockIndex 106), mark30, mark106, template161, [
       (EN.Certificate.SharedKeys.v06852, maskMove40)]⟩,
     ⟨(blockIndex 30), (blockIndex 107), mark30, mark107, template161, [
       (EN.Certificate.SharedKeys.v06963, maskMove40)]⟩,
     ⟨(blockIndex 30), (blockIndex 108), mark30, mark108, template161, [
       (EN.Certificate.SharedKeys.v06938, maskMove40)]⟩] (by checked_rfl)

end Representatives3008

namespace Representatives3040


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 109), mark30, mark109, template161, [
      (EN.Certificate.SharedKeys.v07008, maskMove40)]⟩,
     ⟨(blockIndex 30), (blockIndex 110), mark30, mark110, template161, [
       (EN.Certificate.SharedKeys.v06990, maskMove39)]⟩,
     ⟨(blockIndex 30), (blockIndex 111), mark30, mark111, template161, [
       (EN.Certificate.SharedKeys.v06989, maskMove40)]⟩,
     ⟨(blockIndex 30), (blockIndex 112), mark30, mark112, template161, [
       (EN.Certificate.SharedKeys.v07002, maskMove40)]⟩,
     ⟨(blockIndex 30), (blockIndex 113), mark30, mark113, template162, [
       (EN.Certificate.SharedKeys.v08947, maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 114), mark30, mark114, template162, [
       (EN.Certificate.SharedKeys.v08993, maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 115), mark30, mark115, template162, [
       (EN.Certificate.SharedKeys.v08960, maskMove42)]⟩,
     ⟨(blockIndex 30), (blockIndex 116), mark30, mark116, template162, [
       (EN.Certificate.SharedKeys.v09019, maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 117), mark30, mark117, template162, [
       (EN.Certificate.SharedKeys.v09053, maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 118), mark30, mark118, template162, [
       (EN.Certificate.SharedKeys.v09039, maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 119), mark30, mark119, template162, [
       (EN.Certificate.SharedKeys.v09060, maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 120), mark30, mark120, template162, [
       (EN.Certificate.SharedKeys.v09066, maskMove42)]⟩,
     ⟨(blockIndex 30), (blockIndex 121), mark30, mark121, template162, [
       (EN.Certificate.SharedKeys.v09073, maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 122), mark30, mark122, template163, [
       (EN.Certificate.SharedKeys.v09393, maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 123), mark30, mark123, template163, [
       (EN.Certificate.SharedKeys.v09430, maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 124), mark30, mark124, template163, [
       (EN.Certificate.SharedKeys.v09399, maskMove45)]⟩,
     ⟨(blockIndex 30), (blockIndex 125), mark30, mark125, template163, [
       (EN.Certificate.SharedKeys.v09454, maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 126), mark30, mark126, template163, [
       (EN.Certificate.SharedKeys.v09437, maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 127), mark30, mark127, template163, [
       (EN.Certificate.SharedKeys.v09473, maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 128), mark30, mark128, template163, [
       (EN.Certificate.SharedKeys.v09466, maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 129), mark30, mark129, template163, [
       (EN.Certificate.SharedKeys.v09479, maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 130), mark30, mark130, template163, [
       (EN.Certificate.SharedKeys.v09485, maskMove45)]⟩,
     ⟨(blockIndex 30), (blockIndex 131), mark30, mark131, template163, [
       (EN.Certificate.SharedKeys.v09490, maskMove46)]⟩,
     ⟨(blockIndex 30), (blockIndex 132), mark30, mark132, template117, [
       (EN.Certificate.SharedKeys.v08991, maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 133), mark30, mark133, template117, [
       (EN.Certificate.SharedKeys.v08945, maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 134), mark30, mark134, template117, [
       (EN.Certificate.SharedKeys.v08959, maskMove48)]⟩,
     ⟨(blockIndex 30), (blockIndex 135), mark30, mark135, template117, [
       (EN.Certificate.SharedKeys.v09017, maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 136), mark30, mark136, template117, [
       (EN.Certificate.SharedKeys.v09051, maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 137), mark30, mark137, template117, [
       (EN.Certificate.SharedKeys.v09065, maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 138), mark30, mark138, template117, [
       (EN.Certificate.SharedKeys.v09037, maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 139), mark30, mark139, template117, [
       (EN.Certificate.SharedKeys.v09058, maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 140), mark30, mark140, template117, [
       (EN.Certificate.SharedKeys.v09071, maskMove47)]⟩] (by checked_rfl)

end Representatives3040

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives3072


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 141), mark30, mark141, template118, [
      (EN.Certificate.SharedKeys.v09428, maskMove49)]⟩,
     ⟨(blockIndex 30), (blockIndex 142), mark30, mark142, template118, [
       (EN.Certificate.SharedKeys.v09391, maskMove49)]⟩,
     ⟨(blockIndex 30), (blockIndex 143), mark30, mark143, template118, [
       (EN.Certificate.SharedKeys.v09398, maskMove50)]⟩,
     ⟨(blockIndex 30), (blockIndex 144), mark30, mark144, template118, [
       (EN.Certificate.SharedKeys.v09452, maskMove49)]⟩,
     ⟨(blockIndex 30), (blockIndex 145), mark30, mark145, template118, [
       (EN.Certificate.SharedKeys.v09434, maskMove51)]⟩,
     ⟨(blockIndex 30), (blockIndex 146), mark30, mark146, template118, [
       (EN.Certificate.SharedKeys.v09471, maskMove49)]⟩,
     ⟨(blockIndex 30), (blockIndex 147), mark30, mark147, template118, [
       (EN.Certificate.SharedKeys.v09484, maskMove49)]⟩,
     ⟨(blockIndex 30), (blockIndex 148), mark30, mark148, template118, [
       (EN.Certificate.SharedKeys.v09464, maskMove49)]⟩,
     ⟨(blockIndex 30), (blockIndex 149), mark30, mark149, template118, [
       (EN.Certificate.SharedKeys.v09477, maskMove51)]⟩,
     ⟨(blockIndex 30), (blockIndex 150), mark30, mark150, template118, [
       (EN.Certificate.SharedKeys.v09489, maskMove52)]⟩,
     ⟨(blockIndex 30), (blockIndex 151), mark30, mark151, template119, [
       (EN.Certificate.SharedKeys.v12160, maskMove53)]⟩,
     ⟨(blockIndex 30), (blockIndex 152), mark30, mark152, template119, [
       (EN.Certificate.SharedKeys.v12159, maskMove54)]⟩,
     ⟨(blockIndex 30), (blockIndex 153), mark30, mark153, template119, [
       (EN.Certificate.SharedKeys.v12171, maskMove57)]⟩,
     ⟨(blockIndex 30), (blockIndex 154), mark30, mark154, template119, [
       (EN.Certificate.SharedKeys.v12190, maskMove54)]⟩,
     ⟨(blockIndex 30), (blockIndex 155), mark30, mark155, template119, [
       (EN.Certificate.SharedKeys.v12202, maskMove54)]⟩,
     ⟨(blockIndex 30), (blockIndex 156), mark30, mark156, template119, [
       (EN.Certificate.SharedKeys.v12208, maskMove53)]⟩,
     ⟨(blockIndex 30), (blockIndex 157), mark30, mark157, template119, [
       (EN.Certificate.SharedKeys.v12215, maskMove53)]⟩,
     ⟨(blockIndex 30), (blockIndex 158), mark30, mark158, template119, [
       (EN.Certificate.SharedKeys.v12207, maskMove56)]⟩,
     ⟨(blockIndex 30), (blockIndex 159), mark30, mark159, template119, [
       (EN.Certificate.SharedKeys.v12214, maskMove54)]⟩,
     ⟨(blockIndex 30), (blockIndex 160), mark30, mark160, template119, [
       (EN.Certificate.SharedKeys.v12221, maskMove54)]⟩,
     ⟨(blockIndex 30), (blockIndex 161), mark30, mark161, template120, [
       (EN.Certificate.SharedKeys.v12254, maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 162), mark30, mark162, template120, [
       (EN.Certificate.SharedKeys.v12253, maskMove61)]⟩,
     ⟨(blockIndex 30), (blockIndex 163), mark30, mark163, template120, [
       (EN.Certificate.SharedKeys.v12259, maskMove67)]⟩,
     ⟨(blockIndex 30), (blockIndex 164), mark30, mark164, template120, [
       (EN.Certificate.SharedKeys.v12269, maskMove61)]⟩,
     ⟨(blockIndex 30), (blockIndex 165), mark30, mark165, template120, [
       (EN.Certificate.SharedKeys.v12259, maskMove68)]⟩,
     ⟨(blockIndex 30), (blockIndex 166), mark30, mark166, template120, [
       (EN.Certificate.SharedKeys.v12274, maskMove61)]⟩,
     ⟨(blockIndex 30), (blockIndex 167), mark30, mark167, template120, [
       (EN.Certificate.SharedKeys.v12280, maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 168), mark30, mark168, template120, [
       (EN.Certificate.SharedKeys.v12280, maskMove59)]⟩,
     ⟨(blockIndex 30), (blockIndex 169), mark30, mark169, template120, [
       (EN.Certificate.SharedKeys.v12279, maskMove65)]⟩,
     ⟨(blockIndex 30), (blockIndex 170), mark30, mark170, template120, [
       (EN.Certificate.SharedKeys.v12279, maskMove66)]⟩,
     ⟨(blockIndex 30), (blockIndex 171), mark30, mark171, template120, [
       (EN.Certificate.SharedKeys.v12284, maskMove73)]⟩,
     ⟨(blockIndex 30), (blockIndex 172), mark30, mark172, template121, [
       (EN.Certificate.SharedKeys.v02335, maskMove0)]⟩] (by checked_rfl)

end Representatives3072

namespace Representatives3104


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 173), mark30, mark173, template122, [
      (EN.Certificate.SharedKeys.v11998, maskMove74)]⟩,
     ⟨(blockIndex 30), (blockIndex 174), mark30, mark174, template121, [
       (EN.Certificate.SharedKeys.v02331, maskMove2)]⟩,
     ⟨(blockIndex 30), (blockIndex 175), mark30, mark175, template122, [
       (EN.Certificate.SharedKeys.v11997, maskMove75)]⟩,
     ⟨(blockIndex 30), (blockIndex 176), mark30, mark176, template121, [
       (EN.Certificate.SharedKeys.v02349, maskMove5)]⟩,
     ⟨(blockIndex 30), (blockIndex 177), mark30, mark177, template122, [
       (EN.Certificate.SharedKeys.v12003, maskMove78)]⟩,
     ⟨(blockIndex 30), (blockIndex 178), mark30, mark178, template121, [
       (EN.Certificate.SharedKeys.v02379, maskMove2)]⟩,
     ⟨(blockIndex 30), (blockIndex 179), mark30, mark179, template122, [
       (EN.Certificate.SharedKeys.v11962, maskMove75)]⟩,
     ⟨(blockIndex 30), (blockIndex 180), mark30, mark180, template121, [
       (EN.Certificate.SharedKeys.v02395, maskMove2)]⟩,
     ⟨(blockIndex 30), (blockIndex 181), mark30, mark181, template122, [
       (EN.Certificate.SharedKeys.v12010, maskMove75)]⟩,
     ⟨(blockIndex 30), (blockIndex 182), mark30, mark182, template121, [
       (EN.Certificate.SharedKeys.v02412, maskMove0)]⟩,
     ⟨(blockIndex 30), (blockIndex 183), mark30, mark183, template122, [
       (EN.Certificate.SharedKeys.v12016, maskMove74)]⟩,
     ⟨(blockIndex 30), (blockIndex 184), mark30, mark184, template121, [
       (EN.Certificate.SharedKeys.v02408, maskMove4)]⟩,
     ⟨(blockIndex 30), (blockIndex 185), mark30, mark185, template122, [
       (EN.Certificate.SharedKeys.v12015, maskMove77)]⟩,
     ⟨(blockIndex 30), (blockIndex 186), mark30, mark186, template122, [
       (EN.Certificate.SharedKeys.v11979, maskMove75)]⟩,
     ⟨(blockIndex 30), (blockIndex 187), mark30, mark187, template123, [
       (EN.Certificate.SharedKeys.v12490, maskMove79)]⟩,
     ⟨(blockIndex 30), (blockIndex 188), mark30, mark188, template123, [
       (EN.Certificate.SharedKeys.v12489, maskMove81)]⟩,
     ⟨(blockIndex 30), (blockIndex 189), mark30, mark189, template123, [
       (EN.Certificate.SharedKeys.v12494, maskMove87)]⟩,
     ⟨(blockIndex 30), (blockIndex 190), mark30, mark190, template123, [
       (EN.Certificate.SharedKeys.v12468, maskMove81)]⟩,
     ⟨(blockIndex 30), (blockIndex 191), mark30, mark191, template123, [
       (EN.Certificate.SharedKeys.v12468, maskMove82)]⟩,
     ⟨(blockIndex 30), (blockIndex 192), mark30, mark192, template123, [
       (EN.Certificate.SharedKeys.v12509, maskMove81)]⟩,
     ⟨(blockIndex 30), (blockIndex 193), mark30, mark193, template123, [
       (EN.Certificate.SharedKeys.v12514, maskMove79)]⟩,
     ⟨(blockIndex 30), (blockIndex 194), mark30, mark194, template123, [
       (EN.Certificate.SharedKeys.v12513, maskMove85)]⟩,
     ⟨(blockIndex 30), (blockIndex 195), mark30, mark195, template123, [
       (EN.Certificate.SharedKeys.v12504, maskMove81)]⟩,
     ⟨(blockIndex 30), (blockIndex 196), mark30, mark196, template124, [
       (EN.Certificate.SharedKeys.v13040, maskMove91)]⟩,
     ⟨(blockIndex 30), (blockIndex 197), mark30, mark197, template124, [
       (EN.Certificate.SharedKeys.v13093, maskMove89)]⟩,
     ⟨(blockIndex 30), (blockIndex 198), mark30, mark198, template124, [
       (EN.Certificate.SharedKeys.v13097, maskMove90)]⟩,
     ⟨(blockIndex 30), (blockIndex 199), mark30, mark199, template124, [
       (EN.Certificate.SharedKeys.v13081, maskMove91)]⟩,
     ⟨(blockIndex 30), (blockIndex 200), mark30, mark200, template124, [
       (EN.Certificate.SharedKeys.v13061, maskMove91)]⟩,
     ⟨(blockIndex 30), (blockIndex 201), mark30, mark201, template124, [
       (EN.Certificate.SharedKeys.v13067, maskMove91)]⟩,
     ⟨(blockIndex 30), (blockIndex 202), mark30, mark202, template124, [
       (EN.Certificate.SharedKeys.v13074, maskMove91)]⟩,
     ⟨(blockIndex 30), (blockIndex 203), mark30, mark203, template124, [
       (EN.Certificate.SharedKeys.v13104, maskMove91)]⟩,
     ⟨(blockIndex 30), (blockIndex 204), mark30, mark204, template124, [
       (EN.Certificate.SharedKeys.v13088, maskMove91)]⟩] (by checked_rfl)

end Representatives3104

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives3136


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 205), mark30, mark205, template125, [
      (EN.Certificate.SharedKeys.v13224, maskMove92)]⟩,
     ⟨(blockIndex 30), (blockIndex 206), mark30, mark206, template125, [
       (EN.Certificate.SharedKeys.v13271, maskMove92)]⟩,
     ⟨(blockIndex 30), (blockIndex 207), mark30, mark207, template125, [
       (EN.Certificate.SharedKeys.v13278, maskMove93)]⟩,
     ⟨(blockIndex 30), (blockIndex 208), mark30, mark208, template125, [
       (EN.Certificate.SharedKeys.v13310, maskMove92)]⟩,
     ⟨(blockIndex 30), (blockIndex 209), mark30, mark209, template125, [
       (EN.Certificate.SharedKeys.v13180, maskMove92)]⟩,
     ⟨(blockIndex 30), (blockIndex 210), mark30, mark210, template125, [
       (EN.Certificate.SharedKeys.v13367, maskMove92)]⟩,
     ⟨(blockIndex 30), (blockIndex 211), mark30, mark211, template125, [
       (EN.Certificate.SharedKeys.v13373, maskMove92)]⟩,
     ⟨(blockIndex 30), (blockIndex 212), mark30, mark212, template125, [
       (EN.Certificate.SharedKeys.v13335, maskMove92)]⟩,
     ⟨(blockIndex 30), (blockIndex 213), mark30, mark213, template125, [
       (EN.Certificate.SharedKeys.v13380, maskMove92)]⟩,
     ⟨(blockIndex 30), (blockIndex 214), mark30, mark214, template125, [
       (EN.Certificate.SharedKeys.v13354, maskMove92)]⟩,
     ⟨(blockIndex 30), (blockIndex 215), mark30, mark215, template126, [
       (EN.Certificate.SharedKeys.v13092, maskMove96)]⟩,
     ⟨(blockIndex 30), (blockIndex 216), mark30, mark216, template126, [
       (EN.Certificate.SharedKeys.v13037, maskMove96)]⟩,
     ⟨(blockIndex 30), (blockIndex 217), mark30, mark217, template126, [
       (EN.Certificate.SharedKeys.v13096, maskMove95)]⟩,
     ⟨(blockIndex 30), (blockIndex 218), mark30, mark218, template126, [
       (EN.Certificate.SharedKeys.v13078, maskMove96)]⟩,
     ⟨(blockIndex 30), (blockIndex 219), mark30, mark219, template126, [
       (EN.Certificate.SharedKeys.v13058, maskMove96)]⟩,
     ⟨(blockIndex 30), (blockIndex 220), mark30, mark220, template126, [
       (EN.Certificate.SharedKeys.v13101, maskMove96)]⟩,
     ⟨(blockIndex 30), (blockIndex 221), mark30, mark221, template126, [
       (EN.Certificate.SharedKeys.v13064, maskMove97)]⟩,
     ⟨(blockIndex 30), (blockIndex 222), mark30, mark222, template126, [
       (EN.Certificate.SharedKeys.v13071, maskMove96)]⟩,
     ⟨(blockIndex 30), (blockIndex 223), mark30, mark223, template126, [
       (EN.Certificate.SharedKeys.v13085, maskMove96)]⟩,
     ⟨(blockIndex 30), (blockIndex 224), mark30, mark224, template127, [
       (EN.Certificate.SharedKeys.v13270, maskMove98)]⟩,
     ⟨(blockIndex 30), (blockIndex 225), mark30, mark225, template127, [
       (EN.Certificate.SharedKeys.v13223, maskMove98)]⟩,
     ⟨(blockIndex 30), (blockIndex 226), mark30, mark226, template127, [
       (EN.Certificate.SharedKeys.v13276, maskMove99)]⟩,
     ⟨(blockIndex 30), (blockIndex 227), mark30, mark227, template127, [
       (EN.Certificate.SharedKeys.v13309, maskMove98)]⟩,
     ⟨(blockIndex 30), (blockIndex 228), mark30, mark228, template127, [
       (EN.Certificate.SharedKeys.v13179, maskMove98)]⟩,
     ⟨(blockIndex 30), (blockIndex 229), mark30, mark229, template127, [
       (EN.Certificate.SharedKeys.v13366, maskMove98)]⟩,
     ⟨(blockIndex 30), (blockIndex 230), mark30, mark230, template127, [
       (EN.Certificate.SharedKeys.v13379, maskMove98)]⟩,
     ⟨(blockIndex 30), (blockIndex 231), mark30, mark231, template127, [
       (EN.Certificate.SharedKeys.v13372, maskMove99)]⟩,
     ⟨(blockIndex 30), (blockIndex 232), mark30, mark232, template127, [
       (EN.Certificate.SharedKeys.v13334, maskMove98)]⟩,
     ⟨(blockIndex 30), (blockIndex 233), mark30, mark233, template127, [
       (EN.Certificate.SharedKeys.v13353, maskMove98)]⟩,
     ⟨(blockIndex 30), (blockIndex 234), mark30, mark234, template128, [
       (EN.Certificate.SharedKeys.v13878, maskMove100)]⟩,
     ⟨(blockIndex 30), (blockIndex 235), mark30, mark235, template128, [
       (EN.Certificate.SharedKeys.v13877, maskMove101)]⟩,
     ⟨(blockIndex 30), (blockIndex 236), mark30, mark236, template128, [
       (EN.Certificate.SharedKeys.v13923, maskMove101)]⟩] (by checked_rfl)

end Representatives3136

namespace Representatives3168


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 237), mark30, mark237, template128, [
      (EN.Certificate.SharedKeys.v13955, maskMove101)]⟩,
     ⟨(blockIndex 30), (blockIndex 238), mark30, mark238, template128, [
       (EN.Certificate.SharedKeys.v14028, maskMove101)]⟩,
     ⟨(blockIndex 30), (blockIndex 239), mark30, mark239, template128, [
       (EN.Certificate.SharedKeys.v14035, maskMove100)]⟩,
     ⟨(blockIndex 30), (blockIndex 240), mark30, mark240, template128, [
       (EN.Certificate.SharedKeys.v13989, maskMove100)]⟩,
     ⟨(blockIndex 30), (blockIndex 241), mark30, mark241, template128, [
       (EN.Certificate.SharedKeys.v14034, maskMove101)]⟩,
     ⟨(blockIndex 30), (blockIndex 242), mark30, mark242, template128, [
       (EN.Certificate.SharedKeys.v13988, maskMove101)]⟩,
     ⟨(blockIndex 30), (blockIndex 243), mark30, mark243, template128, [
       (EN.Certificate.SharedKeys.v14015, maskMove101)]⟩,
     ⟨(blockIndex 30), (blockIndex 244), mark30, mark244, template129, [
       (EN.Certificate.SharedKeys.v14154, maskMove102)]⟩,
     ⟨(blockIndex 30), (blockIndex 245), mark30, mark245, template129, [
       (EN.Certificate.SharedKeys.v14153, maskMove103)]⟩,
     ⟨(blockIndex 30), (blockIndex 246), mark30, mark246, template129, [
       (EN.Certificate.SharedKeys.v14199, maskMove103)]⟩,
     ⟨(blockIndex 30), (blockIndex 247), mark30, mark247, template129, [
       (EN.Certificate.SharedKeys.v14231, maskMove103)]⟩,
     ⟨(blockIndex 30), (blockIndex 248), mark30, mark248, template129, [
       (EN.Certificate.SharedKeys.v14092, maskMove103)]⟩,
     ⟨(blockIndex 30), (blockIndex 249), mark30, mark249, template129, [
       (EN.Certificate.SharedKeys.v14304, maskMove103)]⟩,
     ⟨(blockIndex 30), (blockIndex 250), mark30, mark250, template129, [
       (EN.Certificate.SharedKeys.v14311, maskMove102)]⟩,
     ⟨(blockIndex 30), (blockIndex 251), mark30, mark251, template129, [
       (EN.Certificate.SharedKeys.v14265, maskMove102)]⟩,
     ⟨(blockIndex 30), (blockIndex 252), mark30, mark252, template129, [
       (EN.Certificate.SharedKeys.v14310, maskMove103)]⟩,
     ⟨(blockIndex 30), (blockIndex 253), mark30, mark253, template129, [
       (EN.Certificate.SharedKeys.v14264, maskMove103)]⟩,
     ⟨(blockIndex 30), (blockIndex 254), mark30, mark254, template129, [
       (EN.Certificate.SharedKeys.v14291, maskMove103)]⟩,
     ⟨(blockIndex 30), (blockIndex 255), mark30, mark255, template164, [
       (EN.Certificate.SharedKeys.v13101, maskMove104)]⟩,
     ⟨(blockIndex 30), (blockIndex 256), mark30, mark256, template164, [
       (EN.Certificate.SharedKeys.v13100, maskMove105)]⟩,
     ⟨(blockIndex 30), (blockIndex 257), mark30, mark257, template164, [
       (EN.Certificate.SharedKeys.v13053, maskMove107)]⟩,
     ⟨(blockIndex 30), (blockIndex 258), mark30, mark258, template164, [
       (EN.Certificate.SharedKeys.v13123, maskMove105)]⟩,
     ⟨(blockIndex 30), (blockIndex 259), mark30, mark259, template164, [
       (EN.Certificate.SharedKeys.v13137, maskMove107)]⟩,
     ⟨(blockIndex 30), (blockIndex 260), mark30, mark260, template164, [
       (EN.Certificate.SharedKeys.v13101, maskMove106)]⟩,
     ⟨(blockIndex 30), (blockIndex 261), mark30, mark261, template164, [
       (EN.Certificate.SharedKeys.v13100, maskMove107)]⟩,
     ⟨(blockIndex 30), (blockIndex 262), mark30, mark262, template164, [
       (EN.Certificate.SharedKeys.v13123, maskMove107)]⟩,
     ⟨(blockIndex 30), (blockIndex 263), mark30, mark263, template164, [
       (EN.Certificate.SharedKeys.v13133, maskMove107)]⟩,
     ⟨(blockIndex 30), (blockIndex 264), mark30, mark264, template165, [
       (EN.Certificate.SharedKeys.v13284, maskMove108)]⟩,
     ⟨(blockIndex 30), (blockIndex 265), mark30, mark265, template165, [
       (EN.Certificate.SharedKeys.v13283, maskMove109)]⟩,
     ⟨(blockIndex 30), (blockIndex 266), mark30, mark266, template165, [
       (EN.Certificate.SharedKeys.v13229, maskMove109)]⟩,
     ⟨(blockIndex 30), (blockIndex 267), mark30, mark267, template165, [
       (EN.Certificate.SharedKeys.v13315, maskMove109)]⟩,
     ⟨(blockIndex 30), (blockIndex 268), mark30, mark268, template165, [
       (EN.Certificate.SharedKeys.v13185, maskMove109)]⟩] (by checked_rfl)

end Representatives3168

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives3200


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 269), mark30, mark269, template165, [
      (EN.Certificate.SharedKeys.v13385, maskMove109)]⟩,
     ⟨(blockIndex 30), (blockIndex 270), mark30, mark270, template165, [
       (EN.Certificate.SharedKeys.v13379, maskMove108)]⟩,
     ⟨(blockIndex 30), (blockIndex 271), mark30, mark271, template165, [
       (EN.Certificate.SharedKeys.v13378, maskMove109)]⟩,
     ⟨(blockIndex 30), (blockIndex 272), mark30, mark272, template165, [
       (EN.Certificate.SharedKeys.v13340, maskMove109)]⟩,
     ⟨(blockIndex 30), (blockIndex 273), mark30, mark273, template165, [
       (EN.Certificate.SharedKeys.v13359, maskMove109)]⟩,
     ⟨(blockIndex 30), (blockIndex 274), mark30, mark274, template166, [
       (EN.Certificate.SharedKeys.v13885, maskMove110)]⟩,
     ⟨(blockIndex 30), (blockIndex 275), mark30, mark275, template166, [
       (EN.Certificate.SharedKeys.v13930, maskMove110)]⟩,
     ⟨(blockIndex 30), (blockIndex 276), mark30, mark276, template166, [
       (EN.Certificate.SharedKeys.v13891, maskMove111)]⟩,
     ⟨(blockIndex 30), (blockIndex 277), mark30, mark277, template166, [
       (EN.Certificate.SharedKeys.v13962, maskMove110)]⟩,
     ⟨(blockIndex 30), (blockIndex 278), mark30, mark278, template166, [
       (EN.Certificate.SharedKeys.v14042, maskMove110)]⟩,
     ⟨(blockIndex 30), (blockIndex 279), mark30, mark279, template166, [
       (EN.Certificate.SharedKeys.v14035, maskMove110)]⟩,
     ⟨(blockIndex 30), (blockIndex 280), mark30, mark280, template166, [
       (EN.Certificate.SharedKeys.v13996, maskMove110)]⟩,
     ⟨(blockIndex 30), (blockIndex 281), mark30, mark281, template166, [
       (EN.Certificate.SharedKeys.v14048, maskMove111)]⟩,
     ⟨(blockIndex 30), (blockIndex 282), mark30, mark282, template166, [
       (EN.Certificate.SharedKeys.v14002, maskMove111)]⟩,
     ⟨(blockIndex 30), (blockIndex 283), mark30, mark283, template166, [
       (EN.Certificate.SharedKeys.v14022, maskMove110)]⟩,
     ⟨(blockIndex 30), (blockIndex 284), mark30, mark284, template167, [
       (EN.Certificate.SharedKeys.v14161, maskMove112)]⟩,
     ⟨(blockIndex 30), (blockIndex 285), mark30, mark285, template167, [
       (EN.Certificate.SharedKeys.v14206, maskMove112)]⟩,
     ⟨(blockIndex 30), (blockIndex 286), mark30, mark286, template167, [
       (EN.Certificate.SharedKeys.v14167, maskMove113)]⟩,
     ⟨(blockIndex 30), (blockIndex 287), mark30, mark287, template167, [
       (EN.Certificate.SharedKeys.v14238, maskMove112)]⟩,
     ⟨(blockIndex 30), (blockIndex 288), mark30, mark288, template167, [
       (EN.Certificate.SharedKeys.v14099, maskMove112)]⟩,
     ⟨(blockIndex 30), (blockIndex 289), mark30, mark289, template167, [
       (EN.Certificate.SharedKeys.v14318, maskMove112)]⟩,
     ⟨(blockIndex 30), (blockIndex 290), mark30, mark290, template167, [
       (EN.Certificate.SharedKeys.v14311, maskMove112)]⟩,
     ⟨(blockIndex 30), (blockIndex 291), mark30, mark291, template167, [
       (EN.Certificate.SharedKeys.v14272, maskMove112)]⟩,
     ⟨(blockIndex 30), (blockIndex 292), mark30, mark292, template167, [
       (EN.Certificate.SharedKeys.v14324, maskMove113)]⟩,
     ⟨(blockIndex 30), (blockIndex 293), mark30, mark293, template167, [
       (EN.Certificate.SharedKeys.v14278, maskMove113)]⟩,
     ⟨(blockIndex 30), (blockIndex 294), mark30, mark294, template167, [
       (EN.Certificate.SharedKeys.v14298, maskMove112)]⟩,
     ⟨(blockIndex 30), (blockIndex 295), mark30, mark295, template130, [
       (EN.Certificate.SharedKeys.v13928, maskMove114)]⟩,
     ⟨(blockIndex 30), (blockIndex 296), mark30, mark296, template130, [
       (EN.Certificate.SharedKeys.v13883, maskMove114)]⟩,
     ⟨(blockIndex 30), (blockIndex 297), mark30, mark297, template130, [
       (EN.Certificate.SharedKeys.v13890, maskMove115)]⟩,
     ⟨(blockIndex 30), (blockIndex 298), mark30, mark298, template130, [
       (EN.Certificate.SharedKeys.v13960, maskMove114)]⟩,
     ⟨(blockIndex 30), (blockIndex 299), mark30, mark299, template130, [
       (EN.Certificate.SharedKeys.v14040, maskMove114)]⟩,
     ⟨(blockIndex 30), (blockIndex 300), mark30, mark300, template130, [
       (EN.Certificate.SharedKeys.v14047, maskMove114)]⟩] (by checked_rfl)

end Representatives3200

namespace Representatives3232


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 301), mark30, mark301, template130, [
      (EN.Certificate.SharedKeys.v14033, maskMove114)]⟩,
     ⟨(blockIndex 30), (blockIndex 302), mark30, mark302, template130, [
       (EN.Certificate.SharedKeys.v13994, maskMove114)]⟩,
     ⟨(blockIndex 30), (blockIndex 303), mark30, mark303, template130, [
       (EN.Certificate.SharedKeys.v14001, maskMove115)]⟩,
     ⟨(blockIndex 30), (blockIndex 304), mark30, mark304, template130, [
       (EN.Certificate.SharedKeys.v14020, maskMove114)]⟩,
     ⟨(blockIndex 30), (blockIndex 305), mark30, mark305, template131, [
       (EN.Certificate.SharedKeys.v14204, maskMove116)]⟩,
     ⟨(blockIndex 30), (blockIndex 306), mark30, mark306, template131, [
       (EN.Certificate.SharedKeys.v14159, maskMove116)]⟩,
     ⟨(blockIndex 30), (blockIndex 307), mark30, mark307, template131, [
       (EN.Certificate.SharedKeys.v14166, maskMove117)]⟩,
     ⟨(blockIndex 30), (blockIndex 308), mark30, mark308, template131, [
       (EN.Certificate.SharedKeys.v14236, maskMove116)]⟩,
     ⟨(blockIndex 30), (blockIndex 309), mark30, mark309, template131, [
       (EN.Certificate.SharedKeys.v14097, maskMove116)]⟩,
     ⟨(blockIndex 30), (blockIndex 310), mark30, mark310, template131, [
       (EN.Certificate.SharedKeys.v14316, maskMove116)]⟩,
     ⟨(blockIndex 30), (blockIndex 311), mark30, mark311, template131, [
       (EN.Certificate.SharedKeys.v14323, maskMove116)]⟩,
     ⟨(blockIndex 30), (blockIndex 312), mark30, mark312, template131, [
       (EN.Certificate.SharedKeys.v14309, maskMove116)]⟩,
     ⟨(blockIndex 30), (blockIndex 313), mark30, mark313, template131, [
       (EN.Certificate.SharedKeys.v14270, maskMove116)]⟩,
     ⟨(blockIndex 30), (blockIndex 314), mark30, mark314, template131, [
       (EN.Certificate.SharedKeys.v14277, maskMove117)]⟩,
     ⟨(blockIndex 30), (blockIndex 315), mark30, mark315, template131, [
       (EN.Certificate.SharedKeys.v14296, maskMove116)]⟩,
     ⟨(blockIndex 30), (blockIndex 316), mark30, mark316, template132, [
       (EN.Certificate.SharedKeys.v14365, maskMove118)]⟩,
     ⟨(blockIndex 30), (blockIndex 317), mark30, mark317, template132, [
       (EN.Certificate.SharedKeys.v14364, maskMove119)]⟩,
     ⟨(blockIndex 30), (blockIndex 318), mark30, mark318, template132, [
       (EN.Certificate.SharedKeys.v14370, maskMove122)]⟩,
     ⟨(blockIndex 30), (blockIndex 319), mark30, mark319, template132, [
       (EN.Certificate.SharedKeys.v14386, maskMove119)]⟩,
     ⟨(blockIndex 30), (blockIndex 320), mark30, mark320, template132, [
       (EN.Certificate.SharedKeys.v14392, maskMove119)]⟩,
     ⟨(blockIndex 30), (blockIndex 321), mark30, mark321, template132, [
       (EN.Certificate.SharedKeys.v14397, maskMove118)]⟩,
     ⟨(blockIndex 30), (blockIndex 322), mark30, mark322, template132, [
       (EN.Certificate.SharedKeys.v14365, maskMove123)]⟩,
     ⟨(blockIndex 30), (blockIndex 323), mark30, mark323, template132, [
       (EN.Certificate.SharedKeys.v14396, maskMove121)]⟩,
     ⟨(blockIndex 30), (blockIndex 324), mark30, mark324, template132, [
       (EN.Certificate.SharedKeys.v14364, maskMove124)]⟩,
     ⟨(blockIndex 30), (blockIndex 325), mark30, mark325, template132, [
       (EN.Certificate.SharedKeys.v14370, maskMove127)]⟩,
     ⟨(blockIndex 30), (blockIndex 326), mark30, mark326, template132, [
       (EN.Certificate.SharedKeys.v14386, maskMove124)]⟩,
     ⟨(blockIndex 30), (blockIndex 327), mark30, mark327, template133, [
       (EN.Certificate.SharedKeys.v14457, maskMove128)]⟩,
     ⟨(blockIndex 30), (blockIndex 328), mark30, mark328, template133, [
       (EN.Certificate.SharedKeys.v14456, maskMove129)]⟩,
     ⟨(blockIndex 30), (blockIndex 329), mark30, mark329, template133, [
       (EN.Certificate.SharedKeys.v14462, maskMove132)]⟩,
     ⟨(blockIndex 30), (blockIndex 330), mark30, mark330, template133, [
       (EN.Certificate.SharedKeys.v14478, maskMove129)]⟩,
     ⟨(blockIndex 30), (blockIndex 331), mark30, mark331, template133, [
       (EN.Certificate.SharedKeys.v14417, maskMove129)]⟩,
     ⟨(blockIndex 30), (blockIndex 332), mark30, mark332, template133, [
       (EN.Certificate.SharedKeys.v14484, maskMove129)]⟩] (by checked_rfl)

end Representatives3232

end EN.Certificate.ReplayFlagActions.Block341
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives3264


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 333), mark30, mark333, template133, [
      (EN.Certificate.SharedKeys.v14489, maskMove128)]⟩,
     ⟨(blockIndex 30), (blockIndex 334), mark30, mark334, template133, [
       (EN.Certificate.SharedKeys.v14457, maskMove133)]⟩,
     ⟨(blockIndex 30), (blockIndex 335), mark30, mark335, template133, [
       (EN.Certificate.SharedKeys.v14488, maskMove131)]⟩,
     ⟨(blockIndex 30), (blockIndex 336), mark30, mark336, template133, [
       (EN.Certificate.SharedKeys.v14456, maskMove134)]⟩,
     ⟨(blockIndex 30), (blockIndex 337), mark30, mark337, template133, [
       (EN.Certificate.SharedKeys.v14462, maskMove137)]⟩,
     ⟨(blockIndex 30), (blockIndex 338), mark30, mark338, template133, [
       (EN.Certificate.SharedKeys.v14478, maskMove134)]⟩,
     ⟨(blockIndex 31), (blockIndex 31), mark31, mark31, template134, [
       (EN.Certificate.SharedKeys.v16491, maskMove149), (EN.Certificate.SharedKeys.v24318,
       maskMove686)]⟩,
     ⟨(blockIndex 31), (blockIndex 33), mark31, mark33, template134, [
       (EN.Certificate.SharedKeys.v16492, maskMove149), (EN.Certificate.SharedKeys.v24319,
       maskMove686)]⟩,
     ⟨(blockIndex 31), (blockIndex 34), mark31, mark34, template134, [
       (EN.Certificate.SharedKeys.v16493, maskMove150), (EN.Certificate.SharedKeys.v24314,
       maskMove687)]⟩,
     ⟨(blockIndex 31), (blockIndex 35), mark31, mark35, template135, [
       (EN.Certificate.SharedKeys.v05947, maskMove19)]⟩,
     ⟨(blockIndex 31), (blockIndex 36), mark31, mark36, template134, [
       (EN.Certificate.SharedKeys.v16497, maskMove149), (EN.Certificate.SharedKeys.v24321,
       maskMove686)]⟩,
     ⟨(blockIndex 31), (blockIndex 37), mark31, mark37, template136, [
       (EN.Certificate.SharedKeys.v17255, maskMove154), (EN.Certificate.SharedKeys.v24369,
       maskMove688)]⟩,
     ⟨(blockIndex 31), (blockIndex 38), mark31, mark38, template136, [
       (EN.Certificate.SharedKeys.v17263, maskMove152), (EN.Certificate.SharedKeys.v24385,
       maskMove688)]⟩,
     ⟨(blockIndex 31), (blockIndex 39), mark31, mark39, template136, [
       (EN.Certificate.SharedKeys.v17264, maskMove153), (EN.Certificate.SharedKeys.v24386,
       maskMove689)]⟩,
     ⟨(blockIndex 31), (blockIndex 40), mark31, mark40, template136, [
       (EN.Certificate.SharedKeys.v17266, maskMove154), (EN.Certificate.SharedKeys.v24392,
       maskMove688)]⟩,
     ⟨(blockIndex 31), (blockIndex 41), mark31, mark41, template136, [
       (EN.Certificate.SharedKeys.v17265, maskMove154), (EN.Certificate.SharedKeys.v24377,
       maskMove688)]⟩,
     ⟨(blockIndex 31), (blockIndex 42), mark31, mark42, template136, [
       (EN.Certificate.SharedKeys.v17259, maskMove154), (EN.Certificate.SharedKeys.v24401,
       maskMove688)]⟩,
     ⟨(blockIndex 31), (blockIndex 43), mark31, mark43, template136, [
       (EN.Certificate.SharedKeys.v17260, maskMove154), (EN.Certificate.SharedKeys.v24402,
       maskMove688)]⟩,
     ⟨(blockIndex 31), (blockIndex 44), mark31, mark44, template136, [
       (EN.Certificate.SharedKeys.v17261, maskMove154), (EN.Certificate.SharedKeys.v24397,
       maskMove688)]⟩,
     ⟨(blockIndex 31), (blockIndex 45), mark31, mark45, template136, [
       (EN.Certificate.SharedKeys.v17267, maskMove154), (EN.Certificate.SharedKeys.v24405,
       maskMove688)]⟩,
     ⟨(blockIndex 31), (blockIndex 55), mark31, mark55, template138, [
       (EN.Certificate.SharedKeys.v18374, maskMove164), (EN.Certificate.SharedKeys.v26048,
       maskMove696)]⟩,
     ⟨(blockIndex 31), (blockIndex 56), mark31, mark56, template137, [
       (EN.Certificate.SharedKeys.v05915, maskMove20)]⟩,
     ⟨(blockIndex 31), (blockIndex 57), mark31, mark57, template138, [
       (EN.Certificate.SharedKeys.v18376, maskMove163), (EN.Certificate.SharedKeys.v26050,
       maskMove696)]⟩,
     ⟨(blockIndex 31), (blockIndex 59), mark31, mark59, template138, [
       (EN.Certificate.SharedKeys.v18376, maskMove164), (EN.Certificate.SharedKeys.v26050,
       maskMove697)]⟩,
     ⟨(blockIndex 31), (blockIndex 60), mark31, mark60, template138, [
       (EN.Certificate.SharedKeys.v18377, maskMove164), (EN.Certificate.SharedKeys.v26049,
       maskMove697)]⟩,
     ⟨(blockIndex 31), (blockIndex 61), mark31, mark61, template139, [
       (EN.Certificate.SharedKeys.v18562, maskMove165), (EN.Certificate.SharedKeys.v26221,
       maskMove698)]⟩,
     ⟨(blockIndex 31), (blockIndex 62), mark31, mark62, template139, [
       (EN.Certificate.SharedKeys.v18571, maskMove165), (EN.Certificate.SharedKeys.v26231,
       maskMove698)]⟩,
     ⟨(blockIndex 31), (blockIndex 63), mark31, mark63, template139, [
       (EN.Certificate.SharedKeys.v18579, maskMove165), (EN.Certificate.SharedKeys.v26248,
       maskMove698)]⟩,
     ⟨(blockIndex 31), (blockIndex 64), mark31, mark64, template139, [
       (EN.Certificate.SharedKeys.v18592, maskMove165), (EN.Certificate.SharedKeys.v26255,
       maskMove698)]⟩,
     ⟨(blockIndex 31), (blockIndex 65), mark31, mark65, template139, [
       (EN.Certificate.SharedKeys.v18586, maskMove165), (EN.Certificate.SharedKeys.v26240,
       maskMove698)]⟩,
     ⟨(blockIndex 31), (blockIndex 66), mark31, mark66, template139, [
       (EN.Certificate.SharedKeys.v18597, maskMove165), (EN.Certificate.SharedKeys.v26261,
       maskMove698)]⟩,
     ⟨(blockIndex 31), (blockIndex 67), mark31, mark67, template139, [
       (EN.Certificate.SharedKeys.v18598, maskMove165), (EN.Certificate.SharedKeys.v26263,
       maskMove698)]⟩] (by checked_rfl)

end Representatives3264

namespace Representatives3296


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 68), mark31, mark68, template139, [
      (EN.Certificate.SharedKeys.v18600, maskMove165), (EN.Certificate.SharedKeys.v26265,
      maskMove698)]⟩,
     ⟨(blockIndex 31), (blockIndex 69), mark31, mark69, template139, [
       (EN.Certificate.SharedKeys.v18601, maskMove165), (EN.Certificate.SharedKeys.v26264,
       maskMove698)]⟩,
     ⟨(blockIndex 31), (blockIndex 70), mark31, mark70, template140, [
       (EN.Certificate.SharedKeys.v18558, maskMove174), (EN.Certificate.SharedKeys.v26778,
       maskMove703)]⟩,
     ⟨(blockIndex 31), (blockIndex 71), mark31, mark71, template140, [
       (EN.Certificate.SharedKeys.v18571, maskMove174), (EN.Certificate.SharedKeys.v26788,
       maskMove703)]⟩,
     ⟨(blockIndex 31), (blockIndex 72), mark31, mark72, template140, [
       (EN.Certificate.SharedKeys.v18572, maskMove174), (EN.Certificate.SharedKeys.v26797,
       maskMove703)]⟩,
     ⟨(blockIndex 31), (blockIndex 73), mark31, mark73, template140, [
       (EN.Certificate.SharedKeys.v18573, maskMove174), (EN.Certificate.SharedKeys.v26805,
       maskMove703)]⟩,
     ⟨(blockIndex 31), (blockIndex 74), mark31, mark74, template140, [
       (EN.Certificate.SharedKeys.v18567, maskMove174), (EN.Certificate.SharedKeys.v26818,
       maskMove703)]⟩,
     ⟨(blockIndex 31), (blockIndex 75), mark31, mark75, template140, [
       (EN.Certificate.SharedKeys.v18568, maskMove174), (EN.Certificate.SharedKeys.v26819,
       maskMove703)]⟩,
     ⟨(blockIndex 31), (blockIndex 76), mark31, mark76, template140, [
       (EN.Certificate.SharedKeys.v18569, maskMove174), (EN.Certificate.SharedKeys.v26812,
       maskMove703)]⟩,
     ⟨(blockIndex 31), (blockIndex 77), mark31, mark77, template140, [
       (EN.Certificate.SharedKeys.v18574, maskMove174), (EN.Certificate.SharedKeys.v26823,
       maskMove703)]⟩,
     ⟨(blockIndex 31), (blockIndex 78), mark31, mark78, template140, [
       (EN.Certificate.SharedKeys.v18575, maskMove174), (EN.Certificate.SharedKeys.v26821,
       maskMove703)]⟩,
     ⟨(blockIndex 31), (blockIndex 79), mark31, mark79, template141, [
       (EN.Certificate.SharedKeys.v19356, maskMove178), (EN.Certificate.SharedKeys.v26911,
       maskMove705)]⟩,
     ⟨(blockIndex 31), (blockIndex 80), mark31, mark80, template141, [
       (EN.Certificate.SharedKeys.v19363, maskMove176), (EN.Certificate.SharedKeys.v26932,
       maskMove705)]⟩,
     ⟨(blockIndex 31), (blockIndex 81), mark31, mark81, template141, [
       (EN.Certificate.SharedKeys.v19364, maskMove178), (EN.Certificate.SharedKeys.v26941,
       maskMove705)]⟩,
     ⟨(blockIndex 31), (blockIndex 82), mark31, mark82, template141, [
       (EN.Certificate.SharedKeys.v19365, maskMove178), (EN.Certificate.SharedKeys.v26949,
       maskMove705)]⟩,
     ⟨(blockIndex 31), (blockIndex 83), mark31, mark83, template141, [
       (EN.Certificate.SharedKeys.v19364, maskMove179), (EN.Certificate.SharedKeys.v26922,
       maskMove705)]⟩,
     ⟨(blockIndex 31), (blockIndex 84), mark31, mark84, template141, [
       (EN.Certificate.SharedKeys.v19360, maskMove178), (EN.Certificate.SharedKeys.v26962,
       maskMove705)]⟩,
     ⟨(blockIndex 31), (blockIndex 85), mark31, mark85, template141, [
       (EN.Certificate.SharedKeys.v19361, maskMove178), (EN.Certificate.SharedKeys.v26963,
       maskMove705)]⟩,
     ⟨(blockIndex 31), (blockIndex 86), mark31, mark86, template141, [
       (EN.Certificate.SharedKeys.v19361, maskMove179), (EN.Certificate.SharedKeys.v26956,
       maskMove705)]⟩,
     ⟨(blockIndex 31), (blockIndex 87), mark31, mark87, template141, [
       (EN.Certificate.SharedKeys.v19366, maskMove178), (EN.Certificate.SharedKeys.v26967,
       maskMove705)]⟩,
     ⟨(blockIndex 31), (blockIndex 88), mark31, mark88, template141, [
       (EN.Certificate.SharedKeys.v19366, maskMove179), (EN.Certificate.SharedKeys.v26965,
       maskMove705)]⟩,
     ⟨(blockIndex 31), (blockIndex 97), mark31, mark97, template169, [
       (EN.Certificate.SharedKeys.v05908, maskMove19)]⟩,
     ⟨(blockIndex 31), (blockIndex 98), mark31, mark98, template168, [
       (EN.Certificate.SharedKeys.v18380, maskMove198), (EN.Certificate.SharedKeys.v26057,
       maskMove718)]⟩,
     ⟨(blockIndex 31), (blockIndex 102), mark31, mark102, template168, [
       (EN.Certificate.SharedKeys.v18382, maskMove200), (EN.Certificate.SharedKeys.v26058,
       maskMove718)]⟩,
     ⟨(blockIndex 31), (blockIndex 103), mark31, mark103, template168, [
       (EN.Certificate.SharedKeys.v18383, maskMove199), (EN.Certificate.SharedKeys.v26055,
       maskMove719)]⟩,
     ⟨(blockIndex 31), (blockIndex 104), mark31, mark104, template170, [
       (EN.Certificate.SharedKeys.v18563, maskMove201), (EN.Certificate.SharedKeys.v26223,
       maskMove720)]⟩,
     ⟨(blockIndex 31), (blockIndex 105), mark31, mark105, template170, [
       (EN.Certificate.SharedKeys.v18580, maskMove201), (EN.Certificate.SharedKeys.v26250,
       maskMove720)]⟩,
     ⟨(blockIndex 31), (blockIndex 106), mark31, mark106, template170, [
       (EN.Certificate.SharedKeys.v18572, maskMove201), (EN.Certificate.SharedKeys.v26233,
       maskMove720)]⟩,
     ⟨(blockIndex 31), (blockIndex 107), mark31, mark107, template170, [
       (EN.Certificate.SharedKeys.v18593, maskMove201), (EN.Certificate.SharedKeys.v26257,
       maskMove720)]⟩,
     ⟨(blockIndex 31), (blockIndex 108), mark31, mark108, template170, [
       (EN.Certificate.SharedKeys.v18587, maskMove201), (EN.Certificate.SharedKeys.v26242,
       maskMove720)]⟩,
     ⟨(blockIndex 31), (blockIndex 109), mark31, mark109, template170, [
       (EN.Certificate.SharedKeys.v18602, maskMove201), (EN.Certificate.SharedKeys.v26272,
       maskMove720)]⟩,
     ⟨(blockIndex 31), (blockIndex 110), mark31, mark110, template170, [
       (EN.Certificate.SharedKeys.v18598, maskMove201), (EN.Certificate.SharedKeys.v26263,
       maskMove720)]⟩] (by checked_rfl)

end Representatives3296

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives3328


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 111), mark31, mark111, template170, [
      (EN.Certificate.SharedKeys.v18604, maskMove201), (EN.Certificate.SharedKeys.v26274,
      maskMove720)]⟩,
     ⟨(blockIndex 31), (blockIndex 112), mark31, mark112, template170, [
       (EN.Certificate.SharedKeys.v18605, maskMove201), (EN.Certificate.SharedKeys.v26273,
       maskMove720)]⟩,
     ⟨(blockIndex 31), (blockIndex 113), mark31, mark113, template171, [
       (EN.Certificate.SharedKeys.v18559, maskMove209), (EN.Certificate.SharedKeys.v26779,
       maskMove727)]⟩,
     ⟨(blockIndex 31), (blockIndex 114), mark31, mark114, template171, [
       (EN.Certificate.SharedKeys.v18580, maskMove209), (EN.Certificate.SharedKeys.v26798,
       maskMove727)]⟩,
     ⟨(blockIndex 31), (blockIndex 115), mark31, mark115, template171, [
       (EN.Certificate.SharedKeys.v18579, maskMove209), (EN.Certificate.SharedKeys.v26789,
       maskMove727)]⟩,
     ⟨(blockIndex 31), (blockIndex 116), mark31, mark116, template171, [
       (EN.Certificate.SharedKeys.v18581, maskMove209), (EN.Certificate.SharedKeys.v26806,
       maskMove727)]⟩,
     ⟨(blockIndex 31), (blockIndex 117), mark31, mark117, template171, [
       (EN.Certificate.SharedKeys.v18576, maskMove209), (EN.Certificate.SharedKeys.v26824,
       maskMove727)]⟩,
     ⟨(blockIndex 31), (blockIndex 118), mark31, mark118, template171, [
       (EN.Certificate.SharedKeys.v18568, maskMove209), (EN.Certificate.SharedKeys.v26819,
       maskMove727)]⟩,
     ⟨(blockIndex 31), (blockIndex 119), mark31, mark119, template171, [
       (EN.Certificate.SharedKeys.v18577, maskMove209), (EN.Certificate.SharedKeys.v26813,
       maskMove727)]⟩,
     ⟨(blockIndex 31), (blockIndex 120), mark31, mark120, template171, [
       (EN.Certificate.SharedKeys.v18582, maskMove209), (EN.Certificate.SharedKeys.v26828,
       maskMove727)]⟩,
     ⟨(blockIndex 31), (blockIndex 121), mark31, mark121, template171, [
       (EN.Certificate.SharedKeys.v18583, maskMove209), (EN.Certificate.SharedKeys.v26826,
       maskMove727)]⟩,
     ⟨(blockIndex 31), (blockIndex 122), mark31, mark122, template172, [
       (EN.Certificate.SharedKeys.v19357, maskMove213), (EN.Certificate.SharedKeys.v26912,
       maskMove729)]⟩,
     ⟨(blockIndex 31), (blockIndex 123), mark31, mark123, template172, [
       (EN.Certificate.SharedKeys.v19370, maskMove211), (EN.Certificate.SharedKeys.v26942,
       maskMove729)]⟩,
     ⟨(blockIndex 31), (blockIndex 124), mark31, mark124, template172, [
       (EN.Certificate.SharedKeys.v19364, maskMove211), (EN.Certificate.SharedKeys.v26933,
       maskMove729)]⟩,
     ⟨(blockIndex 31), (blockIndex 125), mark31, mark125, template172, [
       (EN.Certificate.SharedKeys.v19372, maskMove213), (EN.Certificate.SharedKeys.v26950,
       maskMove729)]⟩,
     ⟨(blockIndex 31), (blockIndex 126), mark31, mark126, template172, [
       (EN.Certificate.SharedKeys.v19371, maskMove212), (EN.Certificate.SharedKeys.v26923,
       maskMove729)]⟩,
     ⟨(blockIndex 31), (blockIndex 127), mark31, mark127, template172, [
       (EN.Certificate.SharedKeys.v19367, maskMove213), (EN.Certificate.SharedKeys.v26968,
       maskMove729)]⟩,
     ⟨(blockIndex 31), (blockIndex 128), mark31, mark128, template172, [
       (EN.Certificate.SharedKeys.v19361, maskMove213), (EN.Certificate.SharedKeys.v26963,
       maskMove729)]⟩,
     ⟨(blockIndex 31), (blockIndex 129), mark31, mark129, template172, [
       (EN.Certificate.SharedKeys.v19368, maskMove213), (EN.Certificate.SharedKeys.v26957,
       maskMove729)]⟩,
     ⟨(blockIndex 31), (blockIndex 130), mark31, mark130, template172, [
       (EN.Certificate.SharedKeys.v19373, maskMove213), (EN.Certificate.SharedKeys.v26972,
       maskMove729)]⟩,
     ⟨(blockIndex 31), (blockIndex 131), mark31, mark131, template172, [
       (EN.Certificate.SharedKeys.v19374, maskMove213), (EN.Certificate.SharedKeys.v26970,
       maskMove729)]⟩,
     ⟨(blockIndex 31), (blockIndex 132), mark31, mark132, template142, [
       (EN.Certificate.SharedKeys.v22501, maskMove225), (EN.Certificate.SharedKeys.v30327,
       maskMove744)]⟩,
     ⟨(blockIndex 31), (blockIndex 133), mark31, mark133, template142, [
       (EN.Certificate.SharedKeys.v22508, maskMove223), (EN.Certificate.SharedKeys.v30335,
       maskMove744)]⟩,
     ⟨(blockIndex 31), (blockIndex 134), mark31, mark134, template142, [
       (EN.Certificate.SharedKeys.v22509, maskMove224), (EN.Certificate.SharedKeys.v30336,
       maskMove745)]⟩,
     ⟨(blockIndex 31), (blockIndex 135), mark31, mark135, template142, [
       (EN.Certificate.SharedKeys.v22510, maskMove225), (EN.Certificate.SharedKeys.v30343,
       maskMove744)]⟩,
     ⟨(blockIndex 31), (blockIndex 136), mark31, mark136, template142, [
       (EN.Certificate.SharedKeys.v22505, maskMove225), (EN.Certificate.SharedKeys.v30348,
       maskMove744)]⟩,
     ⟨(blockIndex 31), (blockIndex 137), mark31, mark137, template142, [
       (EN.Certificate.SharedKeys.v22506, maskMove225), (EN.Certificate.SharedKeys.v30349,
       maskMove744)]⟩,
     ⟨(blockIndex 31), (blockIndex 138), mark31, mark138, template142, [
       (EN.Certificate.SharedKeys.v22511, maskMove225), (EN.Certificate.SharedKeys.v30354,
       maskMove744)]⟩,
     ⟨(blockIndex 31), (blockIndex 139), mark31, mark139, template142, [
       (EN.Certificate.SharedKeys.v22512, maskMove225), (EN.Certificate.SharedKeys.v30351,
       maskMove744)]⟩,
     ⟨(blockIndex 31), (blockIndex 140), mark31, mark140, template142, [
       (EN.Certificate.SharedKeys.v22513, maskMove225), (EN.Certificate.SharedKeys.v30352,
       maskMove744)]⟩,
     ⟨(blockIndex 31), (blockIndex 141), mark31, mark141, template143, [
       (EN.Certificate.SharedKeys.v22616, maskMove228), (EN.Certificate.SharedKeys.v30370,
       maskMove748)]⟩,
     ⟨(blockIndex 31), (blockIndex 142), mark31, mark142, template143, [
       (EN.Certificate.SharedKeys.v22624, maskMove228), (EN.Certificate.SharedKeys.v30378,
       maskMove748)]⟩] (by checked_rfl)

end Representatives3328

namespace Representatives3360


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 143), mark31, mark143, template143, [
      (EN.Certificate.SharedKeys.v22625, maskMove229), (EN.Certificate.SharedKeys.v30379,
      maskMove749)]⟩,
     ⟨(blockIndex 31), (blockIndex 144), mark31, mark144, template143, [
       (EN.Certificate.SharedKeys.v22637, maskMove228), (EN.Certificate.SharedKeys.v30383,
       maskMove748)]⟩,
     ⟨(blockIndex 31), (blockIndex 145), mark31, mark145, template143, [
       (EN.Certificate.SharedKeys.v22632, maskMove228), (EN.Certificate.SharedKeys.v30372,
       maskMove750)]⟩,
     ⟨(blockIndex 31), (blockIndex 146), mark31, mark146, template143, [
       (EN.Certificate.SharedKeys.v22641, maskMove228), (EN.Certificate.SharedKeys.v30386,
       maskMove748)]⟩,
     ⟨(blockIndex 31), (blockIndex 147), mark31, mark147, template143, [
       (EN.Certificate.SharedKeys.v22642, maskMove228), (EN.Certificate.SharedKeys.v30387,
       maskMove748)]⟩,
     ⟨(blockIndex 31), (blockIndex 148), mark31, mark148, template143, [
       (EN.Certificate.SharedKeys.v22644, maskMove228), (EN.Certificate.SharedKeys.v30392,
       maskMove748)]⟩,
     ⟨(blockIndex 31), (blockIndex 149), mark31, mark149, template143, [
       (EN.Certificate.SharedKeys.v22645, maskMove228), (EN.Certificate.SharedKeys.v30389,
       maskMove748)]⟩,
     ⟨(blockIndex 31), (blockIndex 150), mark31, mark150, template143, [
       (EN.Certificate.SharedKeys.v22646, maskMove228), (EN.Certificate.SharedKeys.v30390,
       maskMove748)]⟩,
     ⟨(blockIndex 31), (blockIndex 151), mark31, mark151, template144, [
       (EN.Certificate.SharedKeys.v22613, maskMove243), (EN.Certificate.SharedKeys.v30780,
       maskMove758)]⟩,
     ⟨(blockIndex 31), (blockIndex 152), mark31, mark152, template144, [
       (EN.Certificate.SharedKeys.v22624, maskMove243), (EN.Certificate.SharedKeys.v30789,
       maskMove758)]⟩,
     ⟨(blockIndex 31), (blockIndex 153), mark31, mark153, template144, [
       (EN.Certificate.SharedKeys.v22625, maskMove243), (EN.Certificate.SharedKeys.v30790,
       maskMove759)]⟩,
     ⟨(blockIndex 31), (blockIndex 154), mark31, mark154, template144, [
       (EN.Certificate.SharedKeys.v22626, maskMove243), (EN.Certificate.SharedKeys.v30798,
       maskMove758)]⟩,
     ⟨(blockIndex 31), (blockIndex 155), mark31, mark155, template144, [
       (EN.Certificate.SharedKeys.v22620, maskMove243), (EN.Certificate.SharedKeys.v30809,
       maskMove758)]⟩,
     ⟨(blockIndex 31), (blockIndex 156), mark31, mark156, template144, [
       (EN.Certificate.SharedKeys.v22621, maskMove243), (EN.Certificate.SharedKeys.v30810,
       maskMove758)]⟩,
     ⟨(blockIndex 31), (blockIndex 157), mark31, mark157, template144, [
       (EN.Certificate.SharedKeys.v22622, maskMove243), (EN.Certificate.SharedKeys.v30804,
       maskMove758)]⟩,
     ⟨(blockIndex 31), (blockIndex 158), mark31, mark158, template144, [
       (EN.Certificate.SharedKeys.v22627, maskMove243), (EN.Certificate.SharedKeys.v30815,
       maskMove758)]⟩,
     ⟨(blockIndex 31), (blockIndex 159), mark31, mark159, template144, [
       (EN.Certificate.SharedKeys.v22628, maskMove243), (EN.Certificate.SharedKeys.v30812,
       maskMove758)]⟩,
     ⟨(blockIndex 31), (blockIndex 160), mark31, mark160, template144, [
       (EN.Certificate.SharedKeys.v22629, maskMove243), (EN.Certificate.SharedKeys.v30813,
       maskMove758)]⟩,
     ⟨(blockIndex 31), (blockIndex 161), mark31, mark161, template145, [
       (EN.Certificate.SharedKeys.v23183, maskMove251), (EN.Certificate.SharedKeys.v30832,
       maskMove762)]⟩,
     ⟨(blockIndex 31), (blockIndex 162), mark31, mark162, template145, [
       (EN.Certificate.SharedKeys.v23189, maskMove247), (EN.Certificate.SharedKeys.v30841,
       maskMove762)]⟩,
     ⟨(blockIndex 31), (blockIndex 163), mark31, mark163, template145, [
       (EN.Certificate.SharedKeys.v23190, maskMove249), (EN.Certificate.SharedKeys.v30842,
       maskMove763)]⟩,
     ⟨(blockIndex 31), (blockIndex 164), mark31, mark164, template145, [
       (EN.Certificate.SharedKeys.v23191, maskMove251), (EN.Certificate.SharedKeys.v30847,
       maskMove762)]⟩,
     ⟨(blockIndex 31), (blockIndex 165), mark31, mark165, template145, [
       (EN.Certificate.SharedKeys.v23190, maskMove250), (EN.Certificate.SharedKeys.v30834,
       maskMove764)]⟩,
     ⟨(blockIndex 31), (blockIndex 166), mark31, mark166, template145, [
       (EN.Certificate.SharedKeys.v23186, maskMove251), (EN.Certificate.SharedKeys.v30854,
       maskMove762)]⟩,
     ⟨(blockIndex 31), (blockIndex 167), mark31, mark167, template145, [
       (EN.Certificate.SharedKeys.v23187, maskMove251), (EN.Certificate.SharedKeys.v30855,
       maskMove762)]⟩,
     ⟨(blockIndex 31), (blockIndex 168), mark31, mark168, template145, [
       (EN.Certificate.SharedKeys.v23187, maskMove252), (EN.Certificate.SharedKeys.v30851,
       maskMove762)]⟩,
     ⟨(blockIndex 31), (blockIndex 169), mark31, mark169, template145, [
       (EN.Certificate.SharedKeys.v23192, maskMove251), (EN.Certificate.SharedKeys.v30860,
       maskMove762)]⟩,
     ⟨(blockIndex 31), (blockIndex 170), mark31, mark170, template145, [
       (EN.Certificate.SharedKeys.v23192, maskMove252), (EN.Certificate.SharedKeys.v30857,
       maskMove762)]⟩,
     ⟨(blockIndex 31), (blockIndex 171), mark31, mark171, template145, [
       (EN.Certificate.SharedKeys.v23193, maskMove251), (EN.Certificate.SharedKeys.v30858,
       maskMove762)]⟩,
     ⟨(blockIndex 31), (blockIndex 172), mark31, mark172, template146, [
       (EN.Certificate.SharedKeys.v05890, maskMove19)]⟩,
     ⟨(blockIndex 31), (blockIndex 173), mark31, mark173, template147, [
       (EN.Certificate.SharedKeys.v21959, maskMove289), (EN.Certificate.SharedKeys.v31636,
       maskMove825)]⟩,
     ⟨(blockIndex 31), (blockIndex 174), mark31, mark174, template146, [
       (EN.Certificate.SharedKeys.v05926, maskMove17)]⟩] (by checked_rfl)

end Representatives3360

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives3392


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 175), mark31, mark175, template147, [
      (EN.Certificate.SharedKeys.v21970, maskMove289), (EN.Certificate.SharedKeys.v31642,
      maskMove823)]⟩,
     ⟨(blockIndex 31), (blockIndex 176), mark31, mark176, template146, [
       (EN.Certificate.SharedKeys.v05931, maskMove18)]⟩,
     ⟨(blockIndex 31), (blockIndex 177), mark31, mark177, template147, [
       (EN.Certificate.SharedKeys.v21971, maskMove289), (EN.Certificate.SharedKeys.v31643,
       maskMove824)]⟩,
     ⟨(blockIndex 31), (blockIndex 178), mark31, mark178, template146, [
       (EN.Certificate.SharedKeys.v05936, maskMove19)]⟩,
     ⟨(blockIndex 31), (blockIndex 179), mark31, mark179, template147, [
       (EN.Certificate.SharedKeys.v21968, maskMove289), (EN.Certificate.SharedKeys.v31644,
       maskMove825)]⟩,
     ⟨(blockIndex 31), (blockIndex 180), mark31, mark180, template146, [
       (EN.Certificate.SharedKeys.v05907, maskMove19)]⟩,
     ⟨(blockIndex 31), (blockIndex 181), mark31, mark181, template147, [
       (EN.Certificate.SharedKeys.v21965, maskMove289), (EN.Certificate.SharedKeys.v31639,
       maskMove825)]⟩,
     ⟨(blockIndex 31), (blockIndex 182), mark31, mark182, template146, [
       (EN.Certificate.SharedKeys.v05914, maskMove19)]⟩,
     ⟨(blockIndex 31), (blockIndex 183), mark31, mark183, template147, [
       (EN.Certificate.SharedKeys.v21966, maskMove289), (EN.Certificate.SharedKeys.v31640,
       maskMove825)]⟩,
     ⟨(blockIndex 31), (blockIndex 184), mark31, mark184, template146, [
       (EN.Certificate.SharedKeys.v05943, maskMove19)]⟩,
     ⟨(blockIndex 31), (blockIndex 185), mark31, mark185, template147, [
       (EN.Certificate.SharedKeys.v21972, maskMove289), (EN.Certificate.SharedKeys.v31645,
       maskMove825)]⟩,
     ⟨(blockIndex 31), (blockIndex 186), mark31, mark186, template147, [
       (EN.Certificate.SharedKeys.v21969, maskMove289), (EN.Certificate.SharedKeys.v31630,
       maskMove825)]⟩,
     ⟨(blockIndex 31), (blockIndex 187), mark31, mark187, template148, [
       (EN.Certificate.SharedKeys.v24294, maskMove293), (EN.Certificate.SharedKeys.v31677,
       maskMove828)]⟩,
     ⟨(blockIndex 31), (blockIndex 188), mark31, mark188, template148, [
       (EN.Certificate.SharedKeys.v24304, maskMove293), (EN.Certificate.SharedKeys.v31683,
       maskMove828)]⟩,
     ⟨(blockIndex 31), (blockIndex 189), mark31, mark189, template148, [
       (EN.Certificate.SharedKeys.v24305, maskMove293), (EN.Certificate.SharedKeys.v31684,
       maskMove829)]⟩,
     ⟨(blockIndex 31), (blockIndex 190), mark31, mark190, template148, [
       (EN.Certificate.SharedKeys.v24303, maskMove293), (EN.Certificate.SharedKeys.v31688,
       maskMove828)]⟩,
     ⟨(blockIndex 31), (blockIndex 191), mark31, mark191, template148, [
       (EN.Certificate.SharedKeys.v24303, maskMove294), (EN.Certificate.SharedKeys.v31656,
       maskMove828)]⟩,
     ⟨(blockIndex 31), (blockIndex 192), mark31, mark192, template148, [
       (EN.Certificate.SharedKeys.v24300, maskMove293), (EN.Certificate.SharedKeys.v31691,
       maskMove828)]⟩,
     ⟨(blockIndex 31), (blockIndex 193), mark31, mark193, template148, [
       (EN.Certificate.SharedKeys.v24301, maskMove293), (EN.Certificate.SharedKeys.v31692,
       maskMove828)]⟩,
     ⟨(blockIndex 31), (blockIndex 194), mark31, mark194, template148, [
       (EN.Certificate.SharedKeys.v24307, maskMove293), (EN.Certificate.SharedKeys.v31694,
       maskMove828)]⟩,
     ⟨(blockIndex 31), (blockIndex 195), mark31, mark195, template148, [
       (EN.Certificate.SharedKeys.v24306, maskMove293), (EN.Certificate.SharedKeys.v31671,
       maskMove828)]⟩,
     ⟨(blockIndex 31), (blockIndex 196), mark31, mark196, template149, [
       (EN.Certificate.SharedKeys.v22397, maskMove303), (EN.Certificate.SharedKeys.v31675,
       maskMove838)]⟩,
     ⟨(blockIndex 31), (blockIndex 197), mark31, mark197, template149, [
       (EN.Certificate.SharedKeys.v22410, maskMove303), (EN.Certificate.SharedKeys.v31683,
       maskMove838)]⟩,
     ⟨(blockIndex 31), (blockIndex 198), mark31, mark198, template149, [
       (EN.Certificate.SharedKeys.v22411, maskMove303), (EN.Certificate.SharedKeys.v31684,
       maskMove838)]⟩,
     ⟨(blockIndex 31), (blockIndex 199), mark31, mark199, template149, [
       (EN.Certificate.SharedKeys.v22408, maskMove303), (EN.Certificate.SharedKeys.v31685,
       maskMove838)]⟩,
     ⟨(blockIndex 31), (blockIndex 200), mark31, mark200, template149, [
       (EN.Certificate.SharedKeys.v22404, maskMove303), (EN.Certificate.SharedKeys.v31680,
       maskMove838)]⟩,
     ⟨(blockIndex 31), (blockIndex 201), mark31, mark201, template149, [
       (EN.Certificate.SharedKeys.v22405, maskMove303), (EN.Certificate.SharedKeys.v31681,
       maskMove838)]⟩,
     ⟨(blockIndex 31), (blockIndex 202), mark31, mark202, template149, [
       (EN.Certificate.SharedKeys.v22406, maskMove303), (EN.Certificate.SharedKeys.v31654,
       maskMove838)]⟩,
     ⟨(blockIndex 31), (blockIndex 203), mark31, mark203, template149, [
       (EN.Certificate.SharedKeys.v22412, maskMove303), (EN.Certificate.SharedKeys.v31686,
       maskMove838)]⟩,
     ⟨(blockIndex 31), (blockIndex 204), mark31, mark204, template149, [
       (EN.Certificate.SharedKeys.v22409, maskMove303), (EN.Certificate.SharedKeys.v31662,
       maskMove838)]⟩,
     ⟨(blockIndex 31), (blockIndex 205), mark31, mark205, template150, [
       (EN.Certificate.SharedKeys.v24366, maskMove308), (EN.Certificate.SharedKeys.v31717,
       maskMove844)]⟩,
     ⟨(blockIndex 31), (blockIndex 206), mark31, mark206, template150, [
       (EN.Certificate.SharedKeys.v24385, maskMove308), (EN.Certificate.SharedKeys.v31723,
       maskMove842)]⟩] (by checked_rfl)

end Representatives3392

namespace Representatives3424


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 207), mark31, mark207, template150, [
      (EN.Certificate.SharedKeys.v24386, maskMove308), (EN.Certificate.SharedKeys.v31724,
      maskMove843)]⟩,
     ⟨(blockIndex 31), (blockIndex 208), mark31, mark208, template150, [
       (EN.Certificate.SharedKeys.v24387, maskMove308), (EN.Certificate.SharedKeys.v31725,
       maskMove844)]⟩,
     ⟨(blockIndex 31), (blockIndex 209), mark31, mark209, template150, [
       (EN.Certificate.SharedKeys.v24384, maskMove308), (EN.Certificate.SharedKeys.v31705,
       maskMove842)]⟩,
     ⟨(blockIndex 31), (blockIndex 210), mark31, mark210, template150, [
       (EN.Certificate.SharedKeys.v24381, maskMove308), (EN.Certificate.SharedKeys.v31720,
       maskMove844)]⟩,
     ⟨(blockIndex 31), (blockIndex 211), mark31, mark211, template150, [
       (EN.Certificate.SharedKeys.v24382, maskMove308), (EN.Certificate.SharedKeys.v31721,
       maskMove844)]⟩,
     ⟨(blockIndex 31), (blockIndex 212), mark31, mark212, template150, [
       (EN.Certificate.SharedKeys.v24374, maskMove308), (EN.Certificate.SharedKeys.v31703,
       maskMove844)]⟩,
     ⟨(blockIndex 31), (blockIndex 213), mark31, mark213, template150, [
       (EN.Certificate.SharedKeys.v24389, maskMove308), (EN.Certificate.SharedKeys.v31726,
       maskMove844)]⟩,
     ⟨(blockIndex 31), (blockIndex 214), mark31, mark214, template150, [
       (EN.Certificate.SharedKeys.v24388, maskMove308), (EN.Certificate.SharedKeys.v31711,
       maskMove844)]⟩,
     ⟨(blockIndex 31), (blockIndex 215), mark31, mark215, template151, [
       (EN.Certificate.SharedKeys.v26028, maskMove337), (EN.Certificate.SharedKeys.v31749,
       maskMove862)]⟩,
     ⟨(blockIndex 31), (blockIndex 216), mark31, mark216, template151, [
       (EN.Certificate.SharedKeys.v26031, maskMove338), (EN.Certificate.SharedKeys.v31756,
       maskMove861)]⟩,
     ⟨(blockIndex 31), (blockIndex 217), mark31, mark217, template151, [
       (EN.Certificate.SharedKeys.v26035, maskMove338), (EN.Certificate.SharedKeys.v31757,
       maskMove862)]⟩,
     ⟨(blockIndex 31), (blockIndex 218), mark31, mark218, template151, [
       (EN.Certificate.SharedKeys.v26034, maskMove338), (EN.Certificate.SharedKeys.v31758,
       maskMove862)]⟩,
     ⟨(blockIndex 31), (blockIndex 219), mark31, mark219, template151, [
       (EN.Certificate.SharedKeys.v26027, maskMove338), (EN.Certificate.SharedKeys.v31753,
       maskMove862)]⟩,
     ⟨(blockIndex 31), (blockIndex 220), mark31, mark220, template151, [
       (EN.Certificate.SharedKeys.v26029, maskMove338), (EN.Certificate.SharedKeys.v31754,
       maskMove862)]⟩,
     ⟨(blockIndex 31), (blockIndex 221), mark31, mark221, template151, [
       (EN.Certificate.SharedKeys.v26033, maskMove338), (EN.Certificate.SharedKeys.v31759,
       maskMove862)]⟩,
     ⟨(blockIndex 31), (blockIndex 222), mark31, mark222, template151, [
       (EN.Certificate.SharedKeys.v26032, maskMove338), (EN.Certificate.SharedKeys.v31734,
       maskMove862)]⟩,
     ⟨(blockIndex 31), (blockIndex 223), mark31, mark223, template151, [
       (EN.Certificate.SharedKeys.v26036, maskMove338), (EN.Certificate.SharedKeys.v31741,
       maskMove862)]⟩,
     ⟨(blockIndex 31), (blockIndex 224), mark31, mark224, template152, [
       (EN.Certificate.SharedKeys.v26774, maskMove340), (EN.Certificate.SharedKeys.v31815,
       maskMove864)]⟩,
     ⟨(blockIndex 31), (blockIndex 225), mark31, mark225, template152, [
       (EN.Certificate.SharedKeys.v26788, maskMove340), (EN.Certificate.SharedKeys.v31822,
       maskMove864)]⟩,
     ⟨(blockIndex 31), (blockIndex 226), mark31, mark226, template152, [
       (EN.Certificate.SharedKeys.v26789, maskMove340), (EN.Certificate.SharedKeys.v31828,
       maskMove864)]⟩,
     ⟨(blockIndex 31), (blockIndex 227), mark31, mark227, template152, [
       (EN.Certificate.SharedKeys.v26790, maskMove340), (EN.Certificate.SharedKeys.v31833,
       maskMove864)]⟩,
     ⟨(blockIndex 31), (blockIndex 228), mark31, mark228, template152, [
       (EN.Certificate.SharedKeys.v26787, maskMove340), (EN.Certificate.SharedKeys.v31777,
       maskMove864)]⟩,
     ⟨(blockIndex 31), (blockIndex 229), mark31, mark229, template152, [
       (EN.Certificate.SharedKeys.v26784, maskMove340), (EN.Certificate.SharedKeys.v31837,
       maskMove864)]⟩,
     ⟨(blockIndex 31), (blockIndex 230), mark31, mark230, template152, [
       (EN.Certificate.SharedKeys.v26785, maskMove340), (EN.Certificate.SharedKeys.v31838,
       maskMove864)]⟩,
     ⟨(blockIndex 31), (blockIndex 231), mark31, mark231, template152, [
       (EN.Certificate.SharedKeys.v26793, maskMove340), (EN.Certificate.SharedKeys.v31840,
       maskMove864)]⟩,
     ⟨(blockIndex 31), (blockIndex 232), mark31, mark232, template152, [
       (EN.Certificate.SharedKeys.v26791, maskMove340), (EN.Certificate.SharedKeys.v31788,
       maskMove864)]⟩,
     ⟨(blockIndex 31), (blockIndex 233), mark31, mark233, template152, [
       (EN.Certificate.SharedKeys.v26792, maskMove340), (EN.Certificate.SharedKeys.v31807,
       maskMove864)]⟩,
     ⟨(blockIndex 31), (blockIndex 234), mark31, mark234, template153, [
       (EN.Certificate.SharedKeys.v26217, maskMove344), (EN.Certificate.SharedKeys.v31812,
       maskMove870)]⟩,
     ⟨(blockIndex 31), (blockIndex 235), mark31, mark235, template153, [
       (EN.Certificate.SharedKeys.v26231, maskMove344), (EN.Certificate.SharedKeys.v31822,
       maskMove870)]⟩,
     ⟨(blockIndex 31), (blockIndex 236), mark31, mark236, template153, [
       (EN.Certificate.SharedKeys.v26233, maskMove344), (EN.Certificate.SharedKeys.v31823,
       maskMove870)]⟩,
     ⟨(blockIndex 31), (blockIndex 237), mark31, mark237, template153, [
       (EN.Certificate.SharedKeys.v26232, maskMove344), (EN.Certificate.SharedKeys.v31824,
       maskMove870)]⟩,
     ⟨(blockIndex 31), (blockIndex 238), mark31, mark238, template153, [
       (EN.Certificate.SharedKeys.v26227, maskMove344), (EN.Certificate.SharedKeys.v31819,
       maskMove870)]⟩] (by checked_rfl)

end Representatives3424

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives3456


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 239), mark31, mark239, template153, [
      (EN.Certificate.SharedKeys.v26229, maskMove344), (EN.Certificate.SharedKeys.v31820,
      maskMove870)]⟩,
     ⟨(blockIndex 31), (blockIndex 240), mark31, mark240, template153, [
       (EN.Certificate.SharedKeys.v26228, maskMove344), (EN.Certificate.SharedKeys.v31774,
       maskMove870)]⟩,
     ⟨(blockIndex 31), (blockIndex 241), mark31, mark241, template153, [
       (EN.Certificate.SharedKeys.v26235, maskMove344), (EN.Certificate.SharedKeys.v31825,
       maskMove870)]⟩,
     ⟨(blockIndex 31), (blockIndex 242), mark31, mark242, template153, [
       (EN.Certificate.SharedKeys.v26234, maskMove344), (EN.Certificate.SharedKeys.v31785,
       maskMove870)]⟩,
     ⟨(blockIndex 31), (blockIndex 243), mark31, mark243, template153, [
       (EN.Certificate.SharedKeys.v26236, maskMove344), (EN.Certificate.SharedKeys.v31795,
       maskMove870)]⟩,
     ⟨(blockIndex 31), (blockIndex 244), mark31, mark244, template154, [
       (EN.Certificate.SharedKeys.v26907, maskMove346), (EN.Certificate.SharedKeys.v31878,
       maskMove873)]⟩,
     ⟨(blockIndex 31), (blockIndex 245), mark31, mark245, template154, [
       (EN.Certificate.SharedKeys.v26932, maskMove346), (EN.Certificate.SharedKeys.v31885,
       maskMove872)]⟩,
     ⟨(blockIndex 31), (blockIndex 246), mark31, mark246, template154, [
       (EN.Certificate.SharedKeys.v26933, maskMove346), (EN.Certificate.SharedKeys.v31886,
       maskMove873)]⟩,
     ⟨(blockIndex 31), (blockIndex 247), mark31, mark247, template154, [
       (EN.Certificate.SharedKeys.v26934, maskMove346), (EN.Certificate.SharedKeys.v31887,
       maskMove873)]⟩,
     ⟨(blockIndex 31), (blockIndex 248), mark31, mark248, template154, [
       (EN.Certificate.SharedKeys.v26931, maskMove346), (EN.Certificate.SharedKeys.v31856,
       maskMove872)]⟩,
     ⟨(blockIndex 31), (blockIndex 249), mark31, mark249, template154, [
       (EN.Certificate.SharedKeys.v26928, maskMove346), (EN.Certificate.SharedKeys.v31882,
       maskMove873)]⟩,
     ⟨(blockIndex 31), (blockIndex 250), mark31, mark250, template154, [
       (EN.Certificate.SharedKeys.v26929, maskMove346), (EN.Certificate.SharedKeys.v31883,
       maskMove873)]⟩,
     ⟨(blockIndex 31), (blockIndex 251), mark31, mark251, template154, [
       (EN.Certificate.SharedKeys.v26918, maskMove346), (EN.Certificate.SharedKeys.v31853,
       maskMove873)]⟩,
     ⟨(blockIndex 31), (blockIndex 252), mark31, mark252, template154, [
       (EN.Certificate.SharedKeys.v26937, maskMove346), (EN.Certificate.SharedKeys.v31888,
       maskMove873)]⟩,
     ⟨(blockIndex 31), (blockIndex 253), mark31, mark253, template154, [
       (EN.Certificate.SharedKeys.v26935, maskMove346), (EN.Certificate.SharedKeys.v31863,
       maskMove873)]⟩,
     ⟨(blockIndex 31), (blockIndex 254), mark31, mark254, template154, [
       (EN.Certificate.SharedKeys.v26936, maskMove346), (EN.Certificate.SharedKeys.v31870,
       maskMove873)]⟩,
     ⟨(blockIndex 31), (blockIndex 255), mark31, mark255, template173, [
       (EN.Certificate.SharedKeys.v26029, maskMove429), (EN.Certificate.SharedKeys.v31750,
       maskMove944)]⟩,
     ⟨(blockIndex 31), (blockIndex 256), mark31, mark256, template173, [
       (EN.Certificate.SharedKeys.v26041, maskMove429), (EN.Certificate.SharedKeys.v31762,
       maskMove943)]⟩,
     ⟨(blockIndex 31), (blockIndex 257), mark31, mark257, template173, [
       (EN.Certificate.SharedKeys.v26039, maskMove429), (EN.Certificate.SharedKeys.v31757,
       maskMove943)]⟩,
     ⟨(blockIndex 31), (blockIndex 258), mark31, mark258, template173, [
       (EN.Certificate.SharedKeys.v26040, maskMove429), (EN.Certificate.SharedKeys.v31763,
       maskMove944)]⟩,
     ⟨(blockIndex 31), (blockIndex 259), mark31, mark259, template173, [
       (EN.Certificate.SharedKeys.v26037, maskMove429), (EN.Certificate.SharedKeys.v31760,
       maskMove944)]⟩,
     ⟨(blockIndex 31), (blockIndex 260), mark31, mark260, template173, [
       (EN.Certificate.SharedKeys.v26029, maskMove430), (EN.Certificate.SharedKeys.v31754,
       maskMove944)]⟩,
     ⟨(blockIndex 31), (blockIndex 261), mark31, mark261, template173, [
       (EN.Certificate.SharedKeys.v26041, maskMove430), (EN.Certificate.SharedKeys.v31764,
       maskMove944)]⟩,
     ⟨(blockIndex 31), (blockIndex 262), mark31, mark262, template173, [
       (EN.Certificate.SharedKeys.v26040, maskMove430), (EN.Certificate.SharedKeys.v31735,
       maskMove944)]⟩,
     ⟨(blockIndex 31), (blockIndex 263), mark31, mark263, template173, [
       (EN.Certificate.SharedKeys.v26042, maskMove429), (EN.Certificate.SharedKeys.v31742,
       maskMove944)]⟩,
     ⟨(blockIndex 31), (blockIndex 264), mark31, mark264, template174, [
       (EN.Certificate.SharedKeys.v26775, maskMove432), (EN.Certificate.SharedKeys.v31816,
       maskMove946)]⟩,
     ⟨(blockIndex 31), (blockIndex 265), mark31, mark265, template174, [
       (EN.Certificate.SharedKeys.v26798, maskMove432), (EN.Certificate.SharedKeys.v31829,
       maskMove946)]⟩,
     ⟨(blockIndex 31), (blockIndex 266), mark31, mark266, template174, [
       (EN.Certificate.SharedKeys.v26797, maskMove432), (EN.Certificate.SharedKeys.v31823,
       maskMove946)]⟩,
     ⟨(blockIndex 31), (blockIndex 267), mark31, mark267, template174, [
       (EN.Certificate.SharedKeys.v26799, maskMove432), (EN.Certificate.SharedKeys.v31834,
       maskMove946)]⟩,
     ⟨(blockIndex 31), (blockIndex 268), mark31, mark268, template174, [
       (EN.Certificate.SharedKeys.v26796, maskMove432), (EN.Certificate.SharedKeys.v31778,
       maskMove946)]⟩,
     ⟨(blockIndex 31), (blockIndex 269), mark31, mark269, template174, [
       (EN.Certificate.SharedKeys.v26794, maskMove432), (EN.Certificate.SharedKeys.v31841,
       maskMove946)]⟩,
     ⟨(blockIndex 31), (blockIndex 270), mark31, mark270, template174, [
       (EN.Certificate.SharedKeys.v26785, maskMove432), (EN.Certificate.SharedKeys.v31838,
       maskMove946)]⟩] (by checked_rfl)

end Representatives3456

namespace Representatives3488


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 271), mark31, mark271, template174, [
      (EN.Certificate.SharedKeys.v26802, maskMove432), (EN.Certificate.SharedKeys.v31843,
      maskMove946)]⟩,
     ⟨(blockIndex 31), (blockIndex 272), mark31, mark272, template174, [
       (EN.Certificate.SharedKeys.v26800, maskMove432), (EN.Certificate.SharedKeys.v31789,
       maskMove946)]⟩,
     ⟨(blockIndex 31), (blockIndex 273), mark31, mark273, template174, [
       (EN.Certificate.SharedKeys.v26801, maskMove432), (EN.Certificate.SharedKeys.v31808,
       maskMove946)]⟩,
     ⟨(blockIndex 31), (blockIndex 274), mark31, mark274, template175, [
       (EN.Certificate.SharedKeys.v26219, maskMove438), (EN.Certificate.SharedKeys.v31813,
       maskMove952)]⟩,
     ⟨(blockIndex 31), (blockIndex 275), mark31, mark275, template175, [
       (EN.Certificate.SharedKeys.v26250, maskMove438), (EN.Certificate.SharedKeys.v31829,
       maskMove952)]⟩,
     ⟨(blockIndex 31), (blockIndex 276), mark31, mark276, template175, [
       (EN.Certificate.SharedKeys.v26248, maskMove438), (EN.Certificate.SharedKeys.v31828,
       maskMove952)]⟩,
     ⟨(blockIndex 31), (blockIndex 277), mark31, mark277, template175, [
       (EN.Certificate.SharedKeys.v26249, maskMove438), (EN.Certificate.SharedKeys.v31830,
       maskMove952)]⟩,
     ⟨(blockIndex 31), (blockIndex 278), mark31, mark278, template175, [
       (EN.Certificate.SharedKeys.v26246, maskMove438), (EN.Certificate.SharedKeys.v31826,
       maskMove952)]⟩,
     ⟨(blockIndex 31), (blockIndex 279), mark31, mark279, template175, [
       (EN.Certificate.SharedKeys.v26229, maskMove438), (EN.Certificate.SharedKeys.v31820,
       maskMove952)]⟩,
     ⟨(blockIndex 31), (blockIndex 280), mark31, mark280, template175, [
       (EN.Certificate.SharedKeys.v26238, maskMove438), (EN.Certificate.SharedKeys.v31775,
       maskMove952)]⟩,
     ⟨(blockIndex 31), (blockIndex 281), mark31, mark281, template175, [
       (EN.Certificate.SharedKeys.v26252, maskMove438), (EN.Certificate.SharedKeys.v31831,
       maskMove952)]⟩,
     ⟨(blockIndex 31), (blockIndex 282), mark31, mark282, template175, [
       (EN.Certificate.SharedKeys.v26251, maskMove438), (EN.Certificate.SharedKeys.v31786,
       maskMove952)]⟩,
     ⟨(blockIndex 31), (blockIndex 283), mark31, mark283, template175, [
       (EN.Certificate.SharedKeys.v26253, maskMove438), (EN.Certificate.SharedKeys.v31796,
       maskMove952)]⟩,
     ⟨(blockIndex 31), (blockIndex 284), mark31, mark284, template176, [
       (EN.Certificate.SharedKeys.v26908, maskMove440), (EN.Certificate.SharedKeys.v31879,
       maskMove955)]⟩,
     ⟨(blockIndex 31), (blockIndex 285), mark31, mark285, template176, [
       (EN.Certificate.SharedKeys.v26942, maskMove440), (EN.Certificate.SharedKeys.v31891,
       maskMove954)]⟩,
     ⟨(blockIndex 31), (blockIndex 286), mark31, mark286, template176, [
       (EN.Certificate.SharedKeys.v26941, maskMove440), (EN.Certificate.SharedKeys.v31886,
       maskMove954)]⟩,
     ⟨(blockIndex 31), (blockIndex 287), mark31, mark287, template176, [
       (EN.Certificate.SharedKeys.v26943, maskMove440), (EN.Certificate.SharedKeys.v31892,
       maskMove955)]⟩,
     ⟨(blockIndex 31), (blockIndex 288), mark31, mark288, template176, [
       (EN.Certificate.SharedKeys.v26940, maskMove440), (EN.Certificate.SharedKeys.v31857,
       maskMove954)]⟩,
     ⟨(blockIndex 31), (blockIndex 289), mark31, mark289, template176, [
       (EN.Certificate.SharedKeys.v26938, maskMove440), (EN.Certificate.SharedKeys.v31889,
       maskMove955)]⟩,
     ⟨(blockIndex 31), (blockIndex 290), mark31, mark290, template176, [
       (EN.Certificate.SharedKeys.v26929, maskMove440), (EN.Certificate.SharedKeys.v31883,
       maskMove955)]⟩,
     ⟨(blockIndex 31), (blockIndex 291), mark31, mark291, template176, [
       (EN.Certificate.SharedKeys.v26919, maskMove440), (EN.Certificate.SharedKeys.v31854,
       maskMove955)]⟩,
     ⟨(blockIndex 31), (blockIndex 292), mark31, mark292, template176, [
       (EN.Certificate.SharedKeys.v26946, maskMove440), (EN.Certificate.SharedKeys.v31893,
       maskMove955)]⟩,
     ⟨(blockIndex 31), (blockIndex 293), mark31, mark293, template176, [
       (EN.Certificate.SharedKeys.v26944, maskMove440), (EN.Certificate.SharedKeys.v31864,
       maskMove955)]⟩,
     ⟨(blockIndex 31), (blockIndex 294), mark31, mark294, template176, [
       (EN.Certificate.SharedKeys.v26945, maskMove440), (EN.Certificate.SharedKeys.v31871,
       maskMove955)]⟩,
     ⟨(blockIndex 31), (blockIndex 295), mark31, mark295, template155, [
       (EN.Certificate.SharedKeys.v30325, maskMove459), (EN.Certificate.SharedKeys.v31915,
       maskMove979)]⟩,
     ⟨(blockIndex 31), (blockIndex 296), mark31, mark296, template155, [
       (EN.Certificate.SharedKeys.v30335, maskMove459), (EN.Certificate.SharedKeys.v31921,
       maskMove977)]⟩,
     ⟨(blockIndex 31), (blockIndex 297), mark31, mark297, template155, [
       (EN.Certificate.SharedKeys.v30336, maskMove459), (EN.Certificate.SharedKeys.v31922,
       maskMove978)]⟩,
     ⟨(blockIndex 31), (blockIndex 298), mark31, mark298, template155, [
       (EN.Certificate.SharedKeys.v30337, maskMove459), (EN.Certificate.SharedKeys.v31923,
       maskMove979)]⟩,
     ⟨(blockIndex 31), (blockIndex 299), mark31, mark299, template155, [
       (EN.Certificate.SharedKeys.v30332, maskMove459), (EN.Certificate.SharedKeys.v31918,
       maskMove979)]⟩,
     ⟨(blockIndex 31), (blockIndex 300), mark31, mark300, template155, [
       (EN.Certificate.SharedKeys.v30333, maskMove459), (EN.Certificate.SharedKeys.v31919,
       maskMove979)]⟩,
     ⟨(blockIndex 31), (blockIndex 301), mark31, mark301, template155, [
       (EN.Certificate.SharedKeys.v30341, maskMove459), (EN.Certificate.SharedKeys.v31924,
       maskMove979)]⟩,
     ⟨(blockIndex 31), (blockIndex 302), mark31, mark302, template155, [
       (EN.Certificate.SharedKeys.v30338, maskMove459), (EN.Certificate.SharedKeys.v31902,
       maskMove979)]⟩] (by checked_rfl)

end Representatives3488

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives3520


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 303), mark31, mark303, template155, [
      (EN.Certificate.SharedKeys.v30339, maskMove459), (EN.Certificate.SharedKeys.v31903,
      maskMove980)]⟩,
     ⟨(blockIndex 31), (blockIndex 304), mark31, mark304, template155, [
       (EN.Certificate.SharedKeys.v30340, maskMove459), (EN.Certificate.SharedKeys.v31909,
       maskMove979)]⟩,
     ⟨(blockIndex 31), (blockIndex 305), mark31, mark305, template156, [
       (EN.Certificate.SharedKeys.v30777, maskMove463), (EN.Certificate.SharedKeys.v31969,
       maskMove983)]⟩,
     ⟨(blockIndex 31), (blockIndex 306), mark31, mark306, template156, [
       (EN.Certificate.SharedKeys.v30789, maskMove463), (EN.Certificate.SharedKeys.v31975,
       maskMove983)]⟩,
     ⟨(blockIndex 31), (blockIndex 307), mark31, mark307, template156, [
       (EN.Certificate.SharedKeys.v30790, maskMove463), (EN.Certificate.SharedKeys.v31976,
       maskMove984)]⟩,
     ⟨(blockIndex 31), (blockIndex 308), mark31, mark308, template156, [
       (EN.Certificate.SharedKeys.v30791, maskMove463), (EN.Certificate.SharedKeys.v31980,
       maskMove983)]⟩,
     ⟨(blockIndex 31), (blockIndex 309), mark31, mark309, template156, [
       (EN.Certificate.SharedKeys.v30788, maskMove463), (EN.Certificate.SharedKeys.v31936,
       maskMove983)]⟩,
     ⟨(blockIndex 31), (blockIndex 310), mark31, mark310, template156, [
       (EN.Certificate.SharedKeys.v30785, maskMove463), (EN.Certificate.SharedKeys.v31983,
       maskMove983)]⟩,
     ⟨(blockIndex 31), (blockIndex 311), mark31, mark311, template156, [
       (EN.Certificate.SharedKeys.v30786, maskMove463), (EN.Certificate.SharedKeys.v31984,
       maskMove983)]⟩,
     ⟨(blockIndex 31), (blockIndex 312), mark31, mark312, template156, [
       (EN.Certificate.SharedKeys.v30795, maskMove463), (EN.Certificate.SharedKeys.v31986,
       maskMove983)]⟩,
     ⟨(blockIndex 31), (blockIndex 313), mark31, mark313, template156, [
       (EN.Certificate.SharedKeys.v30792, maskMove463), (EN.Certificate.SharedKeys.v31947,
       maskMove983)]⟩,
     ⟨(blockIndex 31), (blockIndex 314), mark31, mark314, template156, [
       (EN.Certificate.SharedKeys.v30793, maskMove463), (EN.Certificate.SharedKeys.v31948,
       maskMove984)]⟩,
     ⟨(blockIndex 31), (blockIndex 315), mark31, mark315, template156, [
       (EN.Certificate.SharedKeys.v30794, maskMove463), (EN.Certificate.SharedKeys.v31963,
       maskMove983)]⟩,
     ⟨(blockIndex 31), (blockIndex 316), mark31, mark316, template157, [
       (EN.Certificate.SharedKeys.v30368, maskMove472), (EN.Certificate.SharedKeys.v31967,
       maskMove999)]⟩,
     ⟨(blockIndex 31), (blockIndex 317), mark31, mark317, template157, [
       (EN.Certificate.SharedKeys.v30378, maskMove472), (EN.Certificate.SharedKeys.v31975,
       maskMove999)]⟩,
     ⟨(blockIndex 31), (blockIndex 318), mark31, mark318, template157, [
       (EN.Certificate.SharedKeys.v30379, maskMove472), (EN.Certificate.SharedKeys.v31976,
       maskMove999)]⟩,
     ⟨(blockIndex 31), (blockIndex 319), mark31, mark319, template157, [
       (EN.Certificate.SharedKeys.v30380, maskMove472), (EN.Certificate.SharedKeys.v31977,
       maskMove999)]⟩,
     ⟨(blockIndex 31), (blockIndex 320), mark31, mark320, template157, [
       (EN.Certificate.SharedKeys.v30375, maskMove472), (EN.Certificate.SharedKeys.v31972,
       maskMove999)]⟩,
     ⟨(blockIndex 31), (blockIndex 321), mark31, mark321, template157, [
       (EN.Certificate.SharedKeys.v30376, maskMove472), (EN.Certificate.SharedKeys.v31973,
       maskMove999)]⟩,
     ⟨(blockIndex 31), (blockIndex 322), mark31, mark322, template157, [
       (EN.Certificate.SharedKeys.v30368, maskMove474), (EN.Certificate.SharedKeys.v31934,
       maskMove999)]⟩,
     ⟨(blockIndex 31), (blockIndex 323), mark31, mark323, template157, [
       (EN.Certificate.SharedKeys.v30381, maskMove472), (EN.Certificate.SharedKeys.v31978,
       maskMove999)]⟩,
     ⟨(blockIndex 31), (blockIndex 324), mark31, mark324, template157, [
       (EN.Certificate.SharedKeys.v30378, maskMove474), (EN.Certificate.SharedKeys.v31944,
       maskMove999)]⟩,
     ⟨(blockIndex 31), (blockIndex 325), mark31, mark325, template157, [
       (EN.Certificate.SharedKeys.v30379, maskMove474), (EN.Certificate.SharedKeys.v31945,
       maskMove1000)]⟩,
     ⟨(blockIndex 31), (blockIndex 326), mark31, mark326, template157, [
       (EN.Certificate.SharedKeys.v30380, maskMove474), (EN.Certificate.SharedKeys.v31954,
       maskMove999)]⟩,
     ⟨(blockIndex 31), (blockIndex 327), mark31, mark327, template158, [
       (EN.Certificate.SharedKeys.v30829, maskMove477), (EN.Certificate.SharedKeys.v32018,
       maskMove1007)]⟩,
     ⟨(blockIndex 31), (blockIndex 328), mark31, mark328, template158, [
       (EN.Certificate.SharedKeys.v30841, maskMove477), (EN.Certificate.SharedKeys.v32024,
       maskMove1005)]⟩,
     ⟨(blockIndex 31), (blockIndex 329), mark31, mark329, template158, [
       (EN.Certificate.SharedKeys.v30842, maskMove477), (EN.Certificate.SharedKeys.v32025,
       maskMove1006)]⟩,
     ⟨(blockIndex 31), (blockIndex 330), mark31, mark330, template158, [
       (EN.Certificate.SharedKeys.v30843, maskMove477), (EN.Certificate.SharedKeys.v32026,
       maskMove1007)]⟩,
     ⟨(blockIndex 31), (blockIndex 331), mark31, mark331, template158, [
       (EN.Certificate.SharedKeys.v30840, maskMove477), (EN.Certificate.SharedKeys.v31998,
       maskMove1005)]⟩,
     ⟨(blockIndex 31), (blockIndex 332), mark31, mark332, template158, [
       (EN.Certificate.SharedKeys.v30837, maskMove477), (EN.Certificate.SharedKeys.v32021,
       maskMove1007)]⟩,
     ⟨(blockIndex 31), (blockIndex 333), mark31, mark333, template158, [
       (EN.Certificate.SharedKeys.v30838, maskMove477), (EN.Certificate.SharedKeys.v32022,
       maskMove1007)]⟩,
     ⟨(blockIndex 31), (blockIndex 334), mark31, mark334, template158, [
       (EN.Certificate.SharedKeys.v30829, maskMove479), (EN.Certificate.SharedKeys.v31996,
       maskMove1007)]⟩] (by checked_rfl)

end Representatives3520

namespace Representatives3552


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 335), mark31, mark335, template158, [
      (EN.Certificate.SharedKeys.v30844, maskMove477), (EN.Certificate.SharedKeys.v32027,
      maskMove1007)]⟩,
     ⟨(blockIndex 31), (blockIndex 336), mark31, mark336, template158, [
       (EN.Certificate.SharedKeys.v30841, maskMove479), (EN.Certificate.SharedKeys.v32005,
       maskMove1007)]⟩,
     ⟨(blockIndex 31), (blockIndex 337), mark31, mark337, template158, [
       (EN.Certificate.SharedKeys.v30842, maskMove479), (EN.Certificate.SharedKeys.v32006,
       maskMove1008)]⟩,
     ⟨(blockIndex 31), (blockIndex 338), mark31, mark338, template158, [
       (EN.Certificate.SharedKeys.v30843, maskMove479), (EN.Certificate.SharedKeys.v32012,
       maskMove1007)]⟩,
     ⟨(blockIndex 34), (blockIndex 34), mark34, mark34, template134, [
       (EN.Certificate.SharedKeys.v16499, maskMove149), (EN.Certificate.SharedKeys.v24315,
       maskMove686)]⟩,
     ⟨(blockIndex 34), (blockIndex 35), mark34, mark35, template135, [
       (EN.Certificate.SharedKeys.v05963, maskMove19)]⟩,
     ⟨(blockIndex 34), (blockIndex 36), mark34, mark36, template134, [
       (EN.Certificate.SharedKeys.v16502, maskMove149), (EN.Certificate.SharedKeys.v24317,
       maskMove686)]⟩,
     ⟨(blockIndex 34), (blockIndex 37), mark34, mark37, template136, [
       (EN.Certificate.SharedKeys.v17257, maskMove154), (EN.Certificate.SharedKeys.v24370,
       maskMove688)]⟩,
     ⟨(blockIndex 34), (blockIndex 38), mark34, mark38, template136, [
       (EN.Certificate.SharedKeys.v17266, maskMove152), (EN.Certificate.SharedKeys.v24387,
       maskMove688)]⟩,
     ⟨(blockIndex 34), (blockIndex 40), mark34, mark40, template136, [
       (EN.Certificate.SharedKeys.v17274, maskMove152), (EN.Certificate.SharedKeys.v24393,
       maskMove688)]⟩,
     ⟨(blockIndex 34), (blockIndex 41), mark34, mark41, template136, [
       (EN.Certificate.SharedKeys.v17271, maskMove152), (EN.Certificate.SharedKeys.v24378,
       maskMove688)]⟩,
     ⟨(blockIndex 34), (blockIndex 42), mark34, mark42, template136, [
       (EN.Certificate.SharedKeys.v17262, maskMove154), (EN.Certificate.SharedKeys.v24403,
       maskMove688)]⟩,
     ⟨(blockIndex 34), (blockIndex 44), mark34, mark44, template136, [
       (EN.Certificate.SharedKeys.v17269, maskMove154), (EN.Certificate.SharedKeys.v24398,
       maskMove688)]⟩,
     ⟨(blockIndex 34), (blockIndex 45), mark34, mark45, template136, [
       (EN.Certificate.SharedKeys.v17275, maskMove154), (EN.Certificate.SharedKeys.v24408,
       maskMove688)]⟩,
     ⟨(blockIndex 34), (blockIndex 56), mark34, mark56, template137, [
       (EN.Certificate.SharedKeys.v05921, maskMove20)]⟩,
     ⟨(blockIndex 34), (blockIndex 57), mark34, mark57, template138, [
       (EN.Certificate.SharedKeys.v18381, maskMove161), (EN.Certificate.SharedKeys.v26053,
       maskMove696)]⟩,
     ⟨(blockIndex 34), (blockIndex 60), mark34, mark60, template138, [
       (EN.Certificate.SharedKeys.v18385, maskMove164), (EN.Certificate.SharedKeys.v26054,
       maskMove696)]⟩,
     ⟨(blockIndex 34), (blockIndex 61), mark34, mark61, template139, [
       (EN.Certificate.SharedKeys.v18564, maskMove165), (EN.Certificate.SharedKeys.v26222,
       maskMove698)]⟩,
     ⟨(blockIndex 34), (blockIndex 62), mark34, mark62, template139, [
       (EN.Certificate.SharedKeys.v18573, maskMove165), (EN.Certificate.SharedKeys.v26232,
       maskMove698)]⟩,
     ⟨(blockIndex 34), (blockIndex 63), mark34, mark63, template139, [
       (EN.Certificate.SharedKeys.v18581, maskMove165), (EN.Certificate.SharedKeys.v26249,
       maskMove698)]⟩,
     ⟨(blockIndex 34), (blockIndex 64), mark34, mark64, template139, [
       (EN.Certificate.SharedKeys.v18594, maskMove165), (EN.Certificate.SharedKeys.v26256,
       maskMove698)]⟩,
     ⟨(blockIndex 34), (blockIndex 65), mark34, mark65, template139, [
       (EN.Certificate.SharedKeys.v18588, maskMove165), (EN.Certificate.SharedKeys.v26241,
       maskMove698)]⟩,
     ⟨(blockIndex 34), (blockIndex 66), mark34, mark66, template139, [
       (EN.Certificate.SharedKeys.v18599, maskMove165), (EN.Certificate.SharedKeys.v26262,
       maskMove698)]⟩,
     ⟨(blockIndex 34), (blockIndex 67), mark34, mark67, template139, [
       (EN.Certificate.SharedKeys.v18603, maskMove165), (EN.Certificate.SharedKeys.v26268,
       maskMove698)]⟩,
     ⟨(blockIndex 34), (blockIndex 68), mark34, mark68, template139, [
       (EN.Certificate.SharedKeys.v18607, maskMove165), (EN.Certificate.SharedKeys.v26270,
       maskMove698)]⟩,
     ⟨(blockIndex 34), (blockIndex 69), mark34, mark69, template139, [
       (EN.Certificate.SharedKeys.v18608, maskMove165), (EN.Certificate.SharedKeys.v26269,
       maskMove698)]⟩,
     ⟨(blockIndex 34), (blockIndex 70), mark34, mark70, template140, [
       (EN.Certificate.SharedKeys.v18561, maskMove174), (EN.Certificate.SharedKeys.v26780,
       maskMove703)]⟩,
     ⟨(blockIndex 34), (blockIndex 71), mark34, mark71, template140, [
       (EN.Certificate.SharedKeys.v18592, maskMove174), (EN.Certificate.SharedKeys.v26790,
       maskMove703)]⟩,
     ⟨(blockIndex 34), (blockIndex 72), mark34, mark72, template140, [
       (EN.Certificate.SharedKeys.v18593, maskMove174), (EN.Certificate.SharedKeys.v26799,
       maskMove703)]⟩,
     ⟨(blockIndex 34), (blockIndex 73), mark34, mark73, template140, [
       (EN.Certificate.SharedKeys.v18594, maskMove174), (EN.Certificate.SharedKeys.v26807,
       maskMove703)]⟩,
     ⟨(blockIndex 34), (blockIndex 74), mark34, mark74, template140, [
       (EN.Certificate.SharedKeys.v18570, maskMove174), (EN.Certificate.SharedKeys.v26820,
       maskMove703)]⟩,
     ⟨(blockIndex 34), (blockIndex 75), mark34, mark75, template140, [
       (EN.Certificate.SharedKeys.v18578, maskMove174), (EN.Certificate.SharedKeys.v26825,
       maskMove703)]⟩] (by checked_rfl)

end Representatives3552

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives3584


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 76), mark34, mark76, template140, [
      (EN.Certificate.SharedKeys.v18585, maskMove174), (EN.Certificate.SharedKeys.v26814,
      maskMove703)]⟩,
     ⟨(blockIndex 34), (blockIndex 77), mark34, mark77, template140, [
       (EN.Certificate.SharedKeys.v18595, maskMove174), (EN.Certificate.SharedKeys.v26832,
       maskMove703)]⟩,
     ⟨(blockIndex 34), (blockIndex 78), mark34, mark78, template140, [
       (EN.Certificate.SharedKeys.v18596, maskMove174), (EN.Certificate.SharedKeys.v26830,
       maskMove703)]⟩,
     ⟨(blockIndex 34), (blockIndex 79), mark34, mark79, template141, [
       (EN.Certificate.SharedKeys.v19358, maskMove178), (EN.Certificate.SharedKeys.v26913,
       maskMove705)]⟩,
     ⟨(blockIndex 34), (blockIndex 80), mark34, mark80, template141, [
       (EN.Certificate.SharedKeys.v19365, maskMove176), (EN.Certificate.SharedKeys.v26934,
       maskMove705)]⟩,
     ⟨(blockIndex 34), (blockIndex 81), mark34, mark81, template141, [
       (EN.Certificate.SharedKeys.v19372, maskMove176), (EN.Certificate.SharedKeys.v26943,
       maskMove705)]⟩,
     ⟨(blockIndex 34), (blockIndex 82), mark34, mark82, template141, [
       (EN.Certificate.SharedKeys.v19376, maskMove176), (EN.Certificate.SharedKeys.v26951,
       maskMove705)]⟩,
     ⟨(blockIndex 34), (blockIndex 83), mark34, mark83, template141, [
       (EN.Certificate.SharedKeys.v19372, maskMove177), (EN.Certificate.SharedKeys.v26924,
       maskMove705)]⟩,
     ⟨(blockIndex 34), (blockIndex 84), mark34, mark84, template141, [
       (EN.Certificate.SharedKeys.v19362, maskMove178), (EN.Certificate.SharedKeys.v26964,
       maskMove705)]⟩,
     ⟨(blockIndex 34), (blockIndex 85), mark34, mark85, template141, [
       (EN.Certificate.SharedKeys.v19369, maskMove178), (EN.Certificate.SharedKeys.v26969,
       maskMove705)]⟩,
     ⟨(blockIndex 34), (blockIndex 86), mark34, mark86, template141, [
       (EN.Certificate.SharedKeys.v19369, maskMove179), (EN.Certificate.SharedKeys.v26958,
       maskMove705)]⟩,
     ⟨(blockIndex 34), (blockIndex 87), mark34, mark87, template141, [
       (EN.Certificate.SharedKeys.v19377, maskMove178), (EN.Certificate.SharedKeys.v26976,
       maskMove705)]⟩,
     ⟨(blockIndex 34), (blockIndex 88), mark34, mark88, template141, [
       (EN.Certificate.SharedKeys.v19377, maskMove179), (EN.Certificate.SharedKeys.v26974,
       maskMove705)]⟩,
     ⟨(blockIndex 34), (blockIndex 132), mark34, mark132, template142, [
       (EN.Certificate.SharedKeys.v22502, maskMove225), (EN.Certificate.SharedKeys.v30328,
       maskMove744)]⟩,
     ⟨(blockIndex 34), (blockIndex 133), mark34, mark133, template142, [
       (EN.Certificate.SharedKeys.v22510, maskMove223), (EN.Certificate.SharedKeys.v30337,
       maskMove744)]⟩,
     ⟨(blockIndex 34), (blockIndex 135), mark34, mark135, template142, [
       (EN.Certificate.SharedKeys.v22515, maskMove223), (EN.Certificate.SharedKeys.v30344,
       maskMove744)]⟩,
     ⟨(blockIndex 34), (blockIndex 136), mark34, mark136, template142, [
       (EN.Certificate.SharedKeys.v22507, maskMove225), (EN.Certificate.SharedKeys.v30350,
       maskMove744)]⟩,
     ⟨(blockIndex 34), (blockIndex 138), mark34, mark138, template142, [
       (EN.Certificate.SharedKeys.v22516, maskMove225), (EN.Certificate.SharedKeys.v30358,
       maskMove744)]⟩,
     ⟨(blockIndex 34), (blockIndex 139), mark34, mark139, template142, [
       (EN.Certificate.SharedKeys.v22517, maskMove225), (EN.Certificate.SharedKeys.v30356,
       maskMove744)]⟩,
     ⟨(blockIndex 34), (blockIndex 141), mark34, mark141, template143, [
       (EN.Certificate.SharedKeys.v22617, maskMove228), (EN.Certificate.SharedKeys.v30371,
       maskMove748)]⟩,
     ⟨(blockIndex 34), (blockIndex 142), mark34, mark142, template143, [
       (EN.Certificate.SharedKeys.v22626, maskMove228), (EN.Certificate.SharedKeys.v30380,
       maskMove748)]⟩,
     ⟨(blockIndex 34), (blockIndex 144), mark34, mark144, template143, [
       (EN.Certificate.SharedKeys.v22638, maskMove228), (EN.Certificate.SharedKeys.v30384,
       maskMove748)]⟩,
     ⟨(blockIndex 34), (blockIndex 145), mark34, mark145, template143, [
       (EN.Certificate.SharedKeys.v22633, maskMove228), (EN.Certificate.SharedKeys.v30373,
       maskMove750)]⟩,
     ⟨(blockIndex 34), (blockIndex 146), mark34, mark146, template143, [
       (EN.Certificate.SharedKeys.v22643, maskMove228), (EN.Certificate.SharedKeys.v30388,
       maskMove748)]⟩,
     ⟨(blockIndex 34), (blockIndex 148), mark34, mark148, template143, [
       (EN.Certificate.SharedKeys.v22648, maskMove228), (EN.Certificate.SharedKeys.v30395,
       maskMove748)]⟩,
     ⟨(blockIndex 34), (blockIndex 149), mark34, mark149, template143, [
       (EN.Certificate.SharedKeys.v22649, maskMove228), (EN.Certificate.SharedKeys.v30391,
       maskMove750)]⟩,
     ⟨(blockIndex 34), (blockIndex 151), mark34, mark151, template144, [
       (EN.Certificate.SharedKeys.v22615, maskMove243), (EN.Certificate.SharedKeys.v30781,
       maskMove758)]⟩,
     ⟨(blockIndex 34), (blockIndex 152), mark34, mark152, template144, [
       (EN.Certificate.SharedKeys.v22637, maskMove243), (EN.Certificate.SharedKeys.v30791,
       maskMove758)]⟩,
     ⟨(blockIndex 34), (blockIndex 154), mark34, mark154, template144, [
       (EN.Certificate.SharedKeys.v22638, maskMove243), (EN.Certificate.SharedKeys.v30799,
       maskMove758)]⟩,
     ⟨(blockIndex 34), (blockIndex 155), mark34, mark155, template144, [
       (EN.Certificate.SharedKeys.v22623, maskMove243), (EN.Certificate.SharedKeys.v30811,
       maskMove758)]⟩,
     ⟨(blockIndex 34), (blockIndex 157), mark34, mark157, template144, [
       (EN.Certificate.SharedKeys.v22631, maskMove243), (EN.Certificate.SharedKeys.v30805,
       maskMove758)]⟩,
     ⟨(blockIndex 34), (blockIndex 158), mark34, mark158, template144, [
       (EN.Certificate.SharedKeys.v22639, maskMove243), (EN.Certificate.SharedKeys.v30819,
       maskMove758)]⟩] (by checked_rfl)

end Representatives3584

namespace Representatives3616


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 159), mark34, mark159, template144, [
      (EN.Certificate.SharedKeys.v22640, maskMove243), (EN.Certificate.SharedKeys.v30817,
      maskMove758)]⟩,
     ⟨(blockIndex 34), (blockIndex 161), mark34, mark161, template145, [
       (EN.Certificate.SharedKeys.v23184, maskMove251), (EN.Certificate.SharedKeys.v30833,
       maskMove762)]⟩,
     ⟨(blockIndex 34), (blockIndex 162), mark34, mark162, template145, [
       (EN.Certificate.SharedKeys.v23191, maskMove247), (EN.Certificate.SharedKeys.v30843,
       maskMove762)]⟩,
     ⟨(blockIndex 34), (blockIndex 164), mark34, mark164, template145, [
       (EN.Certificate.SharedKeys.v23195, maskMove247), (EN.Certificate.SharedKeys.v30848,
       maskMove762)]⟩,
     ⟨(blockIndex 34), (blockIndex 165), mark34, mark165, template145, [
       (EN.Certificate.SharedKeys.v23191, maskMove250), (EN.Certificate.SharedKeys.v30835,
       maskMove764)]⟩,
     ⟨(blockIndex 34), (blockIndex 166), mark34, mark166, template145, [
       (EN.Certificate.SharedKeys.v23188, maskMove251), (EN.Certificate.SharedKeys.v30856,
       maskMove762)]⟩,
     ⟨(blockIndex 34), (blockIndex 168), mark34, mark168, template145, [
       (EN.Certificate.SharedKeys.v23188, maskMove253), (EN.Certificate.SharedKeys.v30852,
       maskMove762)]⟩,
     ⟨(blockIndex 34), (blockIndex 169), mark34, mark169, template145, [
       (EN.Certificate.SharedKeys.v23196, maskMove251), (EN.Certificate.SharedKeys.v30863,
       maskMove762)]⟩,
     ⟨(blockIndex 34), (blockIndex 170), mark34, mark170, template145, [
       (EN.Certificate.SharedKeys.v23196, maskMove252), (EN.Certificate.SharedKeys.v30859,
       maskMove764)]⟩,
     ⟨(blockIndex 34), (blockIndex 172), mark34, mark172, template146, [
       (EN.Certificate.SharedKeys.v05897, maskMove19)]⟩,
     ⟨(blockIndex 34), (blockIndex 173), mark34, mark173, template147, [
       (EN.Certificate.SharedKeys.v21960, maskMove289), (EN.Certificate.SharedKeys.v31637,
       maskMove825)]⟩,
     ⟨(blockIndex 34), (blockIndex 174), mark34, mark174, template146, [
       (EN.Certificate.SharedKeys.v05935, maskMove17)]⟩,
     ⟨(blockIndex 34), (blockIndex 175), mark34, mark175, template147, [
       (EN.Certificate.SharedKeys.v21976, maskMove289), (EN.Certificate.SharedKeys.v31644,
       maskMove823)]⟩,
     ⟨(blockIndex 34), (blockIndex 178), mark34, mark178, template146, [
       (EN.Certificate.SharedKeys.v05955, maskMove17)]⟩,
     ⟨(blockIndex 34), (blockIndex 179), mark34, mark179, template147, [
       (EN.Certificate.SharedKeys.v21974, maskMove289), (EN.Certificate.SharedKeys.v31647,
       maskMove823)]⟩,
     ⟨(blockIndex 34), (blockIndex 180), mark34, mark180, template146, [
       (EN.Certificate.SharedKeys.v05920, maskMove19)]⟩,
     ⟨(blockIndex 34), (blockIndex 181), mark34, mark181, template147, [
       (EN.Certificate.SharedKeys.v21967, maskMove289), (EN.Certificate.SharedKeys.v31641,
       maskMove825)]⟩,
     ⟨(blockIndex 34), (blockIndex 184), mark34, mark184, template146, [
       (EN.Certificate.SharedKeys.v05960, maskMove19)]⟩,
     ⟨(blockIndex 34), (blockIndex 185), mark34, mark185, template147, [
       (EN.Certificate.SharedKeys.v21977, maskMove289), (EN.Certificate.SharedKeys.v31648,
       maskMove825)]⟩,
     ⟨(blockIndex 34), (blockIndex 186), mark34, mark186, template147, [
       (EN.Certificate.SharedKeys.v21975, maskMove289), (EN.Certificate.SharedKeys.v31631,
       maskMove825)]⟩,
     ⟨(blockIndex 34), (blockIndex 187), mark34, mark187, template148, [
       (EN.Certificate.SharedKeys.v24295, maskMove293), (EN.Certificate.SharedKeys.v31678,
       maskMove828)]⟩,
     ⟨(blockIndex 34), (blockIndex 188), mark34, mark188, template148, [
       (EN.Certificate.SharedKeys.v24310, maskMove293), (EN.Certificate.SharedKeys.v31685,
       maskMove828)]⟩,
     ⟨(blockIndex 34), (blockIndex 190), mark34, mark190, template148, [
       (EN.Certificate.SharedKeys.v24309, maskMove293), (EN.Certificate.SharedKeys.v31689,
       maskMove828)]⟩,
     ⟨(blockIndex 34), (blockIndex 191), mark34, mark191, template148, [
       (EN.Certificate.SharedKeys.v24309, maskMove294), (EN.Certificate.SharedKeys.v31657,
       maskMove828)]⟩,
     ⟨(blockIndex 34), (blockIndex 192), mark34, mark192, template148, [
       (EN.Certificate.SharedKeys.v24302, maskMove293), (EN.Certificate.SharedKeys.v31693,
       maskMove828)]⟩,
     ⟨(blockIndex 34), (blockIndex 194), mark34, mark194, template148, [
       (EN.Certificate.SharedKeys.v24312, maskMove293), (EN.Certificate.SharedKeys.v31696,
       maskMove828)]⟩,
     ⟨(blockIndex 34), (blockIndex 195), mark34, mark195, template148, [
       (EN.Certificate.SharedKeys.v24311, maskMove293), (EN.Certificate.SharedKeys.v31672,
       maskMove828)]⟩,
     ⟨(blockIndex 34), (blockIndex 196), mark34, mark196, template149, [
       (EN.Certificate.SharedKeys.v22399, maskMove303), (EN.Certificate.SharedKeys.v31676,
       maskMove838)]⟩,
     ⟨(blockIndex 34), (blockIndex 197), mark34, mark197, template149, [
       (EN.Certificate.SharedKeys.v22422, maskMove303), (EN.Certificate.SharedKeys.v31688,
       maskMove838)]⟩,
     ⟨(blockIndex 34), (blockIndex 199), mark34, mark199, template149, [
       (EN.Certificate.SharedKeys.v22420, maskMove303), (EN.Certificate.SharedKeys.v31689,
       maskMove838)]⟩,
     ⟨(blockIndex 34), (blockIndex 200), mark34, mark200, template149, [
       (EN.Certificate.SharedKeys.v22407, maskMove303), (EN.Certificate.SharedKeys.v31682,
       maskMove838)]⟩,
     ⟨(blockIndex 34), (blockIndex 202), mark34, mark202, template149, [
       (EN.Certificate.SharedKeys.v22414, maskMove303), (EN.Certificate.SharedKeys.v31655,
       maskMove838)]⟩] (by checked_rfl)

end Representatives3616

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives3648


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 203), mark34, mark203, template149, [
      (EN.Certificate.SharedKeys.v22423, maskMove303), (EN.Certificate.SharedKeys.v31690,
      maskMove838)]⟩,
     ⟨(blockIndex 34), (blockIndex 204), mark34, mark204, template149, [
       (EN.Certificate.SharedKeys.v22421, maskMove303), (EN.Certificate.SharedKeys.v31663,
       maskMove838)]⟩,
     ⟨(blockIndex 34), (blockIndex 205), mark34, mark205, template150, [
       (EN.Certificate.SharedKeys.v24367, maskMove308), (EN.Certificate.SharedKeys.v31718,
       maskMove844)]⟩,
     ⟨(blockIndex 34), (blockIndex 206), mark34, mark206, template150, [
       (EN.Certificate.SharedKeys.v24392, maskMove308), (EN.Certificate.SharedKeys.v31725,
       maskMove842)]⟩,
     ⟨(blockIndex 34), (blockIndex 208), mark34, mark208, template150, [
       (EN.Certificate.SharedKeys.v24393, maskMove308), (EN.Certificate.SharedKeys.v31728,
       maskMove842)]⟩,
     ⟨(blockIndex 34), (blockIndex 209), mark34, mark209, template150, [
       (EN.Certificate.SharedKeys.v24391, maskMove308), (EN.Certificate.SharedKeys.v31706,
       maskMove842)]⟩,
     ⟨(blockIndex 34), (blockIndex 210), mark34, mark210, template150, [
       (EN.Certificate.SharedKeys.v24383, maskMove308), (EN.Certificate.SharedKeys.v31722,
       maskMove844)]⟩,
     ⟨(blockIndex 34), (blockIndex 212), mark34, mark212, template150, [
       (EN.Certificate.SharedKeys.v24375, maskMove308), (EN.Certificate.SharedKeys.v31704,
       maskMove844)]⟩,
     ⟨(blockIndex 34), (blockIndex 213), mark34, mark213, template150, [
       (EN.Certificate.SharedKeys.v24395, maskMove308), (EN.Certificate.SharedKeys.v31729,
       maskMove844)]⟩,
     ⟨(blockIndex 34), (blockIndex 214), mark34, mark214, template150, [
       (EN.Certificate.SharedKeys.v24394, maskMove308), (EN.Certificate.SharedKeys.v31712,
       maskMove844)]⟩,
     ⟨(blockIndex 34), (blockIndex 215), mark34, mark215, template151, [
       (EN.Certificate.SharedKeys.v26030, maskMove337), (EN.Certificate.SharedKeys.v31751,
       maskMove862)]⟩,
     ⟨(blockIndex 34), (blockIndex 216), mark34, mark216, template151, [
       (EN.Certificate.SharedKeys.v26044, maskMove337), (EN.Certificate.SharedKeys.v31758,
       maskMove861)]⟩,
     ⟨(blockIndex 34), (blockIndex 217), mark34, mark217, template151, [
       (EN.Certificate.SharedKeys.v26046, maskMove337), (EN.Certificate.SharedKeys.v31763,
       maskMove861)]⟩,
     ⟨(blockIndex 34), (blockIndex 218), mark34, mark218, template151, [
       (EN.Certificate.SharedKeys.v26045, maskMove337), (EN.Certificate.SharedKeys.v31766,
       maskMove861)]⟩,
     ⟨(blockIndex 34), (blockIndex 219), mark34, mark219, template151, [
       (EN.Certificate.SharedKeys.v26030, maskMove338), (EN.Certificate.SharedKeys.v31755,
       maskMove862)]⟩,
     ⟨(blockIndex 34), (blockIndex 220), mark34, mark220, template151, [
       (EN.Certificate.SharedKeys.v26038, maskMove337), (EN.Certificate.SharedKeys.v31761,
       maskMove862)]⟩,
     ⟨(blockIndex 34), (blockIndex 221), mark34, mark221, template151, [
       (EN.Certificate.SharedKeys.v26046, maskMove338), (EN.Certificate.SharedKeys.v31767,
       maskMove862)]⟩,
     ⟨(blockIndex 34), (blockIndex 222), mark34, mark222, template151, [
       (EN.Certificate.SharedKeys.v26045, maskMove338), (EN.Certificate.SharedKeys.v31736,
       maskMove862)]⟩,
     ⟨(blockIndex 34), (blockIndex 223), mark34, mark223, template151, [
       (EN.Certificate.SharedKeys.v26047, maskMove337), (EN.Certificate.SharedKeys.v31743,
       maskMove862)]⟩,
     ⟨(blockIndex 34), (blockIndex 224), mark34, mark224, template152, [
       (EN.Certificate.SharedKeys.v26776, maskMove340), (EN.Certificate.SharedKeys.v31817,
       maskMove864)]⟩,
     ⟨(blockIndex 34), (blockIndex 225), mark34, mark225, template152, [
       (EN.Certificate.SharedKeys.v26805, maskMove340), (EN.Certificate.SharedKeys.v31824,
       maskMove864)]⟩,
     ⟨(blockIndex 34), (blockIndex 226), mark34, mark226, template152, [
       (EN.Certificate.SharedKeys.v26806, maskMove340), (EN.Certificate.SharedKeys.v31830,
       maskMove864)]⟩,
     ⟨(blockIndex 34), (blockIndex 227), mark34, mark227, template152, [
       (EN.Certificate.SharedKeys.v26807, maskMove340), (EN.Certificate.SharedKeys.v31835,
       maskMove864)]⟩,
     ⟨(blockIndex 34), (blockIndex 228), mark34, mark228, template152, [
       (EN.Certificate.SharedKeys.v26804, maskMove340), (EN.Certificate.SharedKeys.v31779,
       maskMove864)]⟩,
     ⟨(blockIndex 34), (blockIndex 229), mark34, mark229, template152, [
       (EN.Certificate.SharedKeys.v26786, maskMove340), (EN.Certificate.SharedKeys.v31839,
       maskMove864)]⟩,
     ⟨(blockIndex 34), (blockIndex 230), mark34, mark230, template152, [
       (EN.Certificate.SharedKeys.v26795, maskMove340), (EN.Certificate.SharedKeys.v31842,
       maskMove864)]⟩,
     ⟨(blockIndex 34), (blockIndex 231), mark34, mark231, template152, [
       (EN.Certificate.SharedKeys.v26810, maskMove340), (EN.Certificate.SharedKeys.v31845,
       maskMove864)]⟩,
     ⟨(blockIndex 34), (blockIndex 232), mark34, mark232, template152, [
       (EN.Certificate.SharedKeys.v26808, maskMove340), (EN.Certificate.SharedKeys.v31790,
       maskMove864)]⟩,
     ⟨(blockIndex 34), (blockIndex 233), mark34, mark233, template152, [
       (EN.Certificate.SharedKeys.v26809, maskMove340), (EN.Certificate.SharedKeys.v31809,
       maskMove864)]⟩,
     ⟨(blockIndex 34), (blockIndex 234), mark34, mark234, template153, [
       (EN.Certificate.SharedKeys.v26220, maskMove344), (EN.Certificate.SharedKeys.v31814,
       maskMove870)]⟩,
     ⟨(blockIndex 34), (blockIndex 235), mark34, mark235, template153, [
       (EN.Certificate.SharedKeys.v26255, maskMove344), (EN.Certificate.SharedKeys.v31833,
       maskMove870)]⟩,
     ⟨(blockIndex 34), (blockIndex 236), mark34, mark236, template153, [
       (EN.Certificate.SharedKeys.v26257, maskMove344), (EN.Certificate.SharedKeys.v31834,
       maskMove870)]⟩] (by checked_rfl)

end Representatives3648

namespace Representatives3680


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 237), mark34, mark237, template153, [
      (EN.Certificate.SharedKeys.v26256, maskMove344), (EN.Certificate.SharedKeys.v31835,
      maskMove870)]⟩,
     ⟨(blockIndex 34), (blockIndex 238), mark34, mark238, template153, [
       (EN.Certificate.SharedKeys.v26230, maskMove344), (EN.Certificate.SharedKeys.v31821,
       maskMove870)]⟩,
     ⟨(blockIndex 34), (blockIndex 239), mark34, mark239, template153, [
       (EN.Certificate.SharedKeys.v26247, maskMove344), (EN.Certificate.SharedKeys.v31827,
       maskMove870)]⟩,
     ⟨(blockIndex 34), (blockIndex 240), mark34, mark240, template153, [
       (EN.Certificate.SharedKeys.v26239, maskMove344), (EN.Certificate.SharedKeys.v31776,
       maskMove870)]⟩,
     ⟨(blockIndex 34), (blockIndex 241), mark34, mark241, template153, [
       (EN.Certificate.SharedKeys.v26259, maskMove344), (EN.Certificate.SharedKeys.v31836,
       maskMove870)]⟩,
     ⟨(blockIndex 34), (blockIndex 242), mark34, mark242, template153, [
       (EN.Certificate.SharedKeys.v26258, maskMove344), (EN.Certificate.SharedKeys.v31787,
       maskMove870)]⟩,
     ⟨(blockIndex 34), (blockIndex 243), mark34, mark243, template153, [
       (EN.Certificate.SharedKeys.v26260, maskMove344), (EN.Certificate.SharedKeys.v31797,
       maskMove870)]⟩,
     ⟨(blockIndex 34), (blockIndex 244), mark34, mark244, template154, [
       (EN.Certificate.SharedKeys.v26909, maskMove346), (EN.Certificate.SharedKeys.v31880,
       maskMove873)]⟩,
     ⟨(blockIndex 34), (blockIndex 245), mark34, mark245, template154, [
       (EN.Certificate.SharedKeys.v26949, maskMove346), (EN.Certificate.SharedKeys.v31887,
       maskMove872)]⟩,
     ⟨(blockIndex 34), (blockIndex 246), mark34, mark246, template154, [
       (EN.Certificate.SharedKeys.v26950, maskMove346), (EN.Certificate.SharedKeys.v31892,
       maskMove872)]⟩,
     ⟨(blockIndex 34), (blockIndex 247), mark34, mark247, template154, [
       (EN.Certificate.SharedKeys.v26951, maskMove346), (EN.Certificate.SharedKeys.v31895,
       maskMove872)]⟩,
     ⟨(blockIndex 34), (blockIndex 248), mark34, mark248, template154, [
       (EN.Certificate.SharedKeys.v26948, maskMove346), (EN.Certificate.SharedKeys.v31858,
       maskMove872)]⟩,
     ⟨(blockIndex 34), (blockIndex 249), mark34, mark249, template154, [
       (EN.Certificate.SharedKeys.v26930, maskMove346), (EN.Certificate.SharedKeys.v31884,
       maskMove873)]⟩,
     ⟨(blockIndex 34), (blockIndex 250), mark34, mark250, template154, [
       (EN.Certificate.SharedKeys.v26939, maskMove346), (EN.Certificate.SharedKeys.v31890,
       maskMove873)]⟩,
     ⟨(blockIndex 34), (blockIndex 251), mark34, mark251, template154, [
       (EN.Certificate.SharedKeys.v26920, maskMove346), (EN.Certificate.SharedKeys.v31855,
       maskMove873)]⟩,
     ⟨(blockIndex 34), (blockIndex 252), mark34, mark252, template154, [
       (EN.Certificate.SharedKeys.v26954, maskMove346), (EN.Certificate.SharedKeys.v31896,
       maskMove873)]⟩,
     ⟨(blockIndex 34), (blockIndex 253), mark34, mark253, template154, [
       (EN.Certificate.SharedKeys.v26952, maskMove346), (EN.Certificate.SharedKeys.v31865,
       maskMove873)]⟩,
     ⟨(blockIndex 34), (blockIndex 254), mark34, mark254, template154, [
       (EN.Certificate.SharedKeys.v26953, maskMove346), (EN.Certificate.SharedKeys.v31872,
       maskMove873)]⟩,
     ⟨(blockIndex 34), (blockIndex 295), mark34, mark295, template155, [
       (EN.Certificate.SharedKeys.v30326, maskMove459), (EN.Certificate.SharedKeys.v31916,
       maskMove979)]⟩,
     ⟨(blockIndex 34), (blockIndex 296), mark34, mark296, template155, [
       (EN.Certificate.SharedKeys.v30343, maskMove459), (EN.Certificate.SharedKeys.v31923,
       maskMove977)]⟩,
     ⟨(blockIndex 34), (blockIndex 298), mark34, mark298, template155, [
       (EN.Certificate.SharedKeys.v30344, maskMove459), (EN.Certificate.SharedKeys.v31926,
       maskMove977)]⟩,
     ⟨(blockIndex 34), (blockIndex 299), mark34, mark299, template155, [
       (EN.Certificate.SharedKeys.v30334, maskMove459), (EN.Certificate.SharedKeys.v31920,
       maskMove979)]⟩,
     ⟨(blockIndex 34), (blockIndex 301), mark34, mark301, template155, [
       (EN.Certificate.SharedKeys.v30347, maskMove459), (EN.Certificate.SharedKeys.v31927,
       maskMove979)]⟩,
     ⟨(blockIndex 34), (blockIndex 302), mark34, mark302, template155, [
       (EN.Certificate.SharedKeys.v30345, maskMove459), (EN.Certificate.SharedKeys.v31904,
       maskMove979)]⟩,
     ⟨(blockIndex 34), (blockIndex 304), mark34, mark304, template155, [
       (EN.Certificate.SharedKeys.v30346, maskMove459), (EN.Certificate.SharedKeys.v31910,
       maskMove979)]⟩,
     ⟨(blockIndex 34), (blockIndex 305), mark34, mark305, template156, [
       (EN.Certificate.SharedKeys.v30778, maskMove463), (EN.Certificate.SharedKeys.v31970,
       maskMove983)]⟩,
     ⟨(blockIndex 34), (blockIndex 306), mark34, mark306, template156, [
       (EN.Certificate.SharedKeys.v30798, maskMove463), (EN.Certificate.SharedKeys.v31977,
       maskMove983)]⟩,
     ⟨(blockIndex 34), (blockIndex 308), mark34, mark308, template156, [
       (EN.Certificate.SharedKeys.v30799, maskMove463), (EN.Certificate.SharedKeys.v31981,
       maskMove983)]⟩,
     ⟨(blockIndex 34), (blockIndex 309), mark34, mark309, template156, [
       (EN.Certificate.SharedKeys.v30797, maskMove463), (EN.Certificate.SharedKeys.v31937,
       maskMove983)]⟩,
     ⟨(blockIndex 34), (blockIndex 310), mark34, mark310, template156, [
       (EN.Certificate.SharedKeys.v30787, maskMove463), (EN.Certificate.SharedKeys.v31985,
       maskMove983)]⟩,
     ⟨(blockIndex 34), (blockIndex 312), mark34, mark312, template156, [
       (EN.Certificate.SharedKeys.v30802, maskMove463), (EN.Certificate.SharedKeys.v31988,
       maskMove983)]⟩,
     ⟨(blockIndex 34), (blockIndex 313), mark34, mark313, template156, [
       (EN.Certificate.SharedKeys.v30800, maskMove463), (EN.Certificate.SharedKeys.v31949,
       maskMove983)]⟩] (by checked_rfl)

end Representatives3680

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives3712


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 315), mark34, mark315, template156, [
      (EN.Certificate.SharedKeys.v30801, maskMove463), (EN.Certificate.SharedKeys.v31964,
      maskMove983)]⟩,
     ⟨(blockIndex 34), (blockIndex 316), mark34, mark316, template157, [
       (EN.Certificate.SharedKeys.v30369, maskMove472), (EN.Certificate.SharedKeys.v31968,
       maskMove999)]⟩,
     ⟨(blockIndex 34), (blockIndex 317), mark34, mark317, template157, [
       (EN.Certificate.SharedKeys.v30383, maskMove472), (EN.Certificate.SharedKeys.v31980,
       maskMove999)]⟩,
     ⟨(blockIndex 34), (blockIndex 319), mark34, mark319, template157, [
       (EN.Certificate.SharedKeys.v30384, maskMove472), (EN.Certificate.SharedKeys.v31981,
       maskMove999)]⟩,
     ⟨(blockIndex 34), (blockIndex 320), mark34, mark320, template157, [
       (EN.Certificate.SharedKeys.v30377, maskMove472), (EN.Certificate.SharedKeys.v31974,
       maskMove999)]⟩,
     ⟨(blockIndex 34), (blockIndex 322), mark34, mark322, template157, [
       (EN.Certificate.SharedKeys.v30369, maskMove474), (EN.Certificate.SharedKeys.v31935,
       maskMove999)]⟩,
     ⟨(blockIndex 34), (blockIndex 323), mark34, mark323, template157, [
       (EN.Certificate.SharedKeys.v30385, maskMove472), (EN.Certificate.SharedKeys.v31982,
       maskMove999)]⟩,
     ⟨(blockIndex 34), (blockIndex 324), mark34, mark324, template157, [
       (EN.Certificate.SharedKeys.v30383, maskMove474), (EN.Certificate.SharedKeys.v31946,
       maskMove999)]⟩,
     ⟨(blockIndex 34), (blockIndex 326), mark34, mark326, template157, [
       (EN.Certificate.SharedKeys.v30384, maskMove474), (EN.Certificate.SharedKeys.v31955,
       maskMove999)]⟩,
     ⟨(blockIndex 34), (blockIndex 327), mark34, mark327, template158, [
       (EN.Certificate.SharedKeys.v30830, maskMove477), (EN.Certificate.SharedKeys.v32019,
       maskMove1007)]⟩,
     ⟨(blockIndex 34), (blockIndex 328), mark34, mark328, template158, [
       (EN.Certificate.SharedKeys.v30847, maskMove477), (EN.Certificate.SharedKeys.v32026,
       maskMove1005)]⟩,
     ⟨(blockIndex 34), (blockIndex 330), mark34, mark330, template158, [
       (EN.Certificate.SharedKeys.v30848, maskMove477), (EN.Certificate.SharedKeys.v32029,
       maskMove1005)]⟩,
     ⟨(blockIndex 34), (blockIndex 331), mark34, mark331, template158, [
       (EN.Certificate.SharedKeys.v30846, maskMove477), (EN.Certificate.SharedKeys.v31999,
       maskMove1005)]⟩,
     ⟨(blockIndex 34), (blockIndex 332), mark34, mark332, template158, [
       (EN.Certificate.SharedKeys.v30839, maskMove477), (EN.Certificate.SharedKeys.v32023,
       maskMove1007)]⟩,
     ⟨(blockIndex 34), (blockIndex 334), mark34, mark334, template158, [
       (EN.Certificate.SharedKeys.v30830, maskMove479), (EN.Certificate.SharedKeys.v31997,
       maskMove1007)]⟩,
     ⟨(blockIndex 34), (blockIndex 335), mark34, mark335, template158, [
       (EN.Certificate.SharedKeys.v30849, maskMove477), (EN.Certificate.SharedKeys.v32030,
       maskMove1007)]⟩,
     ⟨(blockIndex 34), (blockIndex 336), mark34, mark336, template158, [
       (EN.Certificate.SharedKeys.v30847, maskMove479), (EN.Certificate.SharedKeys.v32007,
       maskMove1007)]⟩,
     ⟨(blockIndex 34), (blockIndex 338), mark34, mark338, template158, [
       (EN.Certificate.SharedKeys.v30848, maskMove479), (EN.Certificate.SharedKeys.v32013,
       maskMove1007)]⟩,
     ⟨(blockIndex 35), (blockIndex 35), mark35, mark35, template109, [
       (EN.Certificate.SharedKeys.v02393, maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 36), mark35, mark36, template110, [
       (EN.Certificate.SharedKeys.v05967, maskMove17)]⟩,
     ⟨(blockIndex 35), (blockIndex 37), mark35, mark37, template111, [
       (EN.Certificate.SharedKeys.v06853, maskMove21)]⟩,
     ⟨(blockIndex 35), (blockIndex 38), mark35, mark38, template111, [
       (EN.Certificate.SharedKeys.v06908, maskMove21)]⟩,
     ⟨(blockIndex 35), (blockIndex 40), mark35, mark40, template111, [
       (EN.Certificate.SharedKeys.v06964, maskMove21)]⟩,
     ⟨(blockIndex 35), (blockIndex 41), mark35, mark41, template111, [
       (EN.Certificate.SharedKeys.v06939, maskMove21)]⟩,
     ⟨(blockIndex 35), (blockIndex 42), mark35, mark42, template111, [
       (EN.Certificate.SharedKeys.v06991, maskMove21)]⟩,
     ⟨(blockIndex 35), (blockIndex 44), mark35, mark44, template111, [
       (EN.Certificate.SharedKeys.v07003, maskMove21)]⟩,
     ⟨(blockIndex 35), (blockIndex 45), mark35, mark45, template111, [
       (EN.Certificate.SharedKeys.v07009, maskMove21)]⟩,
     ⟨(blockIndex 35), (blockIndex 56), mark35, mark56, template112, [
       (EN.Certificate.SharedKeys.v02410, maskMove3)]⟩,
     ⟨(blockIndex 35), (blockIndex 57), mark35, mark57, template113, [
       (EN.Certificate.SharedKeys.v05944, maskMove26)]⟩,
     ⟨(blockIndex 35), (blockIndex 61), mark35, mark61, template114, [
       (EN.Certificate.SharedKeys.v06893, maskMove27)]⟩,
     ⟨(blockIndex 35), (blockIndex 62), mark35, mark62, template114, [
       (EN.Certificate.SharedKeys.v06839, maskMove28)]⟩,
     ⟨(blockIndex 35), (blockIndex 63), mark35, mark63, template114, [
       (EN.Certificate.SharedKeys.v06885, maskMove28)]⟩] (by checked_rfl)

end Representatives3712

namespace Representatives3744


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 64), mark35, mark64, template114, [
      (EN.Certificate.SharedKeys.v06950, maskMove28)]⟩,
     ⟨(blockIndex 35), (blockIndex 65), mark35, mark65, template114, [
       (EN.Certificate.SharedKeys.v06925, maskMove28)]⟩,
     ⟨(blockIndex 35), (blockIndex 66), mark35, mark66, template114, [
       (EN.Certificate.SharedKeys.v06976, maskMove28)]⟩,
     ⟨(blockIndex 35), (blockIndex 67), mark35, mark67, template114, [
       (EN.Certificate.SharedKeys.v06989, maskMove28)]⟩,
     ⟨(blockIndex 35), (blockIndex 68), mark35, mark68, template114, [
       (EN.Certificate.SharedKeys.v06969, maskMove28)]⟩,
     ⟨(blockIndex 35), (blockIndex 69), mark35, mark69, template114, [
       (EN.Certificate.SharedKeys.v06982, maskMove28)]⟩,
     ⟨(blockIndex 35), (blockIndex 70), mark35, mark70, template115, [
       (EN.Certificate.SharedKeys.v08961, maskMove29)]⟩,
     ⟨(blockIndex 35), (blockIndex 71), mark35, mark71, template115, [
       (EN.Certificate.SharedKeys.v08946, maskMove30)]⟩,
     ⟨(blockIndex 35), (blockIndex 72), mark35, mark72, template115, [
       (EN.Certificate.SharedKeys.v08992, maskMove30)]⟩,
     ⟨(blockIndex 35), (blockIndex 73), mark35, mark73, template115, [
       (EN.Certificate.SharedKeys.v09018, maskMove30)]⟩,
     ⟨(blockIndex 35), (blockIndex 74), mark35, mark74, template115, [
       (EN.Certificate.SharedKeys.v09038, maskMove30)]⟩,
     ⟨(blockIndex 35), (blockIndex 75), mark35, mark75, template115, [
       (EN.Certificate.SharedKeys.v09066, maskMove30)]⟩,
     ⟨(blockIndex 35), (blockIndex 76), mark35, mark76, template115, [
       (EN.Certificate.SharedKeys.v09072, maskMove30)]⟩,
     ⟨(blockIndex 35), (blockIndex 77), mark35, mark77, template115, [
       (EN.Certificate.SharedKeys.v09052, maskMove30)]⟩,
     ⟨(blockIndex 35), (blockIndex 78), mark35, mark78, template115, [
       (EN.Certificate.SharedKeys.v09059, maskMove30)]⟩,
     ⟨(blockIndex 35), (blockIndex 79), mark35, mark79, template116, [
       (EN.Certificate.SharedKeys.v09400, maskMove31)]⟩,
     ⟨(blockIndex 35), (blockIndex 80), mark35, mark80, template116, [
       (EN.Certificate.SharedKeys.v09392, maskMove33)]⟩,
     ⟨(blockIndex 35), (blockIndex 81), mark35, mark81, template116, [
       (EN.Certificate.SharedKeys.v09429, maskMove33)]⟩,
     ⟨(blockIndex 35), (blockIndex 82), mark35, mark82, template116, [
       (EN.Certificate.SharedKeys.v09453, maskMove33)]⟩,
     ⟨(blockIndex 35), (blockIndex 83), mark35, mark83, template116, [
       (EN.Certificate.SharedKeys.v09436, maskMove34)]⟩,
     ⟨(blockIndex 35), (blockIndex 84), mark35, mark84, template116, [
       (EN.Certificate.SharedKeys.v09465, maskMove33)]⟩,
     ⟨(blockIndex 35), (blockIndex 85), mark35, mark85, template116, [
       (EN.Certificate.SharedKeys.v09485, maskMove33)]⟩,
     ⟨(blockIndex 35), (blockIndex 86), mark35, mark86, template116, [
       (EN.Certificate.SharedKeys.v09490, maskMove33)]⟩,
     ⟨(blockIndex 35), (blockIndex 87), mark35, mark87, template116, [
       (EN.Certificate.SharedKeys.v09472, maskMove33)]⟩,
     ⟨(blockIndex 35), (blockIndex 88), mark35, mark88, template116, [
       (EN.Certificate.SharedKeys.v09478, maskMove33)]⟩,
     ⟨(blockIndex 35), (blockIndex 132), mark35, mark132, template117, [
       (EN.Certificate.SharedKeys.v08985, maskMove47)]⟩,
     ⟨(blockIndex 35), (blockIndex 133), mark35, mark133, template117, [
       (EN.Certificate.SharedKeys.v08938, maskMove47)]⟩,
     ⟨(blockIndex 35), (blockIndex 135), mark35, mark135, template117, [
       (EN.Certificate.SharedKeys.v09011, maskMove47)]⟩,
     ⟨(blockIndex 35), (blockIndex 136), mark35, mark136, template117, [
       (EN.Certificate.SharedKeys.v09037, maskMove47)]⟩,
     ⟨(blockIndex 35), (blockIndex 138), mark35, mark138, template117, [
       (EN.Certificate.SharedKeys.v09031, maskMove47)]⟩,
     ⟨(blockIndex 35), (blockIndex 139), mark35, mark139, template117, [
       (EN.Certificate.SharedKeys.v09044, maskMove47)]⟩,
     ⟨(blockIndex 35), (blockIndex 141), mark35, mark141, template118, [
       (EN.Certificate.SharedKeys.v09422, maskMove49)]⟩] (by checked_rfl)

end Representatives3744

end EN.Certificate.ReplayFlagActions.Block341
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives3776


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 142), mark35, mark142, template118, [
      (EN.Certificate.SharedKeys.v09384, maskMove51)]⟩,
     ⟨(blockIndex 35), (blockIndex 144), mark35, mark144, template118, [
       (EN.Certificate.SharedKeys.v09446, maskMove51)]⟩,
     ⟨(blockIndex 35), (blockIndex 145), mark35, mark145, template118, [
       (EN.Certificate.SharedKeys.v09421, maskMove51)]⟩,
     ⟨(blockIndex 35), (blockIndex 146), mark35, mark146, template118, [
       (EN.Certificate.SharedKeys.v09464, maskMove49)]⟩,
     ⟨(blockIndex 35), (blockIndex 148), mark35, mark148, template118, [
       (EN.Certificate.SharedKeys.v09458, maskMove51)]⟩,
     ⟨(blockIndex 35), (blockIndex 149), mark35, mark149, template118, [
       (EN.Certificate.SharedKeys.v09463, maskMove51)]⟩,
     ⟨(blockIndex 35), (blockIndex 151), mark35, mark151, template119, [
       (EN.Certificate.SharedKeys.v12172, maskMove53)]⟩,
     ⟨(blockIndex 35), (blockIndex 152), mark35, mark152, template119, [
       (EN.Certificate.SharedKeys.v12158, maskMove56)]⟩,
     ⟨(blockIndex 35), (blockIndex 154), mark35, mark154, template119, [
       (EN.Certificate.SharedKeys.v12189, maskMove57)]⟩,
     ⟨(blockIndex 35), (blockIndex 155), mark35, mark155, template119, [
       (EN.Certificate.SharedKeys.v12207, maskMove56)]⟩,
     ⟨(blockIndex 35), (blockIndex 157), mark35, mark157, template119, [
       (EN.Certificate.SharedKeys.v12220, maskMove57)]⟩,
     ⟨(blockIndex 35), (blockIndex 158), mark35, mark158, template119, [
       (EN.Certificate.SharedKeys.v12201, maskMove57)]⟩,
     ⟨(blockIndex 35), (blockIndex 159), mark35, mark159, template119, [
       (EN.Certificate.SharedKeys.v12213, maskMove56)]⟩,
     ⟨(blockIndex 35), (blockIndex 161), mark35, mark161, template120, [
       (EN.Certificate.SharedKeys.v12260, maskMove58)]⟩,
     ⟨(blockIndex 35), (blockIndex 162), mark35, mark162, template120, [
       (EN.Certificate.SharedKeys.v12252, maskMove69)]⟩,
     ⟨(blockIndex 35), (blockIndex 164), mark35, mark164, template120, [
       (EN.Certificate.SharedKeys.v12268, maskMove71)]⟩,
     ⟨(blockIndex 35), (blockIndex 165), mark35, mark165, template120, [
       (EN.Certificate.SharedKeys.v12258, maskMove72)]⟩,
     ⟨(blockIndex 35), (blockIndex 166), mark35, mark166, template120, [
       (EN.Certificate.SharedKeys.v12279, maskMove65)]⟩,
     ⟨(blockIndex 35), (blockIndex 168), mark35, mark168, template120, [
       (EN.Certificate.SharedKeys.v12284, maskMove71)]⟩,
     ⟨(blockIndex 35), (blockIndex 169), mark35, mark169, template120, [
       (EN.Certificate.SharedKeys.v12273, maskMove71)]⟩,
     ⟨(blockIndex 35), (blockIndex 170), mark35, mark170, template120, [
       (EN.Certificate.SharedKeys.v12278, maskMove70)]⟩,
     ⟨(blockIndex 35), (blockIndex 172), mark35, mark172, template121, [
       (EN.Certificate.SharedKeys.v02353, maskMove0)]⟩,
     ⟨(blockIndex 35), (blockIndex 173), mark35, mark173, template122, [
       (EN.Certificate.SharedKeys.v12004, maskMove74)]⟩,
     ⟨(blockIndex 35), (blockIndex 174), mark35, mark174, template121, [
       (EN.Certificate.SharedKeys.v02328, maskMove4)]⟩,
     ⟨(blockIndex 35), (blockIndex 175), mark35, mark175, template122, [
       (EN.Certificate.SharedKeys.v11996, maskMove77)]⟩,
     ⟨(blockIndex 35), (blockIndex 178), mark35, mark178, template121, [
       (EN.Certificate.SharedKeys.v02376, maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 179), mark35, mark179, template122, [
       (EN.Certificate.SharedKeys.v11961, maskMove78)]⟩,
     ⟨(blockIndex 35), (blockIndex 180), mark35, mark180, template121, [
       (EN.Certificate.SharedKeys.v02408, maskMove4)]⟩,
     ⟨(blockIndex 35), (blockIndex 181), mark35, mark181, template122, [
       (EN.Certificate.SharedKeys.v12015, maskMove77)]⟩,
     ⟨(blockIndex 35), (blockIndex 184), mark35, mark184, template121, [
       (EN.Certificate.SharedKeys.v02392, maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 185), mark35, mark185, template122, [
       (EN.Certificate.SharedKeys.v12009, maskMove78)]⟩,
     ⟨(blockIndex 35), (blockIndex 186), mark35, mark186, template122, [
       (EN.Certificate.SharedKeys.v11978, maskMove78)]⟩] (by checked_rfl)

end Representatives3776

namespace Representatives3808


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 187), mark35, mark187, template123, [
      (EN.Certificate.SharedKeys.v12495, maskMove79)]⟩,
     ⟨(blockIndex 35), (blockIndex 188), mark35, mark188, template123, [
       (EN.Certificate.SharedKeys.v12488, maskMove85)]⟩,
     ⟨(blockIndex 35), (blockIndex 190), mark35, mark190, template123, [
       (EN.Certificate.SharedKeys.v12467, maskMove87)]⟩,
     ⟨(blockIndex 35), (blockIndex 191), mark35, mark191, template123, [
       (EN.Certificate.SharedKeys.v12467, maskMove88)]⟩,
     ⟨(blockIndex 35), (blockIndex 192), mark35, mark192, template123, [
       (EN.Certificate.SharedKeys.v12513, maskMove85)]⟩,
     ⟨(blockIndex 35), (blockIndex 194), mark35, mark194, template123, [
       (EN.Certificate.SharedKeys.v12508, maskMove87)]⟩,
     ⟨(blockIndex 35), (blockIndex 195), mark35, mark195, template123, [
       (EN.Certificate.SharedKeys.v12503, maskMove87)]⟩,
     ⟨(blockIndex 35), (blockIndex 196), mark35, mark196, template124, [
       (EN.Certificate.SharedKeys.v13054, maskMove89)]⟩,
     ⟨(blockIndex 35), (blockIndex 197), mark35, mark197, template124, [
       (EN.Certificate.SharedKeys.v13102, maskMove89)]⟩,
     ⟨(blockIndex 35), (blockIndex 199), mark35, mark199, template124, [
       (EN.Certificate.SharedKeys.v13124, maskMove89)]⟩,
     ⟨(blockIndex 35), (blockIndex 200), mark35, mark200, template124, [
       (EN.Certificate.SharedKeys.v13104, maskMove91)]⟩,
     ⟨(blockIndex 35), (blockIndex 202), mark35, mark202, template124, [
       (EN.Certificate.SharedKeys.v13126, maskMove91)]⟩,
     ⟨(blockIndex 35), (blockIndex 203), mark35, mark203, template124, [
       (EN.Certificate.SharedKeys.v13138, maskMove89)]⟩,
     ⟨(blockIndex 35), (blockIndex 204), mark35, mark204, template124, [
       (EN.Certificate.SharedKeys.v13134, maskMove89)]⟩,
     ⟨(blockIndex 35), (blockIndex 205), mark35, mark205, template125, [
       (EN.Certificate.SharedKeys.v13230, maskMove92)]⟩,
     ⟨(blockIndex 35), (blockIndex 206), mark35, mark206, template125, [
       (EN.Certificate.SharedKeys.v13285, maskMove92)]⟩,
     ⟨(blockIndex 35), (blockIndex 208), mark35, mark208, template125, [
       (EN.Certificate.SharedKeys.v13316, maskMove92)]⟩,
     ⟨(blockIndex 35), (blockIndex 209), mark35, mark209, template125, [
       (EN.Certificate.SharedKeys.v13186, maskMove92)]⟩,
     ⟨(blockIndex 35), (blockIndex 210), mark35, mark210, template125, [
       (EN.Certificate.SharedKeys.v13380, maskMove92)]⟩,
     ⟨(blockIndex 35), (blockIndex 212), mark35, mark212, template125, [
       (EN.Certificate.SharedKeys.v13341, maskMove92)]⟩,
     ⟨(blockIndex 35), (blockIndex 213), mark35, mark213, template125, [
       (EN.Certificate.SharedKeys.v13386, maskMove92)]⟩,
     ⟨(blockIndex 35), (blockIndex 214), mark35, mark214, template125, [
       (EN.Certificate.SharedKeys.v13360, maskMove92)]⟩,
     ⟨(blockIndex 35), (blockIndex 215), mark35, mark215, template126, [
       (EN.Certificate.SharedKeys.v13096, maskMove97)]⟩,
     ⟨(blockIndex 35), (blockIndex 216), mark35, mark216, template126, [
       (EN.Certificate.SharedKeys.v13036, maskMove97)]⟩,
     ⟨(blockIndex 35), (blockIndex 217), mark35, mark217, template126, [
       (EN.Certificate.SharedKeys.v13091, maskMove97)]⟩,
     ⟨(blockIndex 35), (blockIndex 218), mark35, mark218, template126, [
       (EN.Certificate.SharedKeys.v13077, maskMove97)]⟩,
     ⟨(blockIndex 35), (blockIndex 219), mark35, mark219, template126, [
       (EN.Certificate.SharedKeys.v13064, maskMove97)]⟩,
     ⟨(blockIndex 35), (blockIndex 220), mark35, mark220, template126, [
       (EN.Certificate.SharedKeys.v13100, maskMove97)]⟩,
     ⟨(blockIndex 35), (blockIndex 221), mark35, mark221, template126, [
       (EN.Certificate.SharedKeys.v13057, maskMove97)]⟩,
     ⟨(blockIndex 35), (blockIndex 222), mark35, mark222, template126, [
       (EN.Certificate.SharedKeys.v13070, maskMove97)]⟩,
     ⟨(blockIndex 35), (blockIndex 223), mark35, mark223, template126, [
       (EN.Certificate.SharedKeys.v13084, maskMove97)]⟩,
     ⟨(blockIndex 35), (blockIndex 224), mark35, mark224, template127, [
       (EN.Certificate.SharedKeys.v13277, maskMove98)]⟩] (by checked_rfl)

end Representatives3808

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives3840


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 225), mark35, mark225, template127, [
      (EN.Certificate.SharedKeys.v13222, maskMove99)]⟩,
     ⟨(blockIndex 35), (blockIndex 226), mark35, mark226, template127, [
       (EN.Certificate.SharedKeys.v13269, maskMove99)]⟩,
     ⟨(blockIndex 35), (blockIndex 227), mark35, mark227, template127, [
       (EN.Certificate.SharedKeys.v13308, maskMove99)]⟩,
     ⟨(blockIndex 35), (blockIndex 228), mark35, mark228, template127, [
       (EN.Certificate.SharedKeys.v13178, maskMove99)]⟩,
     ⟨(blockIndex 35), (blockIndex 229), mark35, mark229, template127, [
       (EN.Certificate.SharedKeys.v13372, maskMove99)]⟩,
     ⟨(blockIndex 35), (blockIndex 230), mark35, mark230, template127, [
       (EN.Certificate.SharedKeys.v13378, maskMove99)]⟩,
     ⟨(blockIndex 35), (blockIndex 231), mark35, mark231, template127, [
       (EN.Certificate.SharedKeys.v13365, maskMove99)]⟩,
     ⟨(blockIndex 35), (blockIndex 232), mark35, mark232, template127, [
       (EN.Certificate.SharedKeys.v13333, maskMove99)]⟩,
     ⟨(blockIndex 35), (blockIndex 233), mark35, mark233, template127, [
       (EN.Certificate.SharedKeys.v13352, maskMove99)]⟩,
     ⟨(blockIndex 35), (blockIndex 234), mark35, mark234, template128, [
       (EN.Certificate.SharedKeys.v13892, maskMove100)]⟩,
     ⟨(blockIndex 35), (blockIndex 235), mark35, mark235, template128, [
       (EN.Certificate.SharedKeys.v13884, maskMove101)]⟩,
     ⟨(blockIndex 35), (blockIndex 236), mark35, mark236, template128, [
       (EN.Certificate.SharedKeys.v13929, maskMove101)]⟩,
     ⟨(blockIndex 35), (blockIndex 237), mark35, mark237, template128, [
       (EN.Certificate.SharedKeys.v13961, maskMove101)]⟩,
     ⟨(blockIndex 35), (blockIndex 238), mark35, mark238, template128, [
       (EN.Certificate.SharedKeys.v14034, maskMove101)]⟩,
     ⟨(blockIndex 35), (blockIndex 239), mark35, mark239, template128, [
       (EN.Certificate.SharedKeys.v14048, maskMove101)]⟩,
     ⟨(blockIndex 35), (blockIndex 240), mark35, mark240, template128, [
       (EN.Certificate.SharedKeys.v14003, maskMove100)]⟩,
     ⟨(blockIndex 35), (blockIndex 241), mark35, mark241, template128, [
       (EN.Certificate.SharedKeys.v14041, maskMove101)]⟩,
     ⟨(blockIndex 35), (blockIndex 242), mark35, mark242, template128, [
       (EN.Certificate.SharedKeys.v13995, maskMove101)]⟩,
     ⟨(blockIndex 35), (blockIndex 243), mark35, mark243, template128, [
       (EN.Certificate.SharedKeys.v14021, maskMove101)]⟩,
     ⟨(blockIndex 35), (blockIndex 244), mark35, mark244, template129, [
       (EN.Certificate.SharedKeys.v14168, maskMove102)]⟩,
     ⟨(blockIndex 35), (blockIndex 245), mark35, mark245, template129, [
       (EN.Certificate.SharedKeys.v14160, maskMove103)]⟩,
     ⟨(blockIndex 35), (blockIndex 246), mark35, mark246, template129, [
       (EN.Certificate.SharedKeys.v14205, maskMove103)]⟩,
     ⟨(blockIndex 35), (blockIndex 247), mark35, mark247, template129, [
       (EN.Certificate.SharedKeys.v14237, maskMove103)]⟩,
     ⟨(blockIndex 35), (blockIndex 248), mark35, mark248, template129, [
       (EN.Certificate.SharedKeys.v14098, maskMove103)]⟩,
     ⟨(blockIndex 35), (blockIndex 249), mark35, mark249, template129, [
       (EN.Certificate.SharedKeys.v14310, maskMove103)]⟩,
     ⟨(blockIndex 35), (blockIndex 250), mark35, mark250, template129, [
       (EN.Certificate.SharedKeys.v14324, maskMove103)]⟩,
     ⟨(blockIndex 35), (blockIndex 251), mark35, mark251, template129, [
       (EN.Certificate.SharedKeys.v14279, maskMove102)]⟩,
     ⟨(blockIndex 35), (blockIndex 252), mark35, mark252, template129, [
       (EN.Certificate.SharedKeys.v14317, maskMove103)]⟩,
     ⟨(blockIndex 35), (blockIndex 253), mark35, mark253, template129, [
       (EN.Certificate.SharedKeys.v14271, maskMove103)]⟩,
     ⟨(blockIndex 35), (blockIndex 254), mark35, mark254, template129, [
       (EN.Certificate.SharedKeys.v14297, maskMove103)]⟩,
     ⟨(blockIndex 35), (blockIndex 295), mark35, mark295, template130, [
       (EN.Certificate.SharedKeys.v13922, maskMove114)]⟩,
     ⟨(blockIndex 35), (blockIndex 296), mark35, mark296, template130, [
       (EN.Certificate.SharedKeys.v13876, maskMove114)]⟩] (by checked_rfl)

end Representatives3840

namespace Representatives3872


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 298), mark35, mark298, template130, [
      (EN.Certificate.SharedKeys.v13954, maskMove114)]⟩,
     ⟨(blockIndex 35), (blockIndex 299), mark35, mark299, template130, [
       (EN.Certificate.SharedKeys.v14033, maskMove114)]⟩,
     ⟨(blockIndex 35), (blockIndex 301), mark35, mark301, template130, [
       (EN.Certificate.SharedKeys.v14027, maskMove114)]⟩,
     ⟨(blockIndex 35), (blockIndex 302), mark35, mark302, template130, [
       (EN.Certificate.SharedKeys.v13987, maskMove114)]⟩,
     ⟨(blockIndex 35), (blockIndex 304), mark35, mark304, template130, [
       (EN.Certificate.SharedKeys.v14014, maskMove114)]⟩,
     ⟨(blockIndex 35), (blockIndex 305), mark35, mark305, template131, [
       (EN.Certificate.SharedKeys.v14198, maskMove116)]⟩,
     ⟨(blockIndex 35), (blockIndex 306), mark35, mark306, template131, [
       (EN.Certificate.SharedKeys.v14152, maskMove116)]⟩,
     ⟨(blockIndex 35), (blockIndex 308), mark35, mark308, template131, [
       (EN.Certificate.SharedKeys.v14230, maskMove116)]⟩,
     ⟨(blockIndex 35), (blockIndex 309), mark35, mark309, template131, [
       (EN.Certificate.SharedKeys.v14091, maskMove116)]⟩,
     ⟨(blockIndex 35), (blockIndex 310), mark35, mark310, template131, [
       (EN.Certificate.SharedKeys.v14309, maskMove116)]⟩,
     ⟨(blockIndex 35), (blockIndex 312), mark35, mark312, template131, [
       (EN.Certificate.SharedKeys.v14303, maskMove116)]⟩,
     ⟨(blockIndex 35), (blockIndex 313), mark35, mark313, template131, [
       (EN.Certificate.SharedKeys.v14263, maskMove116)]⟩,
     ⟨(blockIndex 35), (blockIndex 315), mark35, mark315, template131, [
       (EN.Certificate.SharedKeys.v14290, maskMove116)]⟩,
     ⟨(blockIndex 35), (blockIndex 316), mark35, mark316, template132, [
       (EN.Certificate.SharedKeys.v14371, maskMove118)]⟩,
     ⟨(blockIndex 35), (blockIndex 317), mark35, mark317, template132, [
       (EN.Certificate.SharedKeys.v14363, maskMove121)]⟩,
     ⟨(blockIndex 35), (blockIndex 319), mark35, mark319, template132, [
       (EN.Certificate.SharedKeys.v14385, maskMove122)]⟩,
     ⟨(blockIndex 35), (blockIndex 320), mark35, mark320, template132, [
       (EN.Certificate.SharedKeys.v14396, maskMove121)]⟩,
     ⟨(blockIndex 35), (blockIndex 322), mark35, mark322, template132, [
       (EN.Certificate.SharedKeys.v14371, maskMove123)]⟩,
     ⟨(blockIndex 35), (blockIndex 323), mark35, mark323, template132, [
       (EN.Certificate.SharedKeys.v14391, maskMove122)]⟩,
     ⟨(blockIndex 35), (blockIndex 324), mark35, mark324, template132, [
       (EN.Certificate.SharedKeys.v14363, maskMove126)]⟩,
     ⟨(blockIndex 35), (blockIndex 326), mark35, mark326, template132, [
       (EN.Certificate.SharedKeys.v14385, maskMove127)]⟩,
     ⟨(blockIndex 35), (blockIndex 327), mark35, mark327, template133, [
       (EN.Certificate.SharedKeys.v14463, maskMove128)]⟩,
     ⟨(blockIndex 35), (blockIndex 328), mark35, mark328, template133, [
       (EN.Certificate.SharedKeys.v14455, maskMove131)]⟩,
     ⟨(blockIndex 35), (blockIndex 330), mark35, mark330, template133, [
       (EN.Certificate.SharedKeys.v14477, maskMove132)]⟩,
     ⟨(blockIndex 35), (blockIndex 331), mark35, mark331, template133, [
       (EN.Certificate.SharedKeys.v14416, maskMove132)]⟩,
     ⟨(blockIndex 35), (blockIndex 332), mark35, mark332, template133, [
       (EN.Certificate.SharedKeys.v14488, maskMove131)]⟩,
     ⟨(blockIndex 35), (blockIndex 334), mark35, mark334, template133, [
       (EN.Certificate.SharedKeys.v14463, maskMove133)]⟩,
     ⟨(blockIndex 35), (blockIndex 335), mark35, mark335, template133, [
       (EN.Certificate.SharedKeys.v14483, maskMove132)]⟩,
     ⟨(blockIndex 35), (blockIndex 336), mark35, mark336, template133, [
       (EN.Certificate.SharedKeys.v14455, maskMove136)]⟩,
     ⟨(blockIndex 35), (blockIndex 338), mark35, mark338, template133, [
       (EN.Certificate.SharedKeys.v14477, maskMove137)]⟩,
     ⟨(blockIndex 36), (blockIndex 36), mark36, mark36, template134, [
       (EN.Certificate.SharedKeys.v16509, maskMove149), (EN.Certificate.SharedKeys.v24324,
       maskMove686)]⟩,
     ⟨(blockIndex 36), (blockIndex 37), mark36, mark37, template136, [
       (EN.Certificate.SharedKeys.v17258, maskMove152), (EN.Certificate.SharedKeys.v24372,
       maskMove688)]⟩] (by checked_rfl)

end Representatives3872

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives3904


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 38), mark36, mark38, template136, [
      (EN.Certificate.SharedKeys.v17267, maskMove152), (EN.Certificate.SharedKeys.v24389,
      maskMove688)]⟩,
     ⟨(blockIndex 36), (blockIndex 40), mark36, mark40, template136, [
       (EN.Certificate.SharedKeys.v17275, maskMove152), (EN.Certificate.SharedKeys.v24395,
       maskMove688)]⟩,
     ⟨(blockIndex 36), (blockIndex 41), mark36, mark41, template136, [
       (EN.Certificate.SharedKeys.v17272, maskMove152), (EN.Certificate.SharedKeys.v24380,
       maskMove688)]⟩,
     ⟨(blockIndex 36), (blockIndex 42), mark36, mark42, template136, [
       (EN.Certificate.SharedKeys.v17267, maskMove154), (EN.Certificate.SharedKeys.v24405,
       maskMove688)]⟩,
     ⟨(blockIndex 36), (blockIndex 44), mark36, mark44, template136, [
       (EN.Certificate.SharedKeys.v17272, maskMove154), (EN.Certificate.SharedKeys.v24400,
       maskMove688)]⟩,
     ⟨(blockIndex 36), (blockIndex 45), mark36, mark45, template136, [
       (EN.Certificate.SharedKeys.v17276, maskMove152), (EN.Certificate.SharedKeys.v24411,
       maskMove688)]⟩,
     ⟨(blockIndex 36), (blockIndex 57), mark36, mark57, template138, [
       (EN.Certificate.SharedKeys.v18382, maskMove164), (EN.Certificate.SharedKeys.v26058,
       maskMove696)]⟩,
     ⟨(blockIndex 36), (blockIndex 61), mark36, mark61, template139, [
       (EN.Certificate.SharedKeys.v18565, maskMove165), (EN.Certificate.SharedKeys.v26225,
       maskMove698)]⟩,
     ⟨(blockIndex 36), (blockIndex 62), mark36, mark62, template139, [
       (EN.Certificate.SharedKeys.v18574, maskMove165), (EN.Certificate.SharedKeys.v26235,
       maskMove698)]⟩,
     ⟨(blockIndex 36), (blockIndex 63), mark36, mark63, template139, [
       (EN.Certificate.SharedKeys.v18582, maskMove165), (EN.Certificate.SharedKeys.v26252,
       maskMove698)]⟩,
     ⟨(blockIndex 36), (blockIndex 64), mark36, mark64, template139, [
       (EN.Certificate.SharedKeys.v18595, maskMove165), (EN.Certificate.SharedKeys.v26259,
       maskMove698)]⟩,
     ⟨(blockIndex 36), (blockIndex 65), mark36, mark65, template139, [
       (EN.Certificate.SharedKeys.v18589, maskMove165), (EN.Certificate.SharedKeys.v26244,
       maskMove698)]⟩,
     ⟨(blockIndex 36), (blockIndex 66), mark36, mark66, template139, [
       (EN.Certificate.SharedKeys.v18600, maskMove165), (EN.Certificate.SharedKeys.v26265,
       maskMove698)]⟩,
     ⟨(blockIndex 36), (blockIndex 67), mark36, mark67, template139, [
       (EN.Certificate.SharedKeys.v18604, maskMove165), (EN.Certificate.SharedKeys.v26274,
       maskMove698)]⟩,
     ⟨(blockIndex 36), (blockIndex 68), mark36, mark68, template139, [
       (EN.Certificate.SharedKeys.v18609, maskMove165), (EN.Certificate.SharedKeys.v26279,
       maskMove698)]⟩,
     ⟨(blockIndex 36), (blockIndex 69), mark36, mark69, template139, [
       (EN.Certificate.SharedKeys.v18610, maskMove165), (EN.Certificate.SharedKeys.v26277,
       maskMove698)]⟩,
     ⟨(blockIndex 36), (blockIndex 70), mark36, mark70, template140, [
       (EN.Certificate.SharedKeys.v18565, maskMove174), (EN.Certificate.SharedKeys.v26783,
       maskMove703)]⟩,
     ⟨(blockIndex 36), (blockIndex 71), mark36, mark71, template140, [
       (EN.Certificate.SharedKeys.v18600, maskMove174), (EN.Certificate.SharedKeys.v26793,
       maskMove703)]⟩,
     ⟨(blockIndex 36), (blockIndex 72), mark36, mark72, template140, [
       (EN.Certificate.SharedKeys.v18604, maskMove174), (EN.Certificate.SharedKeys.v26802,
       maskMove703)]⟩,
     ⟨(blockIndex 36), (blockIndex 73), mark36, mark73, template140, [
       (EN.Certificate.SharedKeys.v18607, maskMove174), (EN.Certificate.SharedKeys.v26810,
       maskMove703)]⟩,
     ⟨(blockIndex 36), (blockIndex 74), mark36, mark74, template140, [
       (EN.Certificate.SharedKeys.v18574, maskMove174), (EN.Certificate.SharedKeys.v26823,
       maskMove703)]⟩,
     ⟨(blockIndex 36), (blockIndex 75), mark36, mark75, template140, [
       (EN.Certificate.SharedKeys.v18582, maskMove174), (EN.Certificate.SharedKeys.v26828,
       maskMove703)]⟩,
     ⟨(blockIndex 36), (blockIndex 76), mark36, mark76, template140, [
       (EN.Certificate.SharedKeys.v18589, maskMove174), (EN.Certificate.SharedKeys.v26817,
       maskMove703)]⟩,
     ⟨(blockIndex 36), (blockIndex 77), mark36, mark77, template140, [
       (EN.Certificate.SharedKeys.v18609, maskMove174), (EN.Certificate.SharedKeys.v26838,
       maskMove703)]⟩,
     ⟨(blockIndex 36), (blockIndex 78), mark36, mark78, template140, [
       (EN.Certificate.SharedKeys.v18610, maskMove174), (EN.Certificate.SharedKeys.v26835,
       maskMove703)]⟩,
     ⟨(blockIndex 36), (blockIndex 79), mark36, mark79, template141, [
       (EN.Certificate.SharedKeys.v19359, maskMove176), (EN.Certificate.SharedKeys.v26916,
       maskMove705)]⟩,
     ⟨(blockIndex 36), (blockIndex 80), mark36, mark80, template141, [
       (EN.Certificate.SharedKeys.v19366, maskMove176), (EN.Certificate.SharedKeys.v26937,
       maskMove705)]⟩,
     ⟨(blockIndex 36), (blockIndex 81), mark36, mark81, template141, [
       (EN.Certificate.SharedKeys.v19373, maskMove176), (EN.Certificate.SharedKeys.v26946,
       maskMove705)]⟩,
     ⟨(blockIndex 36), (blockIndex 82), mark36, mark82, template141, [
       (EN.Certificate.SharedKeys.v19377, maskMove176), (EN.Certificate.SharedKeys.v26954,
       maskMove705)]⟩,
     ⟨(blockIndex 36), (blockIndex 83), mark36, mark83, template141, [
       (EN.Certificate.SharedKeys.v19374, maskMove177), (EN.Certificate.SharedKeys.v26927,
       maskMove705)]⟩,
     ⟨(blockIndex 36), (blockIndex 84), mark36, mark84, template141, [
       (EN.Certificate.SharedKeys.v19366, maskMove178), (EN.Certificate.SharedKeys.v26967,
       maskMove705)]⟩,
     ⟨(blockIndex 36), (blockIndex 85), mark36, mark85, template141, [
       (EN.Certificate.SharedKeys.v19373, maskMove178), (EN.Certificate.SharedKeys.v26972,
       maskMove705)]⟩] (by checked_rfl)

end Representatives3904

namespace Representatives3936


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 86), mark36, mark86, template141, [
      (EN.Certificate.SharedKeys.v19374, maskMove179), (EN.Certificate.SharedKeys.v26961,
      maskMove705)]⟩,
     ⟨(blockIndex 36), (blockIndex 87), mark36, mark87, template141, [
       (EN.Certificate.SharedKeys.v19378, maskMove176), (EN.Certificate.SharedKeys.v26982,
       maskMove705)]⟩,
     ⟨(blockIndex 36), (blockIndex 88), mark36, mark88, template141, [
       (EN.Certificate.SharedKeys.v19379, maskMove176), (EN.Certificate.SharedKeys.v26979,
       maskMove705)]⟩,
     ⟨(blockIndex 36), (blockIndex 132), mark36, mark132, template142, [
       (EN.Certificate.SharedKeys.v22503, maskMove223), (EN.Certificate.SharedKeys.v30331,
       maskMove744)]⟩,
     ⟨(blockIndex 36), (blockIndex 133), mark36, mark133, template142, [
       (EN.Certificate.SharedKeys.v22511, maskMove223), (EN.Certificate.SharedKeys.v30341,
       maskMove744)]⟩,
     ⟨(blockIndex 36), (blockIndex 135), mark36, mark135, template142, [
       (EN.Certificate.SharedKeys.v22516, maskMove223), (EN.Certificate.SharedKeys.v30347,
       maskMove744)]⟩,
     ⟨(blockIndex 36), (blockIndex 136), mark36, mark136, template142, [
       (EN.Certificate.SharedKeys.v22511, maskMove225), (EN.Certificate.SharedKeys.v30354,
       maskMove744)]⟩,
     ⟨(blockIndex 36), (blockIndex 138), mark36, mark138, template142, [
       (EN.Certificate.SharedKeys.v22518, maskMove223), (EN.Certificate.SharedKeys.v30365,
       maskMove744)]⟩,
     ⟨(blockIndex 36), (blockIndex 139), mark36, mark139, template142, [
       (EN.Certificate.SharedKeys.v22519, maskMove223), (EN.Certificate.SharedKeys.v30362,
       maskMove744)]⟩,
     ⟨(blockIndex 36), (blockIndex 141), mark36, mark141, template143, [
       (EN.Certificate.SharedKeys.v22618, maskMove228), (EN.Certificate.SharedKeys.v30374,
       maskMove748)]⟩,
     ⟨(blockIndex 36), (blockIndex 142), mark36, mark142, template143, [
       (EN.Certificate.SharedKeys.v22627, maskMove228), (EN.Certificate.SharedKeys.v30381,
       maskMove748)]⟩,
     ⟨(blockIndex 36), (blockIndex 144), mark36, mark144, template143, [
       (EN.Certificate.SharedKeys.v22639, maskMove228), (EN.Certificate.SharedKeys.v30385,
       maskMove748)]⟩,
     ⟨(blockIndex 36), (blockIndex 145), mark36, mark145, template143, [
       (EN.Certificate.SharedKeys.v22634, maskMove228), (EN.Certificate.SharedKeys.v30374,
       maskMove750)]⟩,
     ⟨(blockIndex 36), (blockIndex 146), mark36, mark146, template143, [
       (EN.Certificate.SharedKeys.v22644, maskMove228), (EN.Certificate.SharedKeys.v30392,
       maskMove748)]⟩,
     ⟨(blockIndex 36), (blockIndex 148), mark36, mark148, template143, [
       (EN.Certificate.SharedKeys.v22650, maskMove228), (EN.Certificate.SharedKeys.v30396,
       maskMove748)]⟩,
     ⟨(blockIndex 36), (blockIndex 149), mark36, mark149, template143, [
       (EN.Certificate.SharedKeys.v22651, maskMove228), (EN.Certificate.SharedKeys.v30392,
       maskMove750)]⟩,
     ⟨(blockIndex 36), (blockIndex 151), mark36, mark151, template144, [
       (EN.Certificate.SharedKeys.v22618, maskMove243), (EN.Certificate.SharedKeys.v30784,
       maskMove758)]⟩,
     ⟨(blockIndex 36), (blockIndex 152), mark36, mark152, template144, [
       (EN.Certificate.SharedKeys.v22644, maskMove243), (EN.Certificate.SharedKeys.v30795,
       maskMove758)]⟩,
     ⟨(blockIndex 36), (blockIndex 154), mark36, mark154, template144, [
       (EN.Certificate.SharedKeys.v22648, maskMove243), (EN.Certificate.SharedKeys.v30802,
       maskMove758)]⟩,
     ⟨(blockIndex 36), (blockIndex 155), mark36, mark155, template144, [
       (EN.Certificate.SharedKeys.v22627, maskMove243), (EN.Certificate.SharedKeys.v30815,
       maskMove758)]⟩,
     ⟨(blockIndex 36), (blockIndex 157), mark36, mark157, template144, [
       (EN.Certificate.SharedKeys.v22634, maskMove243), (EN.Certificate.SharedKeys.v30808,
       maskMove758)]⟩,
     ⟨(blockIndex 36), (blockIndex 158), mark36, mark158, template144, [
       (EN.Certificate.SharedKeys.v22650, maskMove243), (EN.Certificate.SharedKeys.v30826,
       maskMove758)]⟩,
     ⟨(blockIndex 36), (blockIndex 159), mark36, mark159, template144, [
       (EN.Certificate.SharedKeys.v22651, maskMove243), (EN.Certificate.SharedKeys.v30823,
       maskMove758)]⟩,
     ⟨(blockIndex 36), (blockIndex 161), mark36, mark161, template145, [
       (EN.Certificate.SharedKeys.v23185, maskMove247), (EN.Certificate.SharedKeys.v30836,
       maskMove762)]⟩,
     ⟨(blockIndex 36), (blockIndex 162), mark36, mark162, template145, [
       (EN.Certificate.SharedKeys.v23192, maskMove247), (EN.Certificate.SharedKeys.v30844,
       maskMove762)]⟩,
     ⟨(blockIndex 36), (blockIndex 164), mark36, mark164, template145, [
       (EN.Certificate.SharedKeys.v23196, maskMove247), (EN.Certificate.SharedKeys.v30849,
       maskMove762)]⟩,
     ⟨(blockIndex 36), (blockIndex 165), mark36, mark165, template145, [
       (EN.Certificate.SharedKeys.v23193, maskMove250), (EN.Certificate.SharedKeys.v30836,
       maskMove764)]⟩,
     ⟨(blockIndex 36), (blockIndex 166), mark36, mark166, template145, [
       (EN.Certificate.SharedKeys.v23192, maskMove251), (EN.Certificate.SharedKeys.v30860,
       maskMove762)]⟩,
     ⟨(blockIndex 36), (blockIndex 168), mark36, mark168, template145, [
       (EN.Certificate.SharedKeys.v23193, maskMove253), (EN.Certificate.SharedKeys.v30853,
       maskMove762)]⟩,
     ⟨(blockIndex 36), (blockIndex 169), mark36, mark169, template145, [
       (EN.Certificate.SharedKeys.v23197, maskMove247), (EN.Certificate.SharedKeys.v30864,
       maskMove762)]⟩,
     ⟨(blockIndex 36), (blockIndex 170), mark36, mark170, template145, [
       (EN.Certificate.SharedKeys.v23198, maskMove247), (EN.Certificate.SharedKeys.v30860,
       maskMove764)]⟩,
     ⟨(blockIndex 36), (blockIndex 172), mark36, mark172, template146, [
       (EN.Certificate.SharedKeys.v05902, maskMove17)]⟩] (by checked_rfl)

end Representatives3936

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives3968


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 173), mark36, mark173, template147, [
      (EN.Certificate.SharedKeys.v21964, maskMove289), (EN.Certificate.SharedKeys.v31638,
      maskMove823)]⟩,
     ⟨(blockIndex 36), (blockIndex 174), mark36, mark174, template146, [
       (EN.Certificate.SharedKeys.v05942, maskMove17)]⟩,
     ⟨(blockIndex 36), (blockIndex 175), mark36, mark175, template147, [
       (EN.Certificate.SharedKeys.v21987, maskMove289), (EN.Certificate.SharedKeys.v31645,
       maskMove823)]⟩,
     ⟨(blockIndex 36), (blockIndex 178), mark36, mark178, template146, [
       (EN.Certificate.SharedKeys.v05959, maskMove17)]⟩,
     ⟨(blockIndex 36), (blockIndex 179), mark36, mark179, template147, [
       (EN.Certificate.SharedKeys.v21981, maskMove289), (EN.Certificate.SharedKeys.v31648,
       maskMove823)]⟩,
     ⟨(blockIndex 36), (blockIndex 180), mark36, mark180, template146, [
       (EN.Certificate.SharedKeys.v05943, maskMove19)]⟩,
     ⟨(blockIndex 36), (blockIndex 181), mark36, mark181, template147, [
       (EN.Certificate.SharedKeys.v21972, maskMove289), (EN.Certificate.SharedKeys.v31645,
       maskMove825)]⟩,
     ⟨(blockIndex 36), (blockIndex 184), mark36, mark184, template146, [
       (EN.Certificate.SharedKeys.v05965, maskMove17)]⟩,
     ⟨(blockIndex 36), (blockIndex 185), mark36, mark185, template147, [
       (EN.Certificate.SharedKeys.v21988, maskMove289), (EN.Certificate.SharedKeys.v31649,
       maskMove823)]⟩,
     ⟨(blockIndex 36), (blockIndex 186), mark36, mark186, template147, [
       (EN.Certificate.SharedKeys.v21984, maskMove289), (EN.Certificate.SharedKeys.v31634,
       maskMove825)]⟩,
     ⟨(blockIndex 36), (blockIndex 187), mark36, mark187, template148, [
       (EN.Certificate.SharedKeys.v24299, maskMove293), (EN.Certificate.SharedKeys.v31679,
       maskMove828)]⟩,
     ⟨(blockIndex 36), (blockIndex 188), mark36, mark188, template148, [
       (EN.Certificate.SharedKeys.v24321, maskMove293), (EN.Certificate.SharedKeys.v31686,
       maskMove828)]⟩,
     ⟨(blockIndex 36), (blockIndex 190), mark36, mark190, template148, [
       (EN.Certificate.SharedKeys.v24317, maskMove293), (EN.Certificate.SharedKeys.v31690,
       maskMove828)]⟩,
     ⟨(blockIndex 36), (blockIndex 191), mark36, mark191, template148, [
       (EN.Certificate.SharedKeys.v24317, maskMove294), (EN.Certificate.SharedKeys.v31658,
       maskMove828)]⟩,
     ⟨(blockIndex 36), (blockIndex 192), mark36, mark192, template148, [
       (EN.Certificate.SharedKeys.v24307, maskMove293), (EN.Certificate.SharedKeys.v31694,
       maskMove828)]⟩,
     ⟨(blockIndex 36), (blockIndex 194), mark36, mark194, template148, [
       (EN.Certificate.SharedKeys.v24324, maskMove293), (EN.Certificate.SharedKeys.v31697,
       maskMove828)]⟩,
     ⟨(blockIndex 36), (blockIndex 195), mark36, mark195, template148, [
       (EN.Certificate.SharedKeys.v24323, maskMove293), (EN.Certificate.SharedKeys.v31673,
       maskMove828)]⟩,
     ⟨(blockIndex 36), (blockIndex 196), mark36, mark196, template149, [
       (EN.Certificate.SharedKeys.v22403, maskMove303), (EN.Certificate.SharedKeys.v31679,
       maskMove838)]⟩,
     ⟨(blockIndex 36), (blockIndex 197), mark36, mark197, template149, [
       (EN.Certificate.SharedKeys.v22433, maskMove303), (EN.Certificate.SharedKeys.v31694,
       maskMove838)]⟩,
     ⟨(blockIndex 36), (blockIndex 199), mark36, mark199, template149, [
       (EN.Certificate.SharedKeys.v22427, maskMove303), (EN.Certificate.SharedKeys.v31696,
       maskMove838)]⟩,
     ⟨(blockIndex 36), (blockIndex 200), mark36, mark200, template149, [
       (EN.Certificate.SharedKeys.v22412, maskMove303), (EN.Certificate.SharedKeys.v31686,
       maskMove838)]⟩,
     ⟨(blockIndex 36), (blockIndex 202), mark36, mark202, template149, [
       (EN.Certificate.SharedKeys.v22418, maskMove303), (EN.Certificate.SharedKeys.v31658,
       maskMove838)]⟩,
     ⟨(blockIndex 36), (blockIndex 203), mark36, mark203, template149, [
       (EN.Certificate.SharedKeys.v22434, maskMove303), (EN.Certificate.SharedKeys.v31697,
       maskMove838)]⟩,
     ⟨(blockIndex 36), (blockIndex 204), mark36, mark204, template149, [
       (EN.Certificate.SharedKeys.v22430, maskMove303), (EN.Certificate.SharedKeys.v31666,
       maskMove838)]⟩,
     ⟨(blockIndex 36), (blockIndex 205), mark36, mark205, template150, [
       (EN.Certificate.SharedKeys.v24372, maskMove308), (EN.Certificate.SharedKeys.v31719,
       maskMove842)]⟩,
     ⟨(blockIndex 36), (blockIndex 206), mark36, mark206, template150, [
       (EN.Certificate.SharedKeys.v24405, maskMove308), (EN.Certificate.SharedKeys.v31726,
       maskMove842)]⟩,
     ⟨(blockIndex 36), (blockIndex 208), mark36, mark208, template150, [
       (EN.Certificate.SharedKeys.v24408, maskMove308), (EN.Certificate.SharedKeys.v31729,
       maskMove842)]⟩,
     ⟨(blockIndex 36), (blockIndex 209), mark36, mark209, template150, [
       (EN.Certificate.SharedKeys.v24400, maskMove308), (EN.Certificate.SharedKeys.v31707,
       maskMove842)]⟩,
     ⟨(blockIndex 36), (blockIndex 210), mark36, mark210, template150, [
       (EN.Certificate.SharedKeys.v24389, maskMove308), (EN.Certificate.SharedKeys.v31726,
       maskMove844)]⟩,
     ⟨(blockIndex 36), (blockIndex 212), mark36, mark212, template150, [
       (EN.Certificate.SharedKeys.v24380, maskMove308), (EN.Certificate.SharedKeys.v31707,
       maskMove844)]⟩,
     ⟨(blockIndex 36), (blockIndex 213), mark36, mark213, template150, [
       (EN.Certificate.SharedKeys.v24411, maskMove308), (EN.Certificate.SharedKeys.v31730,
       maskMove842)]⟩,
     ⟨(blockIndex 36), (blockIndex 214), mark36, mark214, template150, [
       (EN.Certificate.SharedKeys.v24410, maskMove308), (EN.Certificate.SharedKeys.v31715,
       maskMove844)]⟩] (by checked_rfl)

end Representatives3968

namespace Representatives4000


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 215), mark36, mark215, template151, [
      (EN.Certificate.SharedKeys.v26035, maskMove337), (EN.Certificate.SharedKeys.v31752,
      maskMove861)]⟩,
     ⟨(blockIndex 36), (blockIndex 216), mark36, mark216, template151, [
       (EN.Certificate.SharedKeys.v26050, maskMove338), (EN.Certificate.SharedKeys.v31759,
       maskMove861)]⟩,
     ⟨(blockIndex 36), (blockIndex 217), mark36, mark217, template151, [
       (EN.Certificate.SharedKeys.v26058, maskMove337), (EN.Certificate.SharedKeys.v31764,
       maskMove861)]⟩,
     ⟨(blockIndex 36), (blockIndex 218), mark36, mark218, template151, [
       (EN.Certificate.SharedKeys.v26055, maskMove337), (EN.Certificate.SharedKeys.v31767,
       maskMove861)]⟩,
     ⟨(blockIndex 36), (blockIndex 219), mark36, mark219, template151, [
       (EN.Certificate.SharedKeys.v26033, maskMove338), (EN.Certificate.SharedKeys.v31759,
       maskMove862)]⟩,
     ⟨(blockIndex 36), (blockIndex 220), mark36, mark220, template151, [
       (EN.Certificate.SharedKeys.v26041, maskMove338), (EN.Certificate.SharedKeys.v31764,
       maskMove862)]⟩,
     ⟨(blockIndex 36), (blockIndex 221), mark36, mark221, template151, [
       (EN.Certificate.SharedKeys.v26057, maskMove338), (EN.Certificate.SharedKeys.v31768,
       maskMove861)]⟩,
     ⟨(blockIndex 36), (blockIndex 222), mark36, mark222, template151, [
       (EN.Certificate.SharedKeys.v26053, maskMove338), (EN.Certificate.SharedKeys.v31737,
       maskMove861)]⟩,
     ⟨(blockIndex 36), (blockIndex 223), mark36, mark223, template151, [
       (EN.Certificate.SharedKeys.v26059, maskMove338), (EN.Certificate.SharedKeys.v31747,
       maskMove862)]⟩,
     ⟨(blockIndex 36), (blockIndex 224), mark36, mark224, template152, [
       (EN.Certificate.SharedKeys.v26783, maskMove340), (EN.Certificate.SharedKeys.v31818,
       maskMove864)]⟩,
     ⟨(blockIndex 36), (blockIndex 225), mark36, mark225, template152, [
       (EN.Certificate.SharedKeys.v26823, maskMove340), (EN.Certificate.SharedKeys.v31825,
       maskMove864)]⟩,
     ⟨(blockIndex 36), (blockIndex 226), mark36, mark226, template152, [
       (EN.Certificate.SharedKeys.v26828, maskMove340), (EN.Certificate.SharedKeys.v31831,
       maskMove864)]⟩,
     ⟨(blockIndex 36), (blockIndex 227), mark36, mark227, template152, [
       (EN.Certificate.SharedKeys.v26832, maskMove340), (EN.Certificate.SharedKeys.v31836,
       maskMove864)]⟩,
     ⟨(blockIndex 36), (blockIndex 228), mark36, mark228, template152, [
       (EN.Certificate.SharedKeys.v26817, maskMove340), (EN.Certificate.SharedKeys.v31780,
       maskMove864)]⟩,
     ⟨(blockIndex 36), (blockIndex 229), mark36, mark229, template152, [
       (EN.Certificate.SharedKeys.v26793, maskMove340), (EN.Certificate.SharedKeys.v31840,
       maskMove864)]⟩,
     ⟨(blockIndex 36), (blockIndex 230), mark36, mark230, template152, [
       (EN.Certificate.SharedKeys.v26802, maskMove340), (EN.Certificate.SharedKeys.v31843,
       maskMove864)]⟩,
     ⟨(blockIndex 36), (blockIndex 231), mark36, mark231, template152, [
       (EN.Certificate.SharedKeys.v26838, maskMove340), (EN.Certificate.SharedKeys.v31846,
       maskMove864)]⟩,
     ⟨(blockIndex 36), (blockIndex 232), mark36, mark232, template152, [
       (EN.Certificate.SharedKeys.v26835, maskMove340), (EN.Certificate.SharedKeys.v31791,
       maskMove864)]⟩,
     ⟨(blockIndex 36), (blockIndex 233), mark36, mark233, template152, [
       (EN.Certificate.SharedKeys.v26837, maskMove340), (EN.Certificate.SharedKeys.v31810,
       maskMove864)]⟩,
     ⟨(blockIndex 36), (blockIndex 234), mark36, mark234, template153, [
       (EN.Certificate.SharedKeys.v26225, maskMove344), (EN.Certificate.SharedKeys.v31818,
       maskMove870)]⟩,
     ⟨(blockIndex 36), (blockIndex 235), mark36, mark235, template153, [
       (EN.Certificate.SharedKeys.v26265, maskMove344), (EN.Certificate.SharedKeys.v31840,
       maskMove870)]⟩,
     ⟨(blockIndex 36), (blockIndex 236), mark36, mark236, template153, [
       (EN.Certificate.SharedKeys.v26274, maskMove344), (EN.Certificate.SharedKeys.v31843,
       maskMove870)]⟩,
     ⟨(blockIndex 36), (blockIndex 237), mark36, mark237, template153, [
       (EN.Certificate.SharedKeys.v26270, maskMove344), (EN.Certificate.SharedKeys.v31845,
       maskMove870)]⟩,
     ⟨(blockIndex 36), (blockIndex 238), mark36, mark238, template153, [
       (EN.Certificate.SharedKeys.v26235, maskMove344), (EN.Certificate.SharedKeys.v31825,
       maskMove870)]⟩,
     ⟨(blockIndex 36), (blockIndex 239), mark36, mark239, template153, [
       (EN.Certificate.SharedKeys.v26252, maskMove344), (EN.Certificate.SharedKeys.v31831,
       maskMove870)]⟩,
     ⟨(blockIndex 36), (blockIndex 240), mark36, mark240, template153, [
       (EN.Certificate.SharedKeys.v26244, maskMove344), (EN.Certificate.SharedKeys.v31780,
       maskMove870)]⟩,
     ⟨(blockIndex 36), (blockIndex 241), mark36, mark241, template153, [
       (EN.Certificate.SharedKeys.v26279, maskMove344), (EN.Certificate.SharedKeys.v31846,
       maskMove870)]⟩,
     ⟨(blockIndex 36), (blockIndex 242), mark36, mark242, template153, [
       (EN.Certificate.SharedKeys.v26277, maskMove344), (EN.Certificate.SharedKeys.v31791,
       maskMove870)]⟩,
     ⟨(blockIndex 36), (blockIndex 243), mark36, mark243, template153, [
       (EN.Certificate.SharedKeys.v26280, maskMove344), (EN.Certificate.SharedKeys.v31801,
       maskMove870)]⟩,
     ⟨(blockIndex 36), (blockIndex 244), mark36, mark244, template154, [
       (EN.Certificate.SharedKeys.v26916, maskMove346), (EN.Certificate.SharedKeys.v31881,
       maskMove872)]⟩,
     ⟨(blockIndex 36), (blockIndex 245), mark36, mark245, template154, [
       (EN.Certificate.SharedKeys.v26967, maskMove346), (EN.Certificate.SharedKeys.v31888,
       maskMove872)]⟩,
     ⟨(blockIndex 36), (blockIndex 246), mark36, mark246, template154, [
       (EN.Certificate.SharedKeys.v26972, maskMove346), (EN.Certificate.SharedKeys.v31893,
       maskMove872)]⟩] (by checked_rfl)

end Representatives4000

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives4032


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 247), mark36, mark247, template154, [
      (EN.Certificate.SharedKeys.v26976, maskMove346), (EN.Certificate.SharedKeys.v31896,
      maskMove872)]⟩,
     ⟨(blockIndex 36), (blockIndex 248), mark36, mark248, template154, [
       (EN.Certificate.SharedKeys.v26961, maskMove346), (EN.Certificate.SharedKeys.v31859,
       maskMove872)]⟩,
     ⟨(blockIndex 36), (blockIndex 249), mark36, mark249, template154, [
       (EN.Certificate.SharedKeys.v26937, maskMove346), (EN.Certificate.SharedKeys.v31888,
       maskMove873)]⟩,
     ⟨(blockIndex 36), (blockIndex 250), mark36, mark250, template154, [
       (EN.Certificate.SharedKeys.v26946, maskMove346), (EN.Certificate.SharedKeys.v31893,
       maskMove873)]⟩,
     ⟨(blockIndex 36), (blockIndex 251), mark36, mark251, template154, [
       (EN.Certificate.SharedKeys.v26927, maskMove346), (EN.Certificate.SharedKeys.v31859,
       maskMove873)]⟩,
     ⟨(blockIndex 36), (blockIndex 252), mark36, mark252, template154, [
       (EN.Certificate.SharedKeys.v26982, maskMove346), (EN.Certificate.SharedKeys.v31897,
       maskMove872)]⟩,
     ⟨(blockIndex 36), (blockIndex 253), mark36, mark253, template154, [
       (EN.Certificate.SharedKeys.v26979, maskMove346), (EN.Certificate.SharedKeys.v31866,
       maskMove872)]⟩,
     ⟨(blockIndex 36), (blockIndex 254), mark36, mark254, template154, [
       (EN.Certificate.SharedKeys.v26981, maskMove346), (EN.Certificate.SharedKeys.v31876,
       maskMove873)]⟩,
     ⟨(blockIndex 36), (blockIndex 295), mark36, mark295, template155, [
       (EN.Certificate.SharedKeys.v30331, maskMove459), (EN.Certificate.SharedKeys.v31917,
       maskMove977)]⟩,
     ⟨(blockIndex 36), (blockIndex 296), mark36, mark296, template155, [
       (EN.Certificate.SharedKeys.v30354, maskMove459), (EN.Certificate.SharedKeys.v31924,
       maskMove977)]⟩,
     ⟨(blockIndex 36), (blockIndex 298), mark36, mark298, template155, [
       (EN.Certificate.SharedKeys.v30358, maskMove459), (EN.Certificate.SharedKeys.v31927,
       maskMove977)]⟩,
     ⟨(blockIndex 36), (blockIndex 299), mark36, mark299, template155, [
       (EN.Certificate.SharedKeys.v30341, maskMove459), (EN.Certificate.SharedKeys.v31924,
       maskMove979)]⟩,
     ⟨(blockIndex 36), (blockIndex 301), mark36, mark301, template155, [
       (EN.Certificate.SharedKeys.v30365, maskMove459), (EN.Certificate.SharedKeys.v31928,
       maskMove977)]⟩,
     ⟨(blockIndex 36), (blockIndex 302), mark36, mark302, template155, [
       (EN.Certificate.SharedKeys.v30362, maskMove459), (EN.Certificate.SharedKeys.v31905,
       maskMove977)]⟩,
     ⟨(blockIndex 36), (blockIndex 304), mark36, mark304, template155, [
       (EN.Certificate.SharedKeys.v30364, maskMove459), (EN.Certificate.SharedKeys.v31913,
       maskMove979)]⟩,
     ⟨(blockIndex 36), (blockIndex 305), mark36, mark305, template156, [
       (EN.Certificate.SharedKeys.v30784, maskMove463), (EN.Certificate.SharedKeys.v31971,
       maskMove983)]⟩,
     ⟨(blockIndex 36), (blockIndex 306), mark36, mark306, template156, [
       (EN.Certificate.SharedKeys.v30815, maskMove463), (EN.Certificate.SharedKeys.v31978,
       maskMove983)]⟩,
     ⟨(blockIndex 36), (blockIndex 308), mark36, mark308, template156, [
       (EN.Certificate.SharedKeys.v30819, maskMove463), (EN.Certificate.SharedKeys.v31982,
       maskMove983)]⟩,
     ⟨(blockIndex 36), (blockIndex 309), mark36, mark309, template156, [
       (EN.Certificate.SharedKeys.v30808, maskMove463), (EN.Certificate.SharedKeys.v31938,
       maskMove983)]⟩,
     ⟨(blockIndex 36), (blockIndex 310), mark36, mark310, template156, [
       (EN.Certificate.SharedKeys.v30795, maskMove463), (EN.Certificate.SharedKeys.v31986,
       maskMove983)]⟩,
     ⟨(blockIndex 36), (blockIndex 312), mark36, mark312, template156, [
       (EN.Certificate.SharedKeys.v30826, maskMove463), (EN.Certificate.SharedKeys.v31989,
       maskMove983)]⟩,
     ⟨(blockIndex 36), (blockIndex 313), mark36, mark313, template156, [
       (EN.Certificate.SharedKeys.v30823, maskMove463), (EN.Certificate.SharedKeys.v31950,
       maskMove983)]⟩,
     ⟨(blockIndex 36), (blockIndex 315), mark36, mark315, template156, [
       (EN.Certificate.SharedKeys.v30825, maskMove463), (EN.Certificate.SharedKeys.v31965,
       maskMove983)]⟩,
     ⟨(blockIndex 36), (blockIndex 316), mark36, mark316, template157, [
       (EN.Certificate.SharedKeys.v30374, maskMove472), (EN.Certificate.SharedKeys.v31971,
       maskMove999)]⟩,
     ⟨(blockIndex 36), (blockIndex 317), mark36, mark317, template157, [
       (EN.Certificate.SharedKeys.v30392, maskMove472), (EN.Certificate.SharedKeys.v31986,
       maskMove999)]⟩,
     ⟨(blockIndex 36), (blockIndex 319), mark36, mark319, template157, [
       (EN.Certificate.SharedKeys.v30395, maskMove472), (EN.Certificate.SharedKeys.v31988,
       maskMove999)]⟩,
     ⟨(blockIndex 36), (blockIndex 320), mark36, mark320, template157, [
       (EN.Certificate.SharedKeys.v30381, maskMove472), (EN.Certificate.SharedKeys.v31978,
       maskMove999)]⟩,
     ⟨(blockIndex 36), (blockIndex 322), mark36, mark322, template157, [
       (EN.Certificate.SharedKeys.v30374, maskMove474), (EN.Certificate.SharedKeys.v31938,
       maskMove999)]⟩,
     ⟨(blockIndex 36), (blockIndex 323), mark36, mark323, template157, [
       (EN.Certificate.SharedKeys.v30396, maskMove472), (EN.Certificate.SharedKeys.v31989,
       maskMove999)]⟩,
     ⟨(blockIndex 36), (blockIndex 324), mark36, mark324, template157, [
       (EN.Certificate.SharedKeys.v30392, maskMove474), (EN.Certificate.SharedKeys.v31950,
       maskMove999)]⟩,
     ⟨(blockIndex 36), (blockIndex 326), mark36, mark326, template157, [
       (EN.Certificate.SharedKeys.v30395, maskMove474), (EN.Certificate.SharedKeys.v31958,
       maskMove999)]⟩,
     ⟨(blockIndex 36), (blockIndex 327), mark36, mark327, template158, [
       (EN.Certificate.SharedKeys.v30836, maskMove477), (EN.Certificate.SharedKeys.v32020,
       maskMove1005)]⟩] (by checked_rfl)

end Representatives4032

namespace Representatives4064


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 328), mark36, mark328, template158, [
      (EN.Certificate.SharedKeys.v30860, maskMove477), (EN.Certificate.SharedKeys.v32027,
      maskMove1005)]⟩,
     ⟨(blockIndex 36), (blockIndex 330), mark36, mark330, template158, [
       (EN.Certificate.SharedKeys.v30863, maskMove477), (EN.Certificate.SharedKeys.v32030,
       maskMove1005)]⟩,
     ⟨(blockIndex 36), (blockIndex 331), mark36, mark331, template158, [
       (EN.Certificate.SharedKeys.v30853, maskMove477), (EN.Certificate.SharedKeys.v32000,
       maskMove1005)]⟩,
     ⟨(blockIndex 36), (blockIndex 332), mark36, mark332, template158, [
       (EN.Certificate.SharedKeys.v30844, maskMove477), (EN.Certificate.SharedKeys.v32027,
       maskMove1007)]⟩,
     ⟨(blockIndex 36), (blockIndex 334), mark36, mark334, template158, [
       (EN.Certificate.SharedKeys.v30836, maskMove479), (EN.Certificate.SharedKeys.v32000,
       maskMove1007)]⟩,
     ⟨(blockIndex 36), (blockIndex 335), mark36, mark335, template158, [
       (EN.Certificate.SharedKeys.v30864, maskMove477), (EN.Certificate.SharedKeys.v32031,
       maskMove1005)]⟩,
     ⟨(blockIndex 36), (blockIndex 336), mark36, mark336, template158, [
       (EN.Certificate.SharedKeys.v30860, maskMove479), (EN.Certificate.SharedKeys.v32008,
       maskMove1005)]⟩,
     ⟨(blockIndex 36), (blockIndex 338), mark36, mark338, template158, [
       (EN.Certificate.SharedKeys.v30863, maskMove479), (EN.Certificate.SharedKeys.v32016,
       maskMove1007)]⟩,
     ⟨(blockIndex 37), (blockIndex 37), mark37, mark37, template177, [
       (EN.Certificate.SharedKeys.v17418, maskMove155), (EN.Certificate.SharedKeys.v24431,
       maskMove692)]⟩,
     ⟨(blockIndex 37), (blockIndex 38), mark37, mark38, template177, [
       (EN.Certificate.SharedKeys.v17419, maskMove155), (EN.Certificate.SharedKeys.v24432,
       maskMove690)]⟩,
     ⟨(blockIndex 37), (blockIndex 40), mark37, mark40, template177, [
       (EN.Certificate.SharedKeys.v17421, maskMove155), (EN.Certificate.SharedKeys.v24433,
       maskMove692)]⟩,
     ⟨(blockIndex 37), (blockIndex 41), mark37, mark41, template177, [
       (EN.Certificate.SharedKeys.v17420, maskMove156), (EN.Certificate.SharedKeys.v24432,
       maskMove693)]⟩,
     ⟨(blockIndex 37), (blockIndex 42), mark37, mark42, template177, [
       (EN.Certificate.SharedKeys.v17422, maskMove155), (EN.Certificate.SharedKeys.v24434,
       maskMove690)]⟩,
     ⟨(blockIndex 37), (blockIndex 44), mark37, mark44, template177, [
       (EN.Certificate.SharedKeys.v17423, maskMove156), (EN.Certificate.SharedKeys.v24434,
       maskMove693)]⟩,
     ⟨(blockIndex 37), (blockIndex 45), mark37, mark45, template177, [
       (EN.Certificate.SharedKeys.v17424, maskMove155), (EN.Certificate.SharedKeys.v24435,
       maskMove690)]⟩,
     ⟨(blockIndex 37), (blockIndex 61), mark37, mark61, template178, [
       (EN.Certificate.SharedKeys.v18791, maskMove166), (EN.Certificate.SharedKeys.v26382,
       maskMove699)]⟩,
     ⟨(blockIndex 37), (blockIndex 62), mark37, mark62, template178, [
       (EN.Certificate.SharedKeys.v18792, maskMove166), (EN.Certificate.SharedKeys.v26383,
       maskMove699)]⟩,
     ⟨(blockIndex 37), (blockIndex 63), mark37, mark63, template178, [
       (EN.Certificate.SharedKeys.v18793, maskMove166), (EN.Certificate.SharedKeys.v26386,
       maskMove699)]⟩,
     ⟨(blockIndex 37), (blockIndex 64), mark37, mark64, template178, [
       (EN.Certificate.SharedKeys.v18796, maskMove166), (EN.Certificate.SharedKeys.v26387,
       maskMove699)]⟩,
     ⟨(blockIndex 37), (blockIndex 65), mark37, mark65, template178, [
       (EN.Certificate.SharedKeys.v18794, maskMove166), (EN.Certificate.SharedKeys.v26384,
       maskMove699)]⟩,
     ⟨(blockIndex 37), (blockIndex 66), mark37, mark66, template178, [
       (EN.Certificate.SharedKeys.v18797, maskMove166), (EN.Certificate.SharedKeys.v26388,
       maskMove699)]⟩,
     ⟨(blockIndex 37), (blockIndex 67), mark37, mark67, template178, [
       (EN.Certificate.SharedKeys.v18798, maskMove166), (EN.Certificate.SharedKeys.v26390,
       maskMove699)]⟩,
     ⟨(blockIndex 37), (blockIndex 68), mark37, mark68, template178, [
       (EN.Certificate.SharedKeys.v18800, maskMove166), (EN.Certificate.SharedKeys.v26392,
       maskMove699)]⟩,
     ⟨(blockIndex 37), (blockIndex 69), mark37, mark69, template178, [
       (EN.Certificate.SharedKeys.v18801, maskMove166), (EN.Certificate.SharedKeys.v26391,
       maskMove699)]⟩,
     ⟨(blockIndex 37), (blockIndex 70), mark37, mark70, template179, [
       (EN.Certificate.SharedKeys.v19660, maskMove175), (EN.Certificate.SharedKeys.v27118,
       maskMove704)]⟩,
     ⟨(blockIndex 37), (blockIndex 71), mark37, mark71, template179, [
       (EN.Certificate.SharedKeys.v19661, maskMove175), (EN.Certificate.SharedKeys.v27119,
       maskMove704)]⟩,
     ⟨(blockIndex 37), (blockIndex 72), mark37, mark72, template179, [
       (EN.Certificate.SharedKeys.v19662, maskMove175), (EN.Certificate.SharedKeys.v27121,
       maskMove704)]⟩,
     ⟨(blockIndex 37), (blockIndex 73), mark37, mark73, template179, [
       (EN.Certificate.SharedKeys.v19664, maskMove175), (EN.Certificate.SharedKeys.v27122,
       maskMove704)]⟩,
     ⟨(blockIndex 37), (blockIndex 74), mark37, mark74, template179, [
       (EN.Certificate.SharedKeys.v19665, maskMove175), (EN.Certificate.SharedKeys.v27123,
       maskMove704)]⟩,
     ⟨(blockIndex 37), (blockIndex 75), mark37, mark75, template179, [
       (EN.Certificate.SharedKeys.v19666, maskMove175), (EN.Certificate.SharedKeys.v27126,
       maskMove704)]⟩,
     ⟨(blockIndex 37), (blockIndex 76), mark37, mark76, template179, [
       (EN.Certificate.SharedKeys.v19667, maskMove175), (EN.Certificate.SharedKeys.v27124,
       maskMove704)]⟩,
     ⟨(blockIndex 37), (blockIndex 77), mark37, mark77, template179, [
       (EN.Certificate.SharedKeys.v19669, maskMove175), (EN.Certificate.SharedKeys.v27128,
       maskMove704)]⟩] (by checked_rfl)

end Representatives4064

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives4096


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 78), mark37, mark78, template179, [
      (EN.Certificate.SharedKeys.v19670, maskMove175), (EN.Certificate.SharedKeys.v27127,
      maskMove704)]⟩,
     ⟨(blockIndex 37), (blockIndex 79), mark37, mark79, template180, [
       (EN.Certificate.SharedKeys.v19844, maskMove180), (EN.Certificate.SharedKeys.v27239,
       maskMove706)]⟩,
     ⟨(blockIndex 37), (blockIndex 80), mark37, mark80, template180, [
       (EN.Certificate.SharedKeys.v19845, maskMove180), (EN.Certificate.SharedKeys.v27240,
       maskMove706)]⟩,
     ⟨(blockIndex 37), (blockIndex 81), mark37, mark81, template180, [
       (EN.Certificate.SharedKeys.v19846, maskMove180), (EN.Certificate.SharedKeys.v27241,
       maskMove707)]⟩,
     ⟨(blockIndex 37), (blockIndex 82), mark37, mark82, template180, [
       (EN.Certificate.SharedKeys.v19848, maskMove180), (EN.Certificate.SharedKeys.v27242,
       maskMove706)]⟩,
     ⟨(blockIndex 37), (blockIndex 83), mark37, mark83, template180, [
       (EN.Certificate.SharedKeys.v19846, maskMove181), (EN.Certificate.SharedKeys.v27240,
       maskMove707)]⟩,
     ⟨(blockIndex 37), (blockIndex 84), mark37, mark84, template180, [
       (EN.Certificate.SharedKeys.v19849, maskMove180), (EN.Certificate.SharedKeys.v27243,
       maskMove706)]⟩,
     ⟨(blockIndex 37), (blockIndex 85), mark37, mark85, template180, [
       (EN.Certificate.SharedKeys.v19850, maskMove180), (EN.Certificate.SharedKeys.v27244,
       maskMove707)]⟩,
     ⟨(blockIndex 37), (blockIndex 86), mark37, mark86, template180, [
       (EN.Certificate.SharedKeys.v19850, maskMove181), (EN.Certificate.SharedKeys.v27243,
       maskMove707)]⟩,
     ⟨(blockIndex 37), (blockIndex 87), mark37, mark87, template180, [
       (EN.Certificate.SharedKeys.v19852, maskMove180), (EN.Certificate.SharedKeys.v27246,
       maskMove706)]⟩,
     ⟨(blockIndex 37), (blockIndex 88), mark37, mark88, template180, [
       (EN.Certificate.SharedKeys.v19852, maskMove181), (EN.Certificate.SharedKeys.v27245,
       maskMove706)]⟩,
     ⟨(blockIndex 37), (blockIndex 132), mark37, mark132, template181, [
       (EN.Certificate.SharedKeys.v22843, maskMove226), (EN.Certificate.SharedKeys.v30659,
       maskMove746)]⟩,
     ⟨(blockIndex 37), (blockIndex 133), mark37, mark133, template181, [
       (EN.Certificate.SharedKeys.v22844, maskMove226), (EN.Certificate.SharedKeys.v30660,
       maskMove746)]⟩,
     ⟨(blockIndex 37), (blockIndex 135), mark37, mark135, template181, [
       (EN.Certificate.SharedKeys.v22846, maskMove226), (EN.Certificate.SharedKeys.v30662,
       maskMove746)]⟩,
     ⟨(blockIndex 37), (blockIndex 136), mark37, mark136, template181, [
       (EN.Certificate.SharedKeys.v22847, maskMove226), (EN.Certificate.SharedKeys.v30663,
       maskMove746)]⟩,
     ⟨(blockIndex 37), (blockIndex 138), mark37, mark138, template181, [
       (EN.Certificate.SharedKeys.v22849, maskMove226), (EN.Certificate.SharedKeys.v30667,
       maskMove746)]⟩,
     ⟨(blockIndex 37), (blockIndex 139), mark37, mark139, template181, [
       (EN.Certificate.SharedKeys.v22850, maskMove226), (EN.Certificate.SharedKeys.v30665,
       maskMove746)]⟩,
     ⟨(blockIndex 37), (blockIndex 141), mark37, mark141, template182, [
       (EN.Certificate.SharedKeys.v23118, maskMove230), (EN.Certificate.SharedKeys.v30710,
       maskMove751)]⟩,
     ⟨(blockIndex 37), (blockIndex 142), mark37, mark142, template182, [
       (EN.Certificate.SharedKeys.v23119, maskMove230), (EN.Certificate.SharedKeys.v30712,
       maskMove751)]⟩,
     ⟨(blockIndex 37), (blockIndex 144), mark37, mark144, template182, [
       (EN.Certificate.SharedKeys.v23122, maskMove230), (EN.Certificate.SharedKeys.v30714,
       maskMove751)]⟩,
     ⟨(blockIndex 37), (blockIndex 145), mark37, mark145, template182, [
       (EN.Certificate.SharedKeys.v23120, maskMove230), (EN.Certificate.SharedKeys.v30711,
       maskMove751)]⟩,
     ⟨(blockIndex 37), (blockIndex 146), mark37, mark146, template182, [
       (EN.Certificate.SharedKeys.v23123, maskMove230), (EN.Certificate.SharedKeys.v30715,
       maskMove751)]⟩,
     ⟨(blockIndex 37), (blockIndex 148), mark37, mark148, template182, [
       (EN.Certificate.SharedKeys.v23125, maskMove230), (EN.Certificate.SharedKeys.v30719,
       maskMove751)]⟩,
     ⟨(blockIndex 37), (blockIndex 149), mark37, mark149, template182, [
       (EN.Certificate.SharedKeys.v23126, maskMove230), (EN.Certificate.SharedKeys.v30717,
       maskMove751)]⟩,
     ⟨(blockIndex 37), (blockIndex 151), mark37, mark151, template183, [
       (EN.Certificate.SharedKeys.v23370, maskMove245), (EN.Certificate.SharedKeys.v31185,
       maskMove760)]⟩,
     ⟨(blockIndex 37), (blockIndex 152), mark37, mark152, template183, [
       (EN.Certificate.SharedKeys.v23371, maskMove245), (EN.Certificate.SharedKeys.v31186,
       maskMove760)]⟩,
     ⟨(blockIndex 37), (blockIndex 154), mark37, mark154, template183, [
       (EN.Certificate.SharedKeys.v23373, maskMove245), (EN.Certificate.SharedKeys.v31188,
       maskMove760)]⟩,
     ⟨(blockIndex 37), (blockIndex 155), mark37, mark155, template183, [
       (EN.Certificate.SharedKeys.v23374, maskMove245), (EN.Certificate.SharedKeys.v31190,
       maskMove760)]⟩,
     ⟨(blockIndex 37), (blockIndex 157), mark37, mark157, template183, [
       (EN.Certificate.SharedKeys.v23375, maskMove245), (EN.Certificate.SharedKeys.v31189,
       maskMove760)]⟩,
     ⟨(blockIndex 37), (blockIndex 158), mark37, mark158, template183, [
       (EN.Certificate.SharedKeys.v23377, maskMove245), (EN.Certificate.SharedKeys.v31194,
       maskMove760)]⟩,
     ⟨(blockIndex 37), (blockIndex 159), mark37, mark159, template183, [
       (EN.Certificate.SharedKeys.v23378, maskMove245), (EN.Certificate.SharedKeys.v31192,
       maskMove760)]⟩,
     ⟨(blockIndex 37), (blockIndex 161), mark37, mark161, template184, [
       (EN.Certificate.SharedKeys.v23448, maskMove254), (EN.Certificate.SharedKeys.v31246,
       maskMove765)]⟩] (by checked_rfl)

end Representatives4096

namespace Representatives4128


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 162), mark37, mark162, template184, [
      (EN.Certificate.SharedKeys.v23449, maskMove254), (EN.Certificate.SharedKeys.v31248,
      maskMove765)]⟩,
     ⟨(blockIndex 37), (blockIndex 164), mark37, mark164, template184, [
       (EN.Certificate.SharedKeys.v23451, maskMove254), (EN.Certificate.SharedKeys.v31250,
       maskMove765)]⟩,
     ⟨(blockIndex 37), (blockIndex 165), mark37, mark165, template184, [
       (EN.Certificate.SharedKeys.v23449, maskMove257), (EN.Certificate.SharedKeys.v31247,
       maskMove765)]⟩,
     ⟨(blockIndex 37), (blockIndex 166), mark37, mark166, template184, [
       (EN.Certificate.SharedKeys.v23452, maskMove254), (EN.Certificate.SharedKeys.v31252,
       maskMove765)]⟩,
     ⟨(blockIndex 37), (blockIndex 168), mark37, mark168, template184, [
       (EN.Certificate.SharedKeys.v23452, maskMove257), (EN.Certificate.SharedKeys.v31251,
       maskMove765)]⟩,
     ⟨(blockIndex 37), (blockIndex 169), mark37, mark169, template184, [
       (EN.Certificate.SharedKeys.v23454, maskMove254), (EN.Certificate.SharedKeys.v31256,
       maskMove765)]⟩,
     ⟨(blockIndex 37), (blockIndex 170), mark37, mark170, template184, [
       (EN.Certificate.SharedKeys.v23454, maskMove255), (EN.Certificate.SharedKeys.v31254,
       maskMove765)]⟩,
     ⟨(blockIndex 37), (blockIndex 172), mark37, mark172, template185, [
       (EN.Certificate.SharedKeys.v06812, maskMove21)]⟩,
     ⟨(blockIndex 37), (blockIndex 173), mark37, mark173, template186, [
       (EN.Certificate.SharedKeys.v25086, maskMove291), (EN.Certificate.SharedKeys.v32418,
       maskMove826)]⟩,
     ⟨(blockIndex 37), (blockIndex 174), mark37, mark174, template185, [
       (EN.Certificate.SharedKeys.v06818, maskMove21)]⟩,
     ⟨(blockIndex 37), (blockIndex 175), mark37, mark175, template186, [
       (EN.Certificate.SharedKeys.v25088, maskMove291), (EN.Certificate.SharedKeys.v32419,
       maskMove826)]⟩,
     ⟨(blockIndex 37), (blockIndex 178), mark37, mark178, template185, [
       (EN.Certificate.SharedKeys.v06831, maskMove21)]⟩,
     ⟨(blockIndex 37), (blockIndex 179), mark37, mark179, template186, [
       (EN.Certificate.SharedKeys.v25087, maskMove291), (EN.Certificate.SharedKeys.v32421,
       maskMove826)]⟩,
     ⟨(blockIndex 37), (blockIndex 180), mark37, mark180, template185, [
       (EN.Certificate.SharedKeys.v06837, maskMove21)]⟩,
     ⟨(blockIndex 37), (blockIndex 181), mark37, mark181, template186, [
       (EN.Certificate.SharedKeys.v25090, maskMove291), (EN.Certificate.SharedKeys.v32424,
       maskMove826)]⟩,
     ⟨(blockIndex 37), (blockIndex 184), mark37, mark184, template185, [
       (EN.Certificate.SharedKeys.v06850, maskMove21)]⟩,
     ⟨(blockIndex 37), (blockIndex 185), mark37, mark185, template186, [
       (EN.Certificate.SharedKeys.v25093, maskMove291), (EN.Certificate.SharedKeys.v32426,
       maskMove826)]⟩,
     ⟨(blockIndex 37), (blockIndex 186), mark37, mark186, template186, [
       (EN.Certificate.SharedKeys.v25092, maskMove291), (EN.Certificate.SharedKeys.v32423,
       maskMove826)]⟩,
     ⟨(blockIndex 37), (blockIndex 187), mark37, mark187, template187, [
       (EN.Certificate.SharedKeys.v25270, maskMove296), (EN.Certificate.SharedKeys.v32476,
       maskMove830)]⟩,
     ⟨(blockIndex 37), (blockIndex 188), mark37, mark188, template187, [
       (EN.Certificate.SharedKeys.v25272, maskMove296), (EN.Certificate.SharedKeys.v32477,
       maskMove830)]⟩,
     ⟨(blockIndex 37), (blockIndex 190), mark37, mark190, template187, [
       (EN.Certificate.SharedKeys.v25271, maskMove296), (EN.Certificate.SharedKeys.v32479,
       maskMove830)]⟩,
     ⟨(blockIndex 37), (blockIndex 191), mark37, mark191, template187, [
       (EN.Certificate.SharedKeys.v25271, maskMove297), (EN.Certificate.SharedKeys.v32467,
       maskMove830)]⟩,
     ⟨(blockIndex 37), (blockIndex 192), mark37, mark192, template187, [
       (EN.Certificate.SharedKeys.v25274, maskMove296), (EN.Certificate.SharedKeys.v32482,
       maskMove830)]⟩,
     ⟨(blockIndex 37), (blockIndex 194), mark37, mark194, template187, [
       (EN.Certificate.SharedKeys.v25277, maskMove296), (EN.Certificate.SharedKeys.v32484,
       maskMove830)]⟩,
     ⟨(blockIndex 37), (blockIndex 195), mark37, mark195, template187, [
       (EN.Certificate.SharedKeys.v25276, maskMove296), (EN.Certificate.SharedKeys.v32481,
       maskMove830)]⟩,
     ⟨(blockIndex 37), (blockIndex 196), mark37, mark196, template188, [
       (EN.Certificate.SharedKeys.v25451, maskMove305), (EN.Certificate.SharedKeys.v32958,
       maskMove840)]⟩,
     ⟨(blockIndex 37), (blockIndex 197), mark37, mark197, template188, [
       (EN.Certificate.SharedKeys.v25452, maskMove305), (EN.Certificate.SharedKeys.v32959,
       maskMove840)]⟩,
     ⟨(blockIndex 37), (blockIndex 199), mark37, mark199, template188, [
       (EN.Certificate.SharedKeys.v25453, maskMove305), (EN.Certificate.SharedKeys.v32961,
       maskMove840)]⟩,
     ⟨(blockIndex 37), (blockIndex 200), mark37, mark200, template188, [
       (EN.Certificate.SharedKeys.v25452, maskMove307), (EN.Certificate.SharedKeys.v32965,
       maskMove840)]⟩,
     ⟨(blockIndex 37), (blockIndex 202), mark37, mark202, template188, [
       (EN.Certificate.SharedKeys.v25453, maskMove307), (EN.Certificate.SharedKeys.v32962,
       maskMove840)]⟩,
     ⟨(blockIndex 37), (blockIndex 203), mark37, mark203, template188, [
       (EN.Certificate.SharedKeys.v25456, maskMove305), (EN.Certificate.SharedKeys.v32967,
       maskMove840)]⟩,
     ⟨(blockIndex 37), (blockIndex 204), mark37, mark204, template188, [
       (EN.Certificate.SharedKeys.v25455, maskMove305), (EN.Certificate.SharedKeys.v32964,
       maskMove840)]⟩] (by checked_rfl)

end Representatives4128

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives4160


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 205), mark37, mark205, template189, [
      (EN.Certificate.SharedKeys.v25528, maskMove310), (EN.Certificate.SharedKeys.v33027,
      maskMove845)]⟩,
     ⟨(blockIndex 37), (blockIndex 206), mark37, mark206, template189, [
       (EN.Certificate.SharedKeys.v25530, maskMove310), (EN.Certificate.SharedKeys.v33028,
       maskMove845)]⟩,
     ⟨(blockIndex 37), (blockIndex 208), mark37, mark208, template189, [
       (EN.Certificate.SharedKeys.v25531, maskMove310), (EN.Certificate.SharedKeys.v33030,
       maskMove845)]⟩,
     ⟨(blockIndex 37), (blockIndex 209), mark37, mark209, template189, [
       (EN.Certificate.SharedKeys.v25529, maskMove310), (EN.Certificate.SharedKeys.v33017,
       maskMove845)]⟩,
     ⟨(blockIndex 37), (blockIndex 210), mark37, mark210, template189, [
       (EN.Certificate.SharedKeys.v25534, maskMove310), (EN.Certificate.SharedKeys.v33034,
       maskMove845)]⟩,
     ⟨(blockIndex 37), (blockIndex 212), mark37, mark212, template189, [
       (EN.Certificate.SharedKeys.v25533, maskMove310), (EN.Certificate.SharedKeys.v33031,
       maskMove845)]⟩,
     ⟨(blockIndex 37), (blockIndex 213), mark37, mark213, template189, [
       (EN.Certificate.SharedKeys.v25537, maskMove310), (EN.Certificate.SharedKeys.v33036,
       maskMove845)]⟩,
     ⟨(blockIndex 37), (blockIndex 214), mark37, mark214, template189, [
       (EN.Certificate.SharedKeys.v25536, maskMove310), (EN.Certificate.SharedKeys.v33033,
       maskMove845)]⟩,
     ⟨(blockIndex 37), (blockIndex 215), mark37, mark215, template190, [
       (EN.Certificate.SharedKeys.v28709, maskMove339), (EN.Certificate.SharedKeys.v33662,
       maskMove863)]⟩,
     ⟨(blockIndex 37), (blockIndex 216), mark37, mark216, template190, [
       (EN.Certificate.SharedKeys.v28710, maskMove339), (EN.Certificate.SharedKeys.v33663,
       maskMove863)]⟩,
     ⟨(blockIndex 37), (blockIndex 217), mark37, mark217, template190, [
       (EN.Certificate.SharedKeys.v28711, maskMove339), (EN.Certificate.SharedKeys.v33664,
       maskMove863)]⟩,
     ⟨(blockIndex 37), (blockIndex 218), mark37, mark218, template190, [
       (EN.Certificate.SharedKeys.v28712, maskMove339), (EN.Certificate.SharedKeys.v33666,
       maskMove863)]⟩,
     ⟨(blockIndex 37), (blockIndex 219), mark37, mark219, template190, [
       (EN.Certificate.SharedKeys.v28714, maskMove339), (EN.Certificate.SharedKeys.v33670,
       maskMove863)]⟩,
     ⟨(blockIndex 37), (blockIndex 220), mark37, mark220, template190, [
       (EN.Certificate.SharedKeys.v28715, maskMove339), (EN.Certificate.SharedKeys.v33671,
       maskMove863)]⟩,
     ⟨(blockIndex 37), (blockIndex 221), mark37, mark221, template190, [
       (EN.Certificate.SharedKeys.v28719, maskMove339), (EN.Certificate.SharedKeys.v33673,
       maskMove863)]⟩,
     ⟨(blockIndex 37), (blockIndex 222), mark37, mark222, template190, [
       (EN.Certificate.SharedKeys.v28717, maskMove339), (EN.Certificate.SharedKeys.v33667,
       maskMove863)]⟩,
     ⟨(blockIndex 37), (blockIndex 223), mark37, mark223, template190, [
       (EN.Certificate.SharedKeys.v28718, maskMove339), (EN.Certificate.SharedKeys.v33669,
       maskMove863)]⟩,
     ⟨(blockIndex 37), (blockIndex 224), mark37, mark224, template191, [
       (EN.Certificate.SharedKeys.v28841, maskMove341), (EN.Certificate.SharedKeys.v33753,
       maskMove865)]⟩,
     ⟨(blockIndex 37), (blockIndex 225), mark37, mark225, template191, [
       (EN.Certificate.SharedKeys.v28843, maskMove341), (EN.Certificate.SharedKeys.v33754,
       maskMove865)]⟩,
     ⟨(blockIndex 37), (blockIndex 226), mark37, mark226, template191, [
       (EN.Certificate.SharedKeys.v28844, maskMove341), (EN.Certificate.SharedKeys.v33755,
       maskMove865)]⟩,
     ⟨(blockIndex 37), (blockIndex 227), mark37, mark227, template191, [
       (EN.Certificate.SharedKeys.v28845, maskMove341), (EN.Certificate.SharedKeys.v33757,
       maskMove865)]⟩,
     ⟨(blockIndex 37), (blockIndex 228), mark37, mark228, template191, [
       (EN.Certificate.SharedKeys.v28842, maskMove341), (EN.Certificate.SharedKeys.v33741,
       maskMove865)]⟩,
     ⟨(blockIndex 37), (blockIndex 229), mark37, mark229, template191, [
       (EN.Certificate.SharedKeys.v28847, maskMove341), (EN.Certificate.SharedKeys.v33761,
       maskMove865)]⟩,
     ⟨(blockIndex 37), (blockIndex 230), mark37, mark230, template191, [
       (EN.Certificate.SharedKeys.v28848, maskMove341), (EN.Certificate.SharedKeys.v33762,
       maskMove865)]⟩,
     ⟨(blockIndex 37), (blockIndex 231), mark37, mark231, template191, [
       (EN.Certificate.SharedKeys.v28852, maskMove341), (EN.Certificate.SharedKeys.v33764,
       maskMove865)]⟩,
     ⟨(blockIndex 37), (blockIndex 232), mark37, mark232, template191, [
       (EN.Certificate.SharedKeys.v28850, maskMove341), (EN.Certificate.SharedKeys.v33758,
       maskMove865)]⟩,
     ⟨(blockIndex 37), (blockIndex 233), mark37, mark233, template191, [
       (EN.Certificate.SharedKeys.v28851, maskMove341), (EN.Certificate.SharedKeys.v33760,
       maskMove865)]⟩,
     ⟨(blockIndex 37), (blockIndex 234), mark37, mark234, template192, [
       (EN.Certificate.SharedKeys.v29413, maskMove345), (EN.Certificate.SharedKeys.v34195,
       maskMove871)]⟩,
     ⟨(blockIndex 37), (blockIndex 235), mark37, mark235, template192, [
       (EN.Certificate.SharedKeys.v29414, maskMove345), (EN.Certificate.SharedKeys.v34196,
       maskMove871)]⟩,
     ⟨(blockIndex 37), (blockIndex 236), mark37, mark236, template192, [
       (EN.Certificate.SharedKeys.v29415, maskMove345), (EN.Certificate.SharedKeys.v34197,
       maskMove871)]⟩,
     ⟨(blockIndex 37), (blockIndex 237), mark37, mark237, template192, [
       (EN.Certificate.SharedKeys.v29416, maskMove345), (EN.Certificate.SharedKeys.v34199,
       maskMove871)]⟩,
     ⟨(blockIndex 37), (blockIndex 238), mark37, mark238, template192, [
       (EN.Certificate.SharedKeys.v29419, maskMove345), (EN.Certificate.SharedKeys.v34204,
       maskMove871)]⟩] (by checked_rfl)

end Representatives4160

namespace Representatives4192


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 239), mark37, mark239, template192, [
      (EN.Certificate.SharedKeys.v29420, maskMove345), (EN.Certificate.SharedKeys.v34205,
      maskMove871)]⟩,
     ⟨(blockIndex 37), (blockIndex 240), mark37, mark240, template192, [
       (EN.Certificate.SharedKeys.v29418, maskMove345), (EN.Certificate.SharedKeys.v34200,
       maskMove871)]⟩,
     ⟨(blockIndex 37), (blockIndex 241), mark37, mark241, template192, [
       (EN.Certificate.SharedKeys.v29424, maskMove345), (EN.Certificate.SharedKeys.v34207,
       maskMove871)]⟩,
     ⟨(blockIndex 37), (blockIndex 242), mark37, mark242, template192, [
       (EN.Certificate.SharedKeys.v29422, maskMove345), (EN.Certificate.SharedKeys.v34201,
       maskMove871)]⟩,
     ⟨(blockIndex 37), (blockIndex 243), mark37, mark243, template192, [
       (EN.Certificate.SharedKeys.v29423, maskMove345), (EN.Certificate.SharedKeys.v34203,
       maskMove871)]⟩,
     ⟨(blockIndex 37), (blockIndex 244), mark37, mark244, template193, [
       (EN.Certificate.SharedKeys.v29569, maskMove347), (EN.Certificate.SharedKeys.v34300,
       maskMove874)]⟩,
     ⟨(blockIndex 37), (blockIndex 245), mark37, mark245, template193, [
       (EN.Certificate.SharedKeys.v29571, maskMove347), (EN.Certificate.SharedKeys.v34301,
       maskMove874)]⟩,
     ⟨(blockIndex 37), (blockIndex 246), mark37, mark246, template193, [
       (EN.Certificate.SharedKeys.v29572, maskMove347), (EN.Certificate.SharedKeys.v34302,
       maskMove874)]⟩,
     ⟨(blockIndex 37), (blockIndex 247), mark37, mark247, template193, [
       (EN.Certificate.SharedKeys.v29573, maskMove347), (EN.Certificate.SharedKeys.v34304,
       maskMove874)]⟩,
     ⟨(blockIndex 37), (blockIndex 248), mark37, mark248, template193, [
       (EN.Certificate.SharedKeys.v29570, maskMove347), (EN.Certificate.SharedKeys.v34287,
       maskMove874)]⟩,
     ⟨(blockIndex 37), (blockIndex 249), mark37, mark249, template193, [
       (EN.Certificate.SharedKeys.v29576, maskMove347), (EN.Certificate.SharedKeys.v34309,
       maskMove874)]⟩,
     ⟨(blockIndex 37), (blockIndex 250), mark37, mark250, template193, [
       (EN.Certificate.SharedKeys.v29577, maskMove347), (EN.Certificate.SharedKeys.v34310,
       maskMove874)]⟩,
     ⟨(blockIndex 37), (blockIndex 251), mark37, mark251, template193, [
       (EN.Certificate.SharedKeys.v29575, maskMove347), (EN.Certificate.SharedKeys.v34305,
       maskMove874)]⟩,
     ⟨(blockIndex 37), (blockIndex 252), mark37, mark252, template193, [
       (EN.Certificate.SharedKeys.v29581, maskMove347), (EN.Certificate.SharedKeys.v34312,
       maskMove874)]⟩,
     ⟨(blockIndex 37), (blockIndex 253), mark37, mark253, template193, [
       (EN.Certificate.SharedKeys.v29579, maskMove347), (EN.Certificate.SharedKeys.v34306,
       maskMove874)]⟩,
     ⟨(blockIndex 37), (blockIndex 254), mark37, mark254, template193, [
       (EN.Certificate.SharedKeys.v29580, maskMove347), (EN.Certificate.SharedKeys.v34308,
       maskMove874)]⟩,
     ⟨(blockIndex 37), (blockIndex 295), mark37, mark295, template194, [
       (EN.Certificate.SharedKeys.v31541, maskMove461), (EN.Certificate.SharedKeys.v34460,
       maskMove981)]⟩,
     ⟨(blockIndex 37), (blockIndex 296), mark37, mark296, template194, [
       (EN.Certificate.SharedKeys.v31542, maskMove461), (EN.Certificate.SharedKeys.v34461,
       maskMove981)]⟩,
     ⟨(blockIndex 37), (blockIndex 298), mark37, mark298, template194, [
       (EN.Certificate.SharedKeys.v31543, maskMove461), (EN.Certificate.SharedKeys.v34463,
       maskMove981)]⟩,
     ⟨(blockIndex 37), (blockIndex 299), mark37, mark299, template194, [
       (EN.Certificate.SharedKeys.v31545, maskMove461), (EN.Certificate.SharedKeys.v34467,
       maskMove981)]⟩,
     ⟨(blockIndex 37), (blockIndex 301), mark37, mark301, template194, [
       (EN.Certificate.SharedKeys.v31549, maskMove461), (EN.Certificate.SharedKeys.v34469,
       maskMove981)]⟩,
     ⟨(blockIndex 37), (blockIndex 302), mark37, mark302, template194, [
       (EN.Certificate.SharedKeys.v31547, maskMove461), (EN.Certificate.SharedKeys.v34464,
       maskMove981)]⟩,
     ⟨(blockIndex 37), (blockIndex 304), mark37, mark304, template194, [
       (EN.Certificate.SharedKeys.v31548, maskMove461), (EN.Certificate.SharedKeys.v34466,
       maskMove981)]⟩,
     ⟨(blockIndex 37), (blockIndex 305), mark37, mark305, template195, [
       (EN.Certificate.SharedKeys.v31592, maskMove465), (EN.Certificate.SharedKeys.v34532,
       maskMove985)]⟩,
     ⟨(blockIndex 37), (blockIndex 306), mark37, mark306, template195, [
       (EN.Certificate.SharedKeys.v31594, maskMove465), (EN.Certificate.SharedKeys.v34533,
       maskMove985)]⟩,
     ⟨(blockIndex 37), (blockIndex 308), mark37, mark308, template195, [
       (EN.Certificate.SharedKeys.v31595, maskMove465), (EN.Certificate.SharedKeys.v34535,
       maskMove985)]⟩,
     ⟨(blockIndex 37), (blockIndex 309), mark37, mark309, template195, [
       (EN.Certificate.SharedKeys.v31593, maskMove465), (EN.Certificate.SharedKeys.v34522,
       maskMove985)]⟩,
     ⟨(blockIndex 37), (blockIndex 310), mark37, mark310, template195, [
       (EN.Certificate.SharedKeys.v31597, maskMove465), (EN.Certificate.SharedKeys.v34539,
       maskMove985)]⟩,
     ⟨(blockIndex 37), (blockIndex 312), mark37, mark312, template195, [
       (EN.Certificate.SharedKeys.v31601, maskMove465), (EN.Certificate.SharedKeys.v34541,
       maskMove985)]⟩,
     ⟨(blockIndex 37), (blockIndex 313), mark37, mark313, template195, [
       (EN.Certificate.SharedKeys.v31599, maskMove465), (EN.Certificate.SharedKeys.v34536,
       maskMove985)]⟩,
     ⟨(blockIndex 37), (blockIndex 315), mark37, mark315, template195, [
       (EN.Certificate.SharedKeys.v31600, maskMove465), (EN.Certificate.SharedKeys.v34538,
       maskMove985)]⟩,
     ⟨(blockIndex 37), (blockIndex 316), mark37, mark316, template196, [
       (EN.Certificate.SharedKeys.v31929, maskMove475), (EN.Certificate.SharedKeys.v34593,
       maskMove1001)]⟩] (by checked_rfl)

end Representatives4192

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives4224


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 317), mark37, mark317, template196, [
      (EN.Certificate.SharedKeys.v31930, maskMove475), (EN.Certificate.SharedKeys.v34594,
      maskMove1001)]⟩,
     ⟨(blockIndex 37), (blockIndex 319), mark37, mark319, template196, [
       (EN.Certificate.SharedKeys.v31931, maskMove475), (EN.Certificate.SharedKeys.v34596,
       maskMove1001)]⟩,
     ⟨(blockIndex 37), (blockIndex 320), mark37, mark320, template196, [
       (EN.Certificate.SharedKeys.v31934, maskMove475), (EN.Certificate.SharedKeys.v34601,
       maskMove1001)]⟩,
     ⟨(blockIndex 37), (blockIndex 322), mark37, mark322, template196, [
       (EN.Certificate.SharedKeys.v31933, maskMove475), (EN.Certificate.SharedKeys.v34597,
       maskMove1001)]⟩,
     ⟨(blockIndex 37), (blockIndex 323), mark37, mark323, template196, [
       (EN.Certificate.SharedKeys.v31938, maskMove475), (EN.Certificate.SharedKeys.v34603,
       maskMove1001)]⟩,
     ⟨(blockIndex 37), (blockIndex 324), mark37, mark324, template196, [
       (EN.Certificate.SharedKeys.v31936, maskMove475), (EN.Certificate.SharedKeys.v34598,
       maskMove1001)]⟩,
     ⟨(blockIndex 37), (blockIndex 326), mark37, mark326, template196, [
       (EN.Certificate.SharedKeys.v31937, maskMove475), (EN.Certificate.SharedKeys.v34600,
       maskMove1001)]⟩,
     ⟨(blockIndex 37), (blockIndex 327), mark37, mark327, template197, [
       (EN.Certificate.SharedKeys.v31990, maskMove480), (EN.Certificate.SharedKeys.v34643,
       maskMove1009)]⟩,
     ⟨(blockIndex 37), (blockIndex 328), mark37, mark328, template197, [
       (EN.Certificate.SharedKeys.v31992, maskMove480), (EN.Certificate.SharedKeys.v34644,
       maskMove1009)]⟩,
     ⟨(blockIndex 37), (blockIndex 330), mark37, mark330, template197, [
       (EN.Certificate.SharedKeys.v31993, maskMove480), (EN.Certificate.SharedKeys.v34646,
       maskMove1009)]⟩,
     ⟨(blockIndex 37), (blockIndex 331), mark37, mark331, template197, [
       (EN.Certificate.SharedKeys.v31991, maskMove480), (EN.Certificate.SharedKeys.v34636,
       maskMove1009)]⟩,
     ⟨(blockIndex 37), (blockIndex 332), mark37, mark332, template197, [
       (EN.Certificate.SharedKeys.v31996, maskMove480), (EN.Certificate.SharedKeys.v34651,
       maskMove1009)]⟩,
     ⟨(blockIndex 37), (blockIndex 334), mark37, mark334, template197, [
       (EN.Certificate.SharedKeys.v31995, maskMove480), (EN.Certificate.SharedKeys.v34647,
       maskMove1009)]⟩,
     ⟨(blockIndex 37), (blockIndex 335), mark37, mark335, template197, [
       (EN.Certificate.SharedKeys.v32000, maskMove480), (EN.Certificate.SharedKeys.v34653,
       maskMove1009)]⟩,
     ⟨(blockIndex 37), (blockIndex 336), mark37, mark336, template197, [
       (EN.Certificate.SharedKeys.v31998, maskMove480), (EN.Certificate.SharedKeys.v34648,
       maskMove1009)]⟩,
     ⟨(blockIndex 37), (blockIndex 338), mark37, mark338, template197, [
       (EN.Certificate.SharedKeys.v31999, maskMove480), (EN.Certificate.SharedKeys.v34650,
       maskMove1009)]⟩,
     ⟨(blockIndex 38), (blockIndex 38), mark38, mark38, template177, [
       (EN.Certificate.SharedKeys.v17425, maskMove155), (EN.Certificate.SharedKeys.v24436,
       maskMove690)]⟩,
     ⟨(blockIndex 38), (blockIndex 39), mark38, mark39, template177, [
       (EN.Certificate.SharedKeys.v17426, maskMove155), (EN.Certificate.SharedKeys.v24438,
       maskMove690)]⟩,
     ⟨(blockIndex 38), (blockIndex 40), mark38, mark40, template177, [
       (EN.Certificate.SharedKeys.v17428, maskMove155), (EN.Certificate.SharedKeys.v24439,
       maskMove690)]⟩,
     ⟨(blockIndex 38), (blockIndex 41), mark38, mark41, template177, [
       (EN.Certificate.SharedKeys.v17427, maskMove156), (EN.Certificate.SharedKeys.v24437,
       maskMove691)]⟩,
     ⟨(blockIndex 38), (blockIndex 42), mark38, mark42, template177, [
       (EN.Certificate.SharedKeys.v17429, maskMove155), (EN.Certificate.SharedKeys.v24440,
       maskMove690)]⟩,
     ⟨(blockIndex 38), (blockIndex 43), mark38, mark43, template177, [
       (EN.Certificate.SharedKeys.v17430, maskMove155), (EN.Certificate.SharedKeys.v24442,
       maskMove690)]⟩,
     ⟨(blockIndex 38), (blockIndex 44), mark38, mark44, template177, [
       (EN.Certificate.SharedKeys.v17431, maskMove156), (EN.Certificate.SharedKeys.v24441,
       maskMove691)]⟩,
     ⟨(blockIndex 38), (blockIndex 45), mark38, mark45, template177, [
       (EN.Certificate.SharedKeys.v17432, maskMove155), (EN.Certificate.SharedKeys.v24443,
       maskMove690)]⟩,
     ⟨(blockIndex 38), (blockIndex 61), mark38, mark61, template178, [
       (EN.Certificate.SharedKeys.v18792, maskMove166), (EN.Certificate.SharedKeys.v26383,
       maskMove699)]⟩,
     ⟨(blockIndex 38), (blockIndex 63), mark38, mark63, template178, [
       (EN.Certificate.SharedKeys.v18793, maskMove167), (EN.Certificate.SharedKeys.v26386,
       maskMove700)]⟩,
     ⟨(blockIndex 38), (blockIndex 64), mark38, mark64, template178, [
       (EN.Certificate.SharedKeys.v18796, maskMove167), (EN.Certificate.SharedKeys.v26387,
       maskMove700)]⟩,
     ⟨(blockIndex 38), (blockIndex 65), mark38, mark65, template178, [
       (EN.Certificate.SharedKeys.v18795, maskMove167), (EN.Certificate.SharedKeys.v26385,
       maskMove700)]⟩,
     ⟨(blockIndex 38), (blockIndex 66), mark38, mark66, template178, [
       (EN.Certificate.SharedKeys.v18797, maskMove167), (EN.Certificate.SharedKeys.v26388,
       maskMove700)]⟩,
     ⟨(blockIndex 38), (blockIndex 67), mark38, mark67, template178, [
       (EN.Certificate.SharedKeys.v18800, maskMove167), (EN.Certificate.SharedKeys.v26392,
       maskMove700)]⟩,
     ⟨(blockIndex 38), (blockIndex 68), mark38, mark68, template178, [
       (EN.Certificate.SharedKeys.v18798, maskMove167), (EN.Certificate.SharedKeys.v26390,
       maskMove700)]⟩,
     ⟨(blockIndex 38), (blockIndex 69), mark38, mark69, template178, [
       (EN.Certificate.SharedKeys.v18799, maskMove167), (EN.Certificate.SharedKeys.v26389,
       maskMove700)]⟩] (by checked_rfl)

end Representatives4224

namespace Representatives4256


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 70), mark38, mark70, template179, [
      (EN.Certificate.SharedKeys.v19661, maskMove175), (EN.Certificate.SharedKeys.v27119,
      maskMove704)]⟩,
     ⟨(blockIndex 38), (blockIndex 71), mark38, mark71, template179, [
       (EN.Certificate.SharedKeys.v19671, maskMove175), (EN.Certificate.SharedKeys.v27130,
       maskMove704)]⟩,
     ⟨(blockIndex 38), (blockIndex 72), mark38, mark72, template179, [
       (EN.Certificate.SharedKeys.v19672, maskMove175), (EN.Certificate.SharedKeys.v27132,
       maskMove704)]⟩,
     ⟨(blockIndex 38), (blockIndex 73), mark38, mark73, template179, [
       (EN.Certificate.SharedKeys.v19674, maskMove175), (EN.Certificate.SharedKeys.v27133,
       maskMove704)]⟩,
     ⟨(blockIndex 38), (blockIndex 74), mark38, mark74, template179, [
       (EN.Certificate.SharedKeys.v19675, maskMove175), (EN.Certificate.SharedKeys.v27134,
       maskMove704)]⟩,
     ⟨(blockIndex 38), (blockIndex 75), mark38, mark75, template179, [
       (EN.Certificate.SharedKeys.v19676, maskMove175), (EN.Certificate.SharedKeys.v27137,
       maskMove704)]⟩,
     ⟨(blockIndex 38), (blockIndex 76), mark38, mark76, template179, [
       (EN.Certificate.SharedKeys.v19677, maskMove175), (EN.Certificate.SharedKeys.v27135,
       maskMove704)]⟩,
     ⟨(blockIndex 38), (blockIndex 77), mark38, mark77, template179, [
       (EN.Certificate.SharedKeys.v19679, maskMove175), (EN.Certificate.SharedKeys.v27139,
       maskMove704)]⟩,
     ⟨(blockIndex 38), (blockIndex 78), mark38, mark78, template179, [
       (EN.Certificate.SharedKeys.v19680, maskMove175), (EN.Certificate.SharedKeys.v27138,
       maskMove704)]⟩,
     ⟨(blockIndex 38), (blockIndex 79), mark38, mark79, template180, [
       (EN.Certificate.SharedKeys.v19845, maskMove180), (EN.Certificate.SharedKeys.v27240,
       maskMove706)]⟩,
     ⟨(blockIndex 38), (blockIndex 80), mark38, mark80, template180, [
       (EN.Certificate.SharedKeys.v19853, maskMove180), (EN.Certificate.SharedKeys.v27247,
       maskMove706)]⟩,
     ⟨(blockIndex 38), (blockIndex 81), mark38, mark81, template180, [
       (EN.Certificate.SharedKeys.v19854, maskMove180), (EN.Certificate.SharedKeys.v27250,
       maskMove706)]⟩,
     ⟨(blockIndex 38), (blockIndex 82), mark38, mark82, template180, [
       (EN.Certificate.SharedKeys.v19856, maskMove180), (EN.Certificate.SharedKeys.v27251,
       maskMove706)]⟩,
     ⟨(blockIndex 38), (blockIndex 83), mark38, mark83, template180, [
       (EN.Certificate.SharedKeys.v19854, maskMove181), (EN.Certificate.SharedKeys.v27248,
       maskMove706)]⟩,
     ⟨(blockIndex 38), (blockIndex 84), mark38, mark84, template180, [
       (EN.Certificate.SharedKeys.v19857, maskMove180), (EN.Certificate.SharedKeys.v27252,
       maskMove706)]⟩,
     ⟨(blockIndex 38), (blockIndex 85), mark38, mark85, template180, [
       (EN.Certificate.SharedKeys.v19858, maskMove180), (EN.Certificate.SharedKeys.v27255,
       maskMove706)]⟩,
     ⟨(blockIndex 38), (blockIndex 86), mark38, mark86, template180, [
       (EN.Certificate.SharedKeys.v19858, maskMove181), (EN.Certificate.SharedKeys.v27253,
       maskMove706)]⟩,
     ⟨(blockIndex 38), (blockIndex 87), mark38, mark87, template180, [
       (EN.Certificate.SharedKeys.v19860, maskMove180), (EN.Certificate.SharedKeys.v27257,
       maskMove706)]⟩,
     ⟨(blockIndex 38), (blockIndex 88), mark38, mark88, template180, [
       (EN.Certificate.SharedKeys.v19860, maskMove181), (EN.Certificate.SharedKeys.v27256,
       maskMove706)]⟩,
     ⟨(blockIndex 38), (blockIndex 105), mark38, mark105, template198, [
       (EN.Certificate.SharedKeys.v18802, maskMove202), (EN.Certificate.SharedKeys.v26404,
       maskMove721)]⟩,
     ⟨(blockIndex 38), (blockIndex 107), mark38, mark107, template198, [
       (EN.Certificate.SharedKeys.v18804, maskMove202), (EN.Certificate.SharedKeys.v26405,
       maskMove721)]⟩,
     ⟨(blockIndex 38), (blockIndex 108), mark38, mark108, template198, [
       (EN.Certificate.SharedKeys.v18803, maskMove202), (EN.Certificate.SharedKeys.v26396,
       maskMove721)]⟩,
     ⟨(blockIndex 38), (blockIndex 109), mark38, mark109, template198, [
       (EN.Certificate.SharedKeys.v18806, maskMove202), (EN.Certificate.SharedKeys.v26408,
       maskMove721)]⟩,
     ⟨(blockIndex 38), (blockIndex 110), mark38, mark110, template198, [
       (EN.Certificate.SharedKeys.v18805, maskMove202), (EN.Certificate.SharedKeys.v26406,
       maskMove721)]⟩,
     ⟨(blockIndex 38), (blockIndex 111), mark38, mark111, template198, [
       (EN.Certificate.SharedKeys.v18806, maskMove203), (EN.Certificate.SharedKeys.v26408,
       maskMove722)]⟩,
     ⟨(blockIndex 38), (blockIndex 112), mark38, mark112, template198, [
       (EN.Certificate.SharedKeys.v18807, maskMove203), (EN.Certificate.SharedKeys.v26407,
       maskMove722)]⟩,
     ⟨(blockIndex 38), (blockIndex 113), mark38, mark113, template199, [
       (EN.Certificate.SharedKeys.v19662, maskMove210), (EN.Certificate.SharedKeys.v27121,
       maskMove728)]⟩,
     ⟨(blockIndex 38), (blockIndex 114), mark38, mark114, template199, [
       (EN.Certificate.SharedKeys.v19681, maskMove210), (EN.Certificate.SharedKeys.v27151,
       maskMove728)]⟩,
     ⟨(blockIndex 38), (blockIndex 115), mark38, mark115, template199, [
       (EN.Certificate.SharedKeys.v19672, maskMove210), (EN.Certificate.SharedKeys.v27132,
       maskMove728)]⟩,
     ⟨(blockIndex 38), (blockIndex 116), mark38, mark116, template199, [
       (EN.Certificate.SharedKeys.v19683, maskMove210), (EN.Certificate.SharedKeys.v27152,
       maskMove728)]⟩,
     ⟨(blockIndex 38), (blockIndex 117), mark38, mark117, template199, [
       (EN.Certificate.SharedKeys.v19685, maskMove210), (EN.Certificate.SharedKeys.v27156,
       maskMove728)]⟩,
     ⟨(blockIndex 38), (blockIndex 118), mark38, mark118, template199, [
       (EN.Certificate.SharedKeys.v19684, maskMove210), (EN.Certificate.SharedKeys.v27153,
       maskMove728)]⟩] (by checked_rfl)

end Representatives4256

end EN.Certificate.ReplayFlagActions.Block341
end
end
end
end
